import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.InitialForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs

noncomputable section
namespace ArtinSoluble.C.Mix.GaloisFormGerms
open Lines
open Finsupp (linearCombination)

variable {p : ℕ} [Fact p.Prime]

section form
open Matrix
variable {R ι ι' G I : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {F : Families R R I Unit} {e e' : G → I}
  {Δ : (ι → G) → R} {Δ' : (ι' → G) → R}

def ap {S : Type} [CommRing S] [Algebra (𝕌 p) S] (f : R →+* S) (Δ : (ι → G) → R) (c : ι → G →₀ 𝕌 p) : S :=
  Gal.app (f ∘ Δ) fun i => (c i).mapRange (algebraMap _ S) (map_zero _)

theorem ap_eq {S : Type} [CommRing S] [Algebra (𝕌 p) S] (f : R →+* S) (c : ι → G →₀ 𝕌 p) :
    ap f Δ c = ∑ g ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (g i)) • f (Δ g) := by
  rw [ap, Gal.app_eq_sum _ _ fun _ => Finsupp.support_mapRange]; simp [Algebra.smul_def]

variable (p) in
theorem compare [CA.IsCNL R] (h : Gal.IsDet F e Δ) (h' : Gal.IsDet F e' Δ') (k : ι' ≃ ι) :
    ∃ u : Rˣ, ∀ (S : Type) [CommRing S] [Algebra (𝕌 p) S] (f : R →+* S) (c : ι → G →₀ 𝕌 p) (c' : ι' → G →₀ 𝕌 p) (r : ι → R),
      (∀ (M : Type) [AddCommGroup M] [Module R M] [Module (𝕌 p) M] [SMulCommClass R (𝕌 p) M],
        (∀ a (b : 𝕌 p), f a = algebraMap _ _ b → ∀ x : M, a • x = b • x) → ∀ b ∈ F M, ∀ i,
        linearCombination (𝕌 p) (fun g => b (e' g) ()) (c' (k.symm i)) = r i • linearCombination (𝕌 p) (fun g => b (e g) ()) (c i)) →
      ap f Δ' c' = f (u * ∏ i, r i) * ap f Δ c := by
  obtain ⟨n, _, _, D, u, P, hΔ⟩ := h
  obtain rfl := funext hΔ
  let E := Equiv.sumCongr (.refl n) k
  have h₁ : Gal.IsDet F e' fun g => (fromRows (D.submatrix id E) (.of fun i => u (e' (g i)) () ∘ E)).det :=
    ⟨n, inferInstance, inferInstance, _, _, P.reindex (.refl _) E, fun _ => congrArg det rfl⟩
  obtain ⟨v, rfl⟩ := h₁.unique h'
  refine ⟨v, fun S _ _ f c c' r H => ?_⟩
  rw [ap, Function.comp_def]
  simp only [map_mul, Gal.app_mul, mul_assoc]
  refine congrArg _ ((Gal.ArtinFormalism.app_det f _ (fun g => u (e' g) () ∘ E) _).trans ?_)
  rw [ap, Gal.ArtinFormalism.app_det f D fun g => u (e g) (), ← det_submatrix_equiv_self E.symm]
  let row (e : G → I) (c : G →₀ 𝕌 p) (j) := Gal.val (c.mapRange (algebraMap _ S) (map_zero _)) fun g => f (u (e g) () j)
  refine Eq.trans (congrArg det ?_) ((Gal.ArtinFormalism.det_congr (D := D.map f) (U := .of fun i => row e' (c' (k.symm i)))
    (V := .of fun i j => f (r i) * row e (c i) j) fun M _ _ x hx i => ?_).trans ?_)
  · ext (_ | _) (_ | _) <;> simp [E, row]
  · let _ := Module.compHom M f
    let _ := Module.compHom M (algebraMap (𝕌 p) S)
    have : SMulCommClass R (𝕌 p) M := ⟨fun a b x => smul_comm (f a) (algebraMap _ S b) x⟩
    have a (e c) : ∑ j, row e c j • x j = linearCombination (𝕌 p) (fun g => mvec (u (e g)) x ()) c := by
      simp only [row, Gal.val, Finsupp.linearCombination_apply]
      simp (disch := simp) only [Finsupp.sum_mapRange_index]
      simp only [Finsupp.sum, Finset.sum_smul, mvec, Finset.smul_sum, smul_eq_mul, mul_smul]
      exact Finset.sum_comm
    simp only [mvec, Matrix.of_apply, mul_smul, ← Finset.smul_sum]
    rw [a, a]
    exact H M (fun a b h x => congrArg (· • x) h) _ ((P M).mapsTo (show mvec D x = 0 from hx)) i
  · rw [show f (∏ i, r i) = ∏ i : n ⊕ ι, Sum.elim 1 (f ∘ r) i by simp, ← det_mul_column]
    refine congrArg _ ?_
    ext (_ | _) j <;> simp [row]

theorem slot (h : Gal.IsDet F e Δ) (x : ι → G) (i : ι) : ∃ b ∈ F R, ∀ g, Δ (Function.update x i g) = b (e g) () := by
  obtain ⟨n, _, _, D, u, P, hΔ⟩ := h
  let A := fromRows D (.of fun i => u (e (x i)) ())
  have k (v : n ⊕ ι → R) : ∑ j, v j • Aᵀ.adjugate (.inr i) j = (A.updateRow (.inr i) v).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]; exact dotProduct_comm _ _
  refine ⟨_, (P R).mapsTo (x := Aᵀ.adjugate (.inr i)) (funext fun j => (k (A (.inl j))).trans (det_updateRow_eq_zero (by simp))),
    fun g => (hΔ _).trans (Eq.trans (congrArg _ ?_) (k _).symm)⟩
  ext (_ | a) j
  · simp [A]
  · by_cases c : a = i <;> simp [A, c]
end form

section symbol
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {K : LimitField p} {ρ : MatRep K.toSubgroup Unit R} {T Z : Set (Place p)}
  {b : Place p × Place p → Unit → M} {z z' : Place p} {g : K.toSubgroup}

theorem sym_equiv (hb : b ∈ ρ.H1 R T Z M) (g : K.toSubgroup) (z z' : Place p) : b (g • z, g • z') () = ρ g () () • b (z, z') () := by
  rw [IsSymbol.equiv hb, Gal.ArtinFormalism.tensor_one]; rfl

theorem sym_base (hb : b ∈ ρ.H1 R T Z M) (hZ : IsStable K Z) (hz : z ∈ Z) (hz' : z' ∈ Z) (h : ∀ x : M, ρ g () () • x = x) :
    b (z, g • z) () = b (z', g • z') () := by
  have := congrFun ((IsSymbol.add hb z hz (g • z) (hZ g g.2 z hz) (g • z') (hZ g g.2 z' hz')).trans
    (IsSymbol.add hb z hz z' hz' (g • z') (hZ g g.2 z' hz')).symm) ()
  rwa [Pi.add_apply, Pi.add_apply, sym_equiv hb, h, add_comm, add_right_inj] at this
end symbol

open Iwasawa PowerSeries IsLocalRing Expansion
variable {W G κ : Type} [CommRing W] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [Field κ] [Algebra W κ]

theorem exists_double (f : Iwasawa W G →ₐ[W] κ) (l : Dir p G) : ∃ s : κ⟦X⟧ →ₐ[κ] κ⟦X⟧,
    (∀ x, ser f (l * l) x = s (ser f l x)) ∧ ∀ n a c, Expansion.Lead n a c → Expansion.Lead n (s a) (2 ^ n * c) := by
  have hs : ∀ (R : Type) [CommRing R], HasSubst (X * (2 + X) : R⟦X⟧) := fun R _ => .of_constantCoeff_zero' (by simp)
  let σ := fun (R : Type) [CommRing R] => substAlgHom (R := R) (hs R)
  have nat : ∀ {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (a), PowerSeries.map j (σ R a) = σ R' (PowerSeries.map j a) := by
    intro R R' _ _ j a
    simp only [σ, coe_substAlgHom]
    refine (map_subst (hs R) a).trans ?_
    congr 1
    change PowerSeries.map j _ = _
    simp [map_ofNat]
  have σX : ∀ (R : Type) [CommRing R], σ R X = X * (2 + X) := fun R _ => substAlgHom_X _
  have σC : ∀ (R : Type) [CommRing R] (r : R), σ R (PowerSeries.C r) = PowerSeries.C r := fun R _ r => (σ R).commutes r
  have σ0 : ∀ (R : Type) [CommRing R] (a), constantCoeff (σ R a) = constantCoeff a := fun R _ a => by
    conv_lhs => rw [eq_X_mul_shift_add_const a]
    simp [σX, σC]
  have hb : ∀ a : ℤ_[p], σ ℤ_[p] (binomialSeries ℤ_[p] a) = binomialSeries ℤ_[p] (a + a) := fun a => PowerSeries.ext fun k => by
    refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq ?_ ?_) fun a => ?_
    · have : ∀ b : ℤ_[p]⟦X⟧, coeff k (σ _ b) = ∑ i ∈ Finset.range (k + 1), coeff i b * coeff k (σ ℤ_[p] (X ^ i)) := fun b => by
        conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (k + 1) b, ← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
        rw [map_add, LinearMap.map_add, map_mul, map_pow, σX, mul_pow, mul_assoc, coeff_X_pow_mul']
        simp [σC]
      simp only [fun a : ℤ_[p] => this (binomialSeries ℤ_[p] a), binomialSeries_coeff]; fun_prop
    · simp only [binomialSeries_coeff]; fun_prop
    · rw [binomialSeries_add, binomialSeries_nat, map_pow, ← mul_pow, map_add, σX, map_one]; congr 2; ring
  have hb' : ∀ a : Multiplicative ℤ_[p], bin W (Iwasawa W G) a =
      PowerSeries.map ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (binomialSeries ℤ_[p] a.toAdd) := fun a =>
    PowerSeries.ext fun k => by simp [coeff_bin]
  have : arc W (l * l) = (σ _).toRingHom.comp (arc W l) := ringHom_ext' (maximalIdeal _)
    (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p _)
    (fun g => mem_max.2 (by simpa [(arcSpec (l * l)).2] using of_sub_one_mem (W := W) g))
    (by simp [(arcSpec l).1, (arcSpec (l * l)).1, σC]) fun g => by
      change _ = σ _ (arc W l _)
      rw [(arcSpec _).2, (arcSpec _).2, map_mul, σC, hb', hb', ← nat, hb]; rfl
  refine ⟨σ κ, fun x => by rw [ser, this]; exact nat _ _, ?_⟩
  rintro n _ _ ⟨b, rfl, rfl⟩
  exact ⟨(2 + X) ^ n * σ κ b, by rw [map_mul, map_pow, σX, mul_pow, mul_assoc], by simp [σ0, map_ofNat]⟩

theorem norm_unit [IsDomain W] [Algebra W (𝕌 p)] [Coef p W] [IsTopologicalGroup G] [CompactSpace G] {f : Iwasawa W G →ₐ[W] 𝕌 p}
    (hf : Smooth f) {x} (hx : IsUnit x) : ‖f x‖ = 1 := by
  obtain ⟨U, hU⟩ := hf
  let χ : G →* (𝕌 p)ˣ := (f.toMonoidHom.comp (of W)).toHomUnits
  have h (g) (k : g ∈ U) : χ g = 1 := Units.ext (hU g k)
  obtain ⟨f', s, a, b⟩ := exists_smooth W χ U h
  have le (x) : ‖f x‖ ≤ 1 := by
    rw [s.ext (f' := f) fun g => (a g).symm, b]
    induction proj U x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | single g w =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      have : IsOfFinOrder (χ g : 𝕌 p) := ((Units.coeHom _).comp (QuotientGroup.lift U.toSubgroup χ h)).isOfFinOrder (isOfFinOrder_of_finite (g : G ⧸ U.toSubgroup))
      rw [evalLevel_single, norm_mul, this.norm_eq_one, mul_one]; exact Coef.le w
  obtain ⟨y, e⟩ := hx.exists_right_inv
  have : ‖f x‖ * ‖f y‖ = 1 := by rw [← norm_mul, ← map_mul, e]; simp
  nlinarith [le x, le y, norm_nonneg (f x)]

end ArtinSoluble.C.Mix.GaloisFormGerms

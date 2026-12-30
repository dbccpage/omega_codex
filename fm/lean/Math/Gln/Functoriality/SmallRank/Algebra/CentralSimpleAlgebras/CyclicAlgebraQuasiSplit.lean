import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero

namespace DefiniteUnitaryGroup
namespace CyclicAlgebraConstruction

def rows (K : Type) [Field K] (n i : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ k : Fin n, i ≤ k → M k = 0}
  add_mem' {M N} h h' k hk := by
    change M k + N k = 0
    rw [h k hk, h' k hk, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c M h k hk := by
    change c • M k = 0
    rw [h k hk, smul_zero]

theorem rows_dim (K : Type) [Field K] {n i : ℕ} (h : i ≤ n) : Module.finrank K (rows K n i) = n * i := by
  let e : rows K n i ≃ₗ[K] ({k : Fin n // (k : ℕ) < i} → Fin n → K) :=
    { toFun := fun M k => M.1 k.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun k => if h : (k : ℕ) < i then g ⟨k, h⟩ else 0,
        fun k hk => dif_neg hk.not_gt⟩
      left_inv := fun M => Subtype.ext (funext fun k => by
        by_cases hk : (k : ℕ) < i
        · exact dif_pos hk
        · exact (dif_neg hk).trans (M.2 k (not_lt.1 hk)).symm)
      right_inv := fun g => funext fun k => dif_pos k.2 }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_fin_lt_of_le h, mul_comm]

def J (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K := of fun k l => if l = k.rev then 1 else 0

theorem J_mul {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (k l : Fin n) :
    (J K n * M) k l = M k.rev l := by simp [J, mul_apply]

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

theorem exists_J (hu : IsUnramifiedOverRat w) : ∃ y : (Matrix (Fin n) (Fin n) (Ew E w))ˣ,
    y.1ᵀ.map (cw C hw) * J _ n * y.1 = 1 := by
  let _ := placeCompletionStarRing C hw
  obtain ⟨p, -, hp⟩ := hu
  rw [← v_alg, map_natCast] at hp
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hps : star (p : Ew E w) = p := star_natCast p
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨a, ha, ha'⟩ := exists_moved C hw
  obtain ⟨b, hb, hb'⟩ := res_ne hv hps hp hf ha ha'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hi : IsIntegralMatrix₆ Valued.v (J (Ew E w) n) := fun i j => by
    simp only [J, of_apply]; split_ifs <;> simp
  obtain ⟨y, -, -, hy⟩ := herm_int hv hβ hβ' hN (h := J _ n) (g := J _ n)
    (Matrix.ext fun i j => by
      simp only [J, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
      exact if_congr (eq_comm.trans Fin.rev_eq_iff) rfl rfl)
    hi hi (Matrix.ext fun i j => by rw [J_mul]; simp [J, one_apply, eq_comm])
  exact ⟨y, hy⟩

include hw in
theorem qs (ho : Odd n) (hu : IsUnramifiedOverRat w)
    (ψ₀ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) : IsQuasiSplitAt B n C w := by
  obtain ⟨ψ, hψ⟩ := (loc_main C hw ho hu).1 ψ₀
  obtain ⟨y, hy⟩ := exists_J (n := n) C hw hu
  let e : LocalAlgebraAt B w ≃ₗ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w) :=
    ψ.toLinearEquiv.trans (y.mulLeftLinearEquiv (Ew E w) _)
  have he : ∀ x, e x = y * ψ x := fun x => rfl
  refine ⟨fun i => (rows _ n i).comap e.toLinearMap, fun i j hij x hx k hk => hx k (le_trans hij hk),
    fun i => ?_, fun i x hx z k hk => ?_, fun i x z hx hz => ?_⟩
  · beta_reduce
    rw [← rows_dim (Ew E w) i.is_le, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  · have := hx k hk
    simp only [LinearEquiv.coe_coe, he] at this ⊢
    funext l
    rw [map_mul, ← mul_assoc, mul_apply]
    simp [this]
  · rw [map_mul, pr_dagger_eq_localDagger C hw]
    apply ψ.injective
    let _ := placeCompletionStarRing C hw
    have h1 : ψ (localDagger C hw (pr B w x)) = (ψ (pr B w x))ᴴ := hψ _
    have h2 : y.1ᴴ * J _ n * y.1 = 1 := hy
    rw [map_mul, map_zero, h1, ← mul_one (_ᴴ), ← h2, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc,
      ← conjTranspose_mul, ← he, ← he]
    refine Matrix.ext fun k l => ?_
    rw [mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [J_mul, conjTranspose_apply]
    by_cases hm : (i : ℕ) ≤ m
    · rw [show e (pr B w x) m = 0 from hx m hm]; simp
    · rw [show e (pr B w z) m.rev = 0 from hz m.rev (by simp only [Fin.val_rev]; omega)]; simp

end CyclicAlgebraConstruction
open CyclicAlgebraConstruction

theorem cyclicAlgebraWithInvolution_holds : CyclicAlgebraWithInvolution := by
  intro n E _ _ _ C S L _ _ _ σ cL a hp h2 hS hs hu h
  have := h.gal
  obtain ⟨B, _, _, _, _, _, ι, u, hP, h1, h3⟩ := exists_B h.dim h.gen h.conj h.norm1
  have ha : a ≠ 0 := by rintro rfl; simpa using h.norm1
  obtain ⟨_, hd⟩ := hP.dim h.dim h.gen ha
  have hc := hP.central h.dim h.gen ha
  have hdiv := fun w (hw : w ∈ S) => hP.div (Ew E w) h.dim h.gen ha hp (h.fld w hw) (h.inn w hw)
  obtain ⟨w₀, hw₀⟩ := id hS
  let _ : DivisionRing B := DivisionRing.ofIsUnitOrEqZero (div_desc _ (hdiv w₀ hw₀))
  have hsp : ∀ w ∉ S, Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) := fun w hw => by
    obtain ⟨y, hy⟩ := h.out w hw
    have := isSimpleRing_baseChange (E := E) (B := B) (Ew E w)
    exact hP.split _ h.dim h.gen ha hy
  refine ⟨B, ‹_›, ‹_›, ‹_›, ‹_›, hc, hd, hS, hs, hsp, hdiv, fun φ => ?_, fun w hw => ?_⟩
  · obtain ⟨j, U, m1, m2, m3, m4, m5⟩ := model h.dim h.gen h.conj h.norm1 φ
    obtain ⟨F, f1, f2⟩ := hP.lift h.dim h.gen ha m1 m2
    have f3 : F (star u) = Uᴴ := by
      have : F (star u) * U = 1 := by rw [← f2, ← map_mul, h3, map_one]
      rw [← mul_one (F _), ← mul_eq_one_comm.1 m5, ← mul_assoc, this, one_mul]
    refine ⟨F, fun e => by rw [← ι.commutes, f1, m3], fun b => ?_⟩
    obtain ⟨f, rfl⟩ := hP.surj b
    simp [Phi_apply, star_sum, conjTranspose_sum, ← h1, f1, f2, f3, m4]
  · obtain ⟨ψ⟩ := hsp w fun e => (hs w e).1 hw
    exact qs C hw (hp.odd_of_ne_two h2) (hu w hw) ψ

end DefiniteUnitaryGroup
end
section

open scoped TensorProduct NumberField Topology Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix

namespace DefiniteUnitaryGroup
namespace HasseNormPrinciple
open CyclicAlgebraConstruction
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {n : ℕ} (N : ReducedNormProperties n E B)
include N

theorem loc_onto {w : Pl E} (D : LocDiv n B w) (c : Ew E w) (hc : c ≠ 0) :
    ∃ x : LocalAlgebraAt B w, reducedNorm₂ n (Ew E w) x = c := by
  let ν : LocalAlgebraAt B w →* Ew E w := ⟨⟨reducedNorm₂ n (Ew E w), N.one _⟩, N.mul _⟩
  let m := WithZero.log (Valued.v c)
  have h : ∀ k : ℤ, ν (D.P ^ k : (LocalAlgebraAt B w)ˣ) = ν D.P ^ k := fun k =>
    map_zpow (ν.comp (Units.coeHom _)) D.P k
  have hv : Valued.v (ν D.P) = WithZero.exp (-1 : ℤ) := D.unif
  have h0 : ν D.P ≠ 0 := fun e => by
    rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  obtain ⟨x, hx⟩ := D.nsurj (c * ν D.P ^ m) (by
    rw [map_mul, map_zpow₀, hv, ← WithZero.exp_zsmul,
      ← WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hc), ← WithZero.exp_add]
    simp [m])
  refine ⟨x * (D.P ^ (-m) : (LocalAlgebraAt B w)ˣ), (map_mul ν _ _).trans ?_⟩
  rw [h, show ν x = _ from hx, _root_.zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ h0)]

theorem approx {S : Finset (Pl E)} (D : ∀ w ∈ S, Nonempty (LocDiv n B w)) (c : E) (hc : c ≠ 0)
    (V : ∀ w : Pl E, Set (Ew E w)) (hV : ∀ w ∈ S, V w ∈ 𝓝 (algebraMap E _ c)) :
    ∃ y : B, ∀ w ∈ S, algebraMap E _ (reducedNorm₂ n E y) ∈ V w := by
  classical
  have h := fun w : S => loc_onto N (D w w.2).some _ ((_root_.map_ne_zero (algebraMap E _)).2 hc)
  choose x hx using h
  let X : Ad E ⊗[E] B := ∑ w : S, singleAdelicAlgebra w.1 (x w)
  have hX : ∀ w : S, pr B w.1 X = x w := fun w => by
    rw [map_sum, Finset.sum_eq_single w, pr_singleAdelicAlgebra]
    · exact fun u _ hu => pr_singleAdelicAlgebra_ne (fun e => hu (Subtype.ext e.symm)) _
    · simp
  have : ∀ᶠ Y in 𝓝 X, ∀ w : S, reducedNorm₂ n (Ew E w.1) (pr B w.1 Y) ∈ V w := Filter.eventually_all.2 fun w =>
    ((N.cont _).comp (continuous_auxiliary w.1)).tendsto' X _ (by rw [Function.comp, hX, hx]) (hV w w.2)
  obtain ⟨_, a, y, rfl⟩ := mem_closure_iff_nhds.1 (dense_B X) _ this
  exact ⟨y, fun w hw => N.rat (Ew E w) y ▸ a ⟨w, hw⟩⟩

variable {S : Finset (Pl E)} {L : Type} [Field L] [Algebra E L] [FiniteDimensional E L]
  {σ : L ≃ₐ[E] L} {cL : L ≃+* L} {a : E}

omit N in
theorem loc_root (hp : n.Prime) (h : Cyc n E S L σ cL a) {θ : L} (hθ : σ θ ≠ θ) {w : Pl E}
    (hw : w ∈ S) : ∀ᶠ c in 𝓝 (0 : Ew E w), ∀ f : E[X], ∀ d : E, algebraMap E _ d = c →
      f = minpoly E θ + C d → f.Monic → f.natDegree = n → Irreducible f ∧
      ∀ (K : Type) [Field K] [Algebra E K] (_ : Ew E w →ₐ[E] K) (ρ : K), aeval ρ f = 0 →
        Nonempty (L →ₐ[E] K) := by
  have := h.gal
  let _ := (h.fld w hw).toField
  let i : L →ₐ[E] Ew E w ⊗[E] L := Algebra.TensorProduct.includeRight
  have hd : Module.finrank (Ew E w) (Ew E w ⊗[E] L) = n := by rw [Module.finrank_baseChange, h.dim]
  have H := near_root (k := Ew E w) (M := Ew E w ⊗[E] L) (θ := i θ) (not_range hθ) (minpoly E θ)
    (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
    (by rw [aeval_algHom_apply, _root_.map_ne_zero]
        exact (Algebra.IsSeparable.isSeparable E θ).aeval_derivative_ne_zero (minpoly.aeval E θ))
  filter_upwards [H] with c ⟨r, h1, h2⟩ f d e1 e2 hm hf
  obtain ⟨a1, a2⟩ := gen_lift (hd ▸ hp) h1 (hm.map (algebraMap E _))
    (by rw [hd, hm.natDegree_map, hf])
    (by rw [aeval_map_algebraMap, e2, map_add, aeval_C, ← h2, ← e1, ← IsScalarTower.algebraMap_apply])
  refine ⟨hm.irreducible_of_irreducible_map _ _ a1, fun K _ _ φ ρ hρ => ?_⟩
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower E (Ew E w) K := .of_algebraMap_eq fun x => (φ.commutes x).symm
  obtain ⟨j⟩ := a2 K ρ (by rwa [aeval_map_algebraMap])
  exact ⟨(j.restrictScalars E).comp i⟩

theorem exists_reducedNorm_eq_of_cyclic (H : HasseNorm) (hp : n.Prime) (hS : S.Nonempty) (h : Cyc n E S L σ cL a)
    {ι : L →ₐ[E] B} {u : B} (hP : Pres n σ a ι u) [Algebra.IsCentral E B]
    (D : ∀ w ∈ S, Nonempty (LocDiv n B w)) (b : E) (hb : b ≠ 0) : ∃ y : B, reducedNorm₂ n E y = b := by
  have := h.gal
  have ha : a ≠ 0 := by rintro rfl; simpa using h.norm1
  have hd := (hP.dim h.dim h.gen ha).2
  have hp' : (Module.finrank E L).Prime := h.dim ▸ hp
  obtain ⟨θ, hθ⟩ : ∃ θ, σ θ ≠ θ := by
    by_contra! e
    have := ord h.dim h.gen
    rw [show σ = 1 from AlgEquiv.ext e, orderOf_one] at this
    exact hp.ne_one this.symm
  have hθ' : θ ∉ (algebraMap E L).range := by rintro ⟨e, rfl⟩; exact hθ (σ.commutes e)
  have hi : IsIntegral E θ := .of_finite E θ
  have hg : (minpoly E θ).natDegree = n := (min_deg hp' hθ').trans h.dim
  have g0 : (minpoly E θ).coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero hi (by rintro rfl; exact hθ (map_zero σ))
  set g := (minpoly E θ).coeff 0 with hg0
  have hβ : (-1) ^ n * b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) hb
  set β := (-1) ^ n * b with hβ0
  have hV := fun w (hw : w ∈ S) =>
    (show Continuous fun t : Ew E w => algebraMap E _ β * t - algebraMap E _ g by fun_prop).tendsto'
      (algebraMap E _ (g / β)) 0 (by rw [← map_mul, mul_div_cancel₀ _ hβ, sub_self])
      (loc_root hp h hθ hw)
  obtain ⟨y₀, hy₀⟩ := approx N D (g / β) (div_ne_zero g0 hβ) _ hV
  let f := minpoly E θ + C (β * reducedNorm₂ n E y₀ - g)
  have hf : f.natDegree = n := by rw [natDegree_add_C, hg]
  have hm : f.Monic := (minpoly.monic hi).add_of_left (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.1 (hg ▸ hp.pos)))
  have hw := fun w hw => hy₀ w hw f _ (by simp) rfl hm hf
  obtain ⟨w₀, hw₀⟩ := hS
  have hirr := (hw w₀ hw₀).1
  have := Fact.mk hirr
  let K := AdjoinRoot f
  have hK : Module.finrank E K = n := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf]
  have : FiniteDimensional E K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField K := NumberField.of_module_finite E K
  have hρ : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨y, hy⟩ := hasse (K := K) H hp' a ha fun v => by
    obtain ⟨w, ⟨φ⟩⟩ := ex_phi E v
    by_cases e : w ∈ S
    · obtain ⟨j⟩ := (hw w e).2 _ φ (algebraMap K _ (AdjoinRoot.root f))
        (by rw [aeval_algebraMap_apply, hρ, map_zero])
      exact onto_emb hp' hθ j _
    · obtain ⟨y, hy⟩ := h.out w e
      exact ⟨_, by rw [norm_tensorProduct_map φ, hy, φ.commutes]⟩
  have := isSimpleRing_baseChange (E := E) (B := B) K
  obtain ⟨ψ⟩ := hP.split K h.dim h.gen ha hy
  obtain ⟨x, hx⟩ := embed hp.pos hd hK ψ (AdjoinRoot.root f)
  have e := reducedNorm_of_root_irreducible N hp.pos hd hm hirr hf (hx f hρ)
  have e' : reducedNorm₂ n E x = b * reducedNorm₂ n E y₀ := by
    rw [e, coeff_add, coeff_C_zero, ← hg0, add_sub_cancel, hβ0, ← mul_assoc, ← mul_assoc, ← mul_pow]
    simp
  have x0 : x ≠ 0 := by
    rintro rfl
    have := hx f hρ
    rw [← coeff_zero_eq_aeval_zero', _root_.map_eq_zero, ← X_dvd_iff] at this
    have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      (irreducible_X.associated_of_dvd hirr this))
    rw [natDegree_X, hf] at this
    exact hp.ne_one this.symm
  have y0 : y₀ ≠ 0 := by
    rintro rfl
    have := reducedNorm_algebraMap_eq_pow N 0
    rw [map_zero, zero_pow hp.ne_zero] at this
    exact nne N x0 (by rw [e', this, mul_zero])
  exact ⟨x * y₀⁻¹, mul_right_cancel₀ (nne N y0) (by rw [← nmul N, inv_mul_cancel_right₀ y0, e'])⟩

end HasseNormPrinciple
open CyclicAlgebraConstruction

theorem tKn' (H : HasseNorm) : TKn := by
  intro n E _ _ _ C S L _ _ _ σ cL a hp h2 hS hs hu h
  have := h.gal
  obtain ⟨B, _, _, _, _, _, ι, u, hP, h1, h3⟩ := exists_B h.dim h.gen h.conj h.norm1
  have ha : a ≠ 0 := by rintro rfl; simpa using h.norm1
  obtain ⟨_, hd⟩ := hP.dim h.dim h.gen ha
  have hc := hP.central h.dim h.gen ha
  have hdiv := fun w (hw : w ∈ S) => hP.div (Ew E w) h.dim h.gen ha hp (h.fld w hw) (h.inn w hw)
  obtain ⟨w₀, hw₀⟩ := id hS
  let _ : DivisionRing B := DivisionRing.ofIsUnitOrEqZero (div_desc _ (hdiv w₀ hw₀))
  have hsp : ∀ w ∉ S, Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) := fun w hw => by
    obtain ⟨y, hy⟩ := h.out w hw
    have := isSimpleRing_baseChange (E := E) (B := B) (Ew E w)
    exact hP.split _ h.dim h.gen ha hy
  have N := reducedNormStatement_holds n E B hp.pos hc hd
  refine ⟨B, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨hc, hd, hS, hs, hsp, hdiv, fun φ => ?_, fun w hw => ?_⟩,
    HasseNormPrinciple.reducedNormSurjectiveNormOne_of_odd N (hp.odd_of_ne_two h2) (HasseNormPrinciple.exists_reducedNorm_eq_of_cyclic N H hp hS h hP
      fun w hw => tDiv n E B w hp hc hd N (hdiv w hw))⟩
  · obtain ⟨j, U, m1, m2, m3, m4, m5⟩ := model h.dim h.gen h.conj h.norm1 φ
    obtain ⟨F, f1, f2⟩ := hP.lift h.dim h.gen ha m1 m2
    have f3 : F (star u) = Uᴴ := by
      have : F (star u) * U = 1 := by rw [← f2, ← map_mul, h3, map_one]
      rw [← mul_one (F _), ← mul_eq_one_comm.1 m5, ← mul_assoc, this, one_mul]
    refine ⟨F, fun e => by rw [← ι.commutes, f1, m3], fun b => ?_⟩
    obtain ⟨f, rfl⟩ := hP.surj b
    simp [Phi_apply, star_sum, conjTranspose_sum, ← h1, f1, f2, f3, m4]
  · obtain ⟨ψ⟩ := hsp w fun e => (hs w e).1 hw
    exact qs C hw (hp.odd_of_ne_two h2) (hu w hw) ψ

theorem tKn (H : HasseNorm) (_ : TLand) : TKn := tKn' H

end DefiniteUnitaryGroup
end

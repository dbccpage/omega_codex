import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioProducts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
noncomputable section
namespace ArtinSoluble.L.Multivectors.ArtinFormalismRatio
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}

section
variable {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] {δ δ' : Kˣ →ₜ* Aˣ} {η η' : K'ˣ →ₜ* Aˣ} {s s' : Weil p}
open Blk (recip weil)

theorem conj_val (h : Conj s (ofChar δ) (ofChar η)) (w) : δ (recip ⟨_, h.conj_mem w⟩) = η (recip w) :=
  Units.ext (by simpa using congrFun (congrFun (h.eq w) ()) ())

theorem conj_unique (h : Conj s (ofChar δ) (ofChar η)) (k : Conj s' (ofChar δ) (ofChar η')) (m : s⁻¹ * s' ∈ weil K) : η = η' :=
  ContinuousMonoidHom.ext <| Blk.recip_surjective.forall.2 fun w => by
    rw [← conj_val h, ← conj_val k, show (⟨_, h.conj_mem w⟩ : weil K) = ⟨_, m⟩ * ⟨_, k.conj_mem w⟩ * ⟨_, m⟩⁻¹ from Subtype.ext (by simp [mul_assoc]),
      map_mul recip, map_mul recip, map_inv, mul_inv_cancel_comm]

theorem pull_eq (h : Conj s (ofChar δ) (ofChar η)) (k : Conj s' (ofChar δ') (ofChar η)) (e : δ' = δ) (m : s⁻¹ * s' ∈ weil K) :
    ∃ c : A, ∀ x : ∀ δ : Kˣ →ₜ* Aˣ, H δ, k.pull (x δ') = c • h.pull (x δ) := by
  subst e
  let t : weil K := ⟨_, m⟩
  have self : Conj t.1 (ofChar δ') (ofChar δ') := ⟨fun w => (t⁻¹ * w * t).2, fun w => by
    ext
    change ofChar δ' (t⁻¹ * w * t) _ _ = _
    rw [Blk.ofChar_apply, Blk.ofChar_apply, map_mul recip, map_mul recip, map_inv, inv_mul_cancel_comm]⟩
  refine ⟨↑(δ' (recip t))⁻¹, fun x => ?_⟩
  conv_rhs => rw [← self.pull_self (x δ'), map_smul, smul_smul, Units.inv_mul, one_smul, h.pull_pull self k (mul_inv_cancel_left _ _)]

variable (K) in
theorem two_half [HasQuad K] : 2 * half K = Module.finrank ℚ_[p] K := by simpa using Fintype.card_of_bijective (enum_bijective K).1
end

theorem exists_coeff {R X M T J : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] (r : I ≃ T × J) (u : T → J → X → M) (f : X → M)
    (h : f ∈ Submodule.span R {g | ∃ m j, g = u m j}) : ∃ c : I → R, ∀ x, f x = ∑ k, c k • u (r k).1 (r k).2 x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := fun k => u (r k).1 (r k).2)).1 <|
    Submodule.span_mono (by rintro _ ⟨m, j, rfl⟩; exact ⟨r.symm (m, j), by simp⟩) h
  exact ⟨c, by simp⟩

variable [IsFiniteZpModule p G] (hp : p ≠ 2)
include hp

theorem holMulti {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} (h : IsAnalytic β loc z) (Φ : Chars G' C → Chars G C) (χ₀ : Chars G C) (π : G →ₜ* G')
    (e : ∀ ψ, χ₀ * ψ.comp π = Φ ψ) : HolMulti {χ | ∀ v i, Off (blk β loc (Φ χ) v i)} fun χ => z (Φ χ) (blk β loc (Φ χ)) :=
  have k (U hU χ) (m : χ ∈ {χ | ∀ v i, Off (blk β loc (Φ χ) v i)} ∩ U) :=
    h.coset hp χ₀ π (δ := fun χ => blk β loc (Φ χ)) (fun ψ => congrArg _ (e ψ).symm) (U := U) hU m.2 m.1
  ⟨fun U hU χ m => (k U hU χ m).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, fun _ => id, fun U hU χ m s hs =>
    (k U hU χ m).imp fun _ h => ⟨_, h.1, h.2.2.2 s hs, h.2.1, fun _ _ _ => by rw [e]⟩⟩

variable {V₁ : Type} [Fintype V₁] {K₁ : V₁ → PField p} [∀ v, FiniteDimensional ℚ_[p] (K₁ v)] [∀ v, HasQuad (K₁ v)] {b : V₁ → V} {s : V₁ → Weil p}
  (hj : ∀ w, ∃ j : K (b w) →ₐ[ℚ_[p]] K₁ w, (∀ x : K (b w), Blk.gal (s w) x = j x) ∧ ∀ σ : Emb p (K₁ w), side (σ.comp j) = side σ) (fit : EdgeOf E loc)
  {δ₁ : Chars G C → Blocks N A K₁} (Fr : ∀ v, Frame (K v)) (Fr₁ : ∀ v, Frame (K₁ v)) {n : ℕ}
include hj fit

theorem isMult_pull {γ : ∀ a : Slot N K₁, (K (b a.1))ˣ →ₜ* Aˣ} (hγ : ∀ a (σ : Emb p (K (b a.1))), wt (γ a) σ = n) (r : ∀ a : Slot N K₁, Fin (half (K (b a.1))))
    (cj : ∀ χ a, Conj (s a.1) (ofChar (twist (γ a) (loc _) χ)) (ofChar (δ₁ χ a.1 a.2.1))) (z : ∀ χ, Multi (δ₁ χ)) (alt : ∀ χ, Alt (z χ)) (t) :
    IsMult E loc (fun χ => z χ fun a => (cj χ a).pull (eAll Fr t _ _ (r a))) fun χ => z χ (ePos Fr₁ t _) := by
  classical
  refine .of_blocks z alt fun w i => ?_
  obtain ⟨j, hj, sd⟩ := hj w
  obtain ⟨u, c, -, key⟩ := (Fr _).pull_exp (Fr₁ w) hp hj
  refine ⟨0, b w, fun _ => ∏ l, (Blk.recip (u (enum _ t l)))⁻¹, fun ζ => .of_forall fun _ _ _ χ _ hi => ?_⟩
  choose m _ hm using hi
  let M (χ : Chars G C) (l) (σ : Emb p (K₁ w)) : A := if σ.comp j = enum _ t (r ⟨w, i, l⟩) then
    Blk.cp p A (c σ) ^ (n + m (enum _ t (r ⟨w, i, l⟩))) * twist (γ ⟨w, i, l⟩) (loc _) χ (Blk.recip (u σ))⁻¹ else 0
  refine ⟨(Matrix.of fun l l' => M χ l (enum _ t l')).det, fun ψ hψ => ⟨.of fun l l' => M (χ * ψ) l (enum _ t l'), ?_, fun l => ?_⟩⟩
  · rw [Algebra.smul_def, map_prod, map_prod, Units.coe_prod, map_prod, ← Matrix.det_mul_row]
    congr 1; ext l l'
    simp only [M, Matrix.of_apply, Blk.twist_apply, Chars.mul_apply, Units.val_mul, map_mul]
    split_ifs <;> ring
  · refine (key A _ _ (cj (χ * ψ) ⟨w, i, l⟩) _ (n + m (enum _ t (r ⟨w, i, l⟩))) ?_).trans
      (.trans ?_ ((enumEquiv _ t).sum_comp fun σ => M (χ * ψ) l σ.1 • (Fr₁ w).exp (δ₁ (χ * ψ) w i) σ.1).symm)
    · rw [wt_twist, wt_mul_comp, hγ ⟨w, i, l⟩, hm, wt_of_unramified (δ := ⇑(ψ.comp (loc (b w)))) fun a h => hψ (loc (b w) a) (fit.mem h)]
      simp
    · rw [Finset.sum_coe_sort _ fun σ => M (χ * ψ) l σ • (Fr₁ w).exp (δ₁ (χ * ψ) w i) σ, cmType, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases e : σ.comp j = enum _ t (r ⟨w, i, l⟩)
      · simp only [M, ← sd σ, e, (enum_bijective _).2, if_true]
      · simp only [M, if_neg e, zero_smul, ite_self]

set_option maxHeartbeats 400000 in
theorem sum [Fintype I] [Nonempty I] [NeZero N] (full : Blk.Full loc) {T : V → Type} [∀ v, Fintype (T v)] (q : ∀ v, I → T v) (onto : ∀ v, (q v).Surjective)
    (deg : ∀ w, Fintype.card (T (b w)) * Module.finrank ℚ_[p] (K (b w)) = Module.finrank ℚ_[p] (K₁ w))
    (fib : ∀ v m, Nat.card {k // q v k = m} = Nat.card {w // b w = v}) {γ : ∀ v, Fin N × T v → (K v)ˣ →ₜ* Aˣ}
    (hγ : ∀ v i (σ : Emb p (K v)), wt (γ v i) σ = n) (ne : ∀ v, Pairwise fun i j => ∃ u, IsUnit ((γ v i u : A) - γ v j u)) (σ : V₁ → Equiv.Perm (Fin N))
    (cj : ∀ χ w i m, Conj (s w) (ofChar (twist (γ (b w) (σ w i, m)) (loc _) χ)) (ofChar (δ₁ χ w i)))
    {δ : I → Chars G C → Blocks N A K} (hδ : ∀ k χ v i, δ k χ v i = twist (γ v (i, q v k)) (loc v) χ)
    (z : I → Chars G C → ∀ δ : Blocks N A K, Multi δ) (z₁ : Chars G C → ∀ δ : Blocks N A K₁, Multi δ) (alt : ∀ χ δ, Alt (z₁ χ δ))
    {Y : I → Set (Chars G C)} (hz : ∀ k, HolMulti (Y k) fun χ => z k χ (δ k χ)) (hz₁ : HolMulti Z fun χ => z₁ χ (δ₁ χ))
    (e : IsMult E loc (fun χ => ∏ k, z k χ _ (ePos Fr true (δ k χ))) Θ) (e₁ : IsMult E loc (fun χ => z₁ χ _ (ePos Fr₁ true (δ₁ χ))) Θ')
    (cross : Cross E Θ Θ') {χ χ' : Chars G C} (hχ : (∀ k, χ ∈ Y k) ∧ χ ∈ Z) (hχ' : (∀ k, χ' ∈ Y k) ∧ χ' ∈ Z)
    (same : ∀ v u, χ' (loc v u) = χ (loc v u)) (same₁ : δ₁ χ' = δ₁ χ) (f : AllPos A K → Position (δ₁ χ))
    (hf : ∀ a, (f · a) ∈ Submodule.span A {g | ∃ m j, g = fun x => (cj χ a.1 a.2.1 m).pull (x _ _ j)}) (x y) :
    z₁ χ _ (f x) * ∏ k, z k χ' _ (y.at (δ k χ')) = (∏ k, z k χ _ (x.at (δ k χ))) * z₁ χ' _ (f y) := by
  classical
  obtain rfl : δ = fun k χ v i => twist (γ v (i, q v k)) (loc v) χ := by funext k χ v i; exact hδ ..
  have r (w) : Fin (half (K₁ w)) ≃ T (b w) × Fin (half (K (b w))) := Fintype.equivOfCardEq (by
    have := deg w
    rw [← two_half, ← two_half] at this
    simp only [Fintype.card_fin, Fintype.card_prod]; linarith)
  let std (χ) (x : AllPos A K) : Position (δ₁ χ) := fun a => (cj χ a.1 a.2.1 (r _ a.2.2).1).pull (x _ _ (r _ a.2.2).2)
  have this (v) : Nonempty (T v) := .map (q v) ‹_›
  let X := {χ | ∀ k, χ ∈ Y k} ∩ Z
  have off : ∀ χ ∈ X, ∀ v i, Off (twist (γ v i) (loc v) χ) := fun χ h v ⟨i, m⟩ => by obtain ⟨k, rfl⟩ := onto v m; exact (hz k).off χ (h.1 k) v i
  have lower (k) := IsProd.multi (γ := γ) (loc := loc) (Z := X) (fun v i => (i, q v k)) (hz k) fun _ m => m.1 k
  have upper : IsProd loc X γ fun χ x => z₁ χ (δ₁ χ) (std χ x) := by
    let z' (χ) := (z₁ χ (δ₁ χ)).compLinearMap fun a => (cj χ a.1 a.2.1 (r a.1 a.2.2).1).pull
    have := IsProd.form (K := K) (γ := γ) (loc := loc) (Z := X) (κ := Slot N K₁) (b ·.1) (fun a => (σ a.1 a.2.1, (r a.1 a.2.2).1)) (fun a => (r a.1 a.2.2).2) z'
    simp only [z', MultilinearMap.compLinearMap_apply] at this
    refine this fun U hU χ m x hx => ?_
    have sec (a : Slot N K₁) := (hx a).pull fun χ => cj χ a.1 a.2.1 (r a.1 a.2.2).1
    exact hz₁.hol U hU χ ⟨m.1.2, m.2⟩ (fun χ a => (cj χ a.1 a.2.1 (r a.1 a.2.2).1).pull (x χ a)) sec
  have val := isMult_pull (δ₁ := δ₁) (n := n) (γ := fun a => γ (b a.1) (σ a.1 a.2.1, (r a.1 a.2.2).1)) hp hj fit Fr Fr₁ (fun a => hγ _ _) (fun a => (r a.1 a.2.2).2)
    (fun χ a => cj χ a.1 a.2.1 (r a.1 a.2.2).1) (fun χ => z₁ χ (δ₁ χ)) (fun χ => alt χ _) true
  have zar : IsZariskiOpen₂ X := zar_inter_of_zar (zar_finite_iInter fun k => (hz k).isZariskiOpen₃) hz₁.isZariskiOpen₃
  have key := main (Fr := Fr) (t := true) (k := n) hp off zar ne (by simpa only [Int.cast_natCast] using hγ) (IsProd.prod .univ lower) upper
    (fun χ c x => ?_) fit full e (val.trans e₁) cross hχ hχ' same x y
  · have move (d d' : ∀ v, Fin N × T v → (K v)ˣ →ₜ* Aˣ) (d₁ d₁' : Blocks N A K₁) (e : d' = d) (e₁ : d₁' = d₁)
        (c : ∀ w i m, Conj (s w) (ofChar (d (b w) (σ w i, m))) (ofChar (d₁ w i))) (c' : ∀ w i m, Conj (s w) (ofChar (d' (b w) (σ w i, m))) (ofChar (d₁' w i))) :
        z₁ χ' d₁' (fun a => (c' a.1 a.2.1 (r _ a.2.2).1).pull (y _ _ (r _ a.2.2).2)) =
          z₁ χ' d₁ fun a => (c a.1 a.2.1 (r _ a.2.2).1).pull (y _ _ (r _ a.2.2).2) := by subst e e₁; rfl
    have move : z₁ χ' _ (std χ' y) = z₁ χ' _ (std χ y) := move (fun v i => twist (γ v i) (loc v) χ) (fun v i => twist (γ v i) (loc v) χ') _ _
      (by ext v i u; simp [same]) same₁ (cj χ) (cj χ')
    have this (w i l) : ∃ M : Fin (half (K₁ w)) → A, ∀ x, f x ⟨w, i, l⟩ = ∑ k, M k • (std χ x ⟨w, i, k⟩ : H (δ₁ χ w i)) := by
      have := exists_coeff (R := A) (r w) (fun m j (x : AllPos A K) => (cj χ w i m).pull (x _ _ j)) (f · ⟨w, i, l⟩)
      exact this (hf ⟨w, i, l⟩)
    choose M hM using this
    have det (ψ x) := map_sum_smul (alt ψ (δ₁ χ)) (x := std χ x) (y := f x) (fun w i => .of (M w i)) fun w i l => hM w i l x
    beta_reduce at key ⊢
    rw [det, det, mul_assoc, key, move, mul_left_comm]
  · let g (v) (m : T v) := ∏ i, ∏ j, c v (twist (γ v (i, m)) (loc v) χ) j
    refine ⟨∏ v, ∏ m, g v m ^ Nat.card {w // b w = v}, ?_, ?_⟩
    · simp only [at_smul, Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) ?_ rfl
      simp only [Fintype.prod_sigma, Fintype.prod_prod_type]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun v _ => (Fintype.prod_fiberwise' (q v) (g v)).symm.trans (Finset.prod_congr rfl fun m _ => ?_)
      rw [← fib v m]; simp
    · simp only [std, map_smul]
      rw [MultilinearMap.map_smul_univ, smul_eq_mul]
      refine congrArg₂ (· * ·) ?_ rfl
      trans ∏ w, ∏ m, g (b w) m
      · simp only [Fintype.prod_sigma, Fintype.prod_prod_type, g]
        refine Finset.prod_congr rfl fun w _ => .trans (Fintype.prod_equiv (σ w) _ _ fun i => ?_) Finset.prod_comm
        rw [← Fintype.prod_prod_type']
        exact Fintype.prod_equiv (r w) _ _ fun _ => rfl
      · rw [← Fintype.prod_fiberwise' b fun v => ∏ m, g v m]
        simp [Finset.prod_pow]

end ArtinSoluble.L.Multivectors.ArtinFormalismRatio

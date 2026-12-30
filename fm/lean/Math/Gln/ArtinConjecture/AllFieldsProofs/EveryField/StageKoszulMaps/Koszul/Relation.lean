import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Maps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂

section pre_d
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}

theorem pre_d (h : IsStep X S π σ) (i : ℤ) (x) :
    (pre h (i + 1) (((kernelComplex₃ (resT X S π)).d i (i + 1)).hom x)).1 = d ((pre h i x).1) := by
  apply (h.exact_end false).2.1
  rw [endIn_pre, ← (h.exact_end false).1.comm, endIn_pre]
  exact (X.valid_sys (S := S) (U := cong p K (n + n')) (π := π) (A := X.allow S (types n n' .univ))).isDifferentialGraded₂.val_d rfl x.1
end pre_d

theorem val_units_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) (i : ℤ) (u : ℤˣ) (z : h.cx.X i) :
    h.val i (u • z) = u • h.val i z := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

section kos
variable {p n M r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {S : Set (Pl K)} {B : Blk n M K} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} [NeZero n]
  (c : IsChar p S δ) (le : B.V ⊆ S) {χ χ' : (Af K)ˣ →* Rˣ} {k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R}
  (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) {t : Fin r → R} (hk : IsKosFam k t)
include c le cl e hk

theorem koszulMap_differential (V : Rep.{0} R (GroupTimesTorus n M K)) (J : Finset (Fin r)) {m : ℤ} {y} (hy : y ∈ DifferentialGrading.X m) :
    TwistedKoszulComposite X S B δ V χ χ' (k J) (d y) = d (TwistedKoszulComposite X S B δ V χ χ' (k J) y) +
      (m - ((deg K * n : ℕ) + J.card : ℤ) - 1).negOnePow • ∑ a ∈ Jᶜ, ((-1) ^ {b ∈ J | b < a}.card * t a) • TwistedKoszulComposite X S B δ V χ χ' (k (insert a J)) y := by
  have fh := face_hom X S B δ c le V
  have := kMap_d X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (hk.comp (twTwo_hom X S δ cl e)) J (fh.deg hy)
  simp only [koszulMap_apply₂, ← fh.comm]
  rw [this, show m + -((deg K * n : ℕ) : ℤ) - J.card - 1 = m - ((deg K * n : ℕ) + J.card : ℤ) - 1 by ring]

theorem val_phi (V : Rep.{0} R (GroupTimesTorus n M K)) (J : Finset (Fin r)) {i j : ℤ} (hj : j = i + ((deg K * n : ℕ) + J.card)) (x) :
    (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j (phi X S B δ c le χ χ' k V J i j x) =
      ((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow • TwistedKoszulComposite X S B δ V χ χ' (k J) (pre (isStepH X S B δ c le V) i x).1 := by
  exact (val_units_smul _ j _ _).trans (congrArg _ (IsDifferentialGraded.val_entry _ _ (koszulMap_degree c le cl e hk V J) (by omega) _))
end kos

theorem kos_alg {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] (s1 ε s0 u : ℤˣ) (sa : ι → ℤˣ) (c : ι → R) (D : M) (La : ι → M)
    (T : Finset ι) (h1 : s1 = ε * s0) (h2 : ∀ a ∈ T, sa a = s1 * u) :
    s1 • (D + u • ∑ a ∈ T, c a • La a) - ε • s0 • D = ∑ a ∈ T, c a • sa a • La a := by
  rw [smul_add, h1, mul_smul, add_sub_cancel_left, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h2 a ha, h1]
  simp only [Units.smul_def, mul_smul]
  rw [smul_comm ((u : ℤ)) (c a), smul_comm ((s0 : ℤ)) (c a), smul_comm ((ε : ℤ)) (c a)]

section kos2
variable {p n M r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {S : Set (Pl K)} {B : Blk n M K} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} [NeZero n]
  (c : IsChar p S δ) (le : B.V ⊆ S) {χ χ' : (Af K)ˣ →* Rˣ} {k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R}
  (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) {t : Fin r → R} (hk : IsKosFam k t)
include c le cl e hk

theorem phi_isKos (V : Rep.{0} R (GroupTimesTorus n M K)) : IsKos ((deg K * n : ℕ) : ℤ) t (phi X S B δ c le χ χ' k V) := by
  intro J i j hij
  refine LinearMap.ext fun x => IsDifferentialGraded.val_injective (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂ ?_
  set gJ : ℤ := ((deg K * n : ℕ) : ℤ) + J.card with hgJ
  have hh := isStepH X S B δ c le V
  have ym : (pre hh i x).1 ∈ DifferentialGrading.X (-i) := (pre hh i x).2
  have lhs : ((ArtinAllFields.CyclicPatchedModules.comp 1 (phi X S B δ c le χ χ' k V J) (ArtinAllFields.CyclicPatchedModules.dif ((highChainRestrictionKernel X S B δ).obj V)) -
      gJ.negOnePow • ArtinAllFields.CyclicPatchedModules.comp gJ (ArtinAllFields.CyclicPatchedModules.dif ((lowChainFunctor X S B (Fin.init δ)).obj V)) (phi X S B δ c le χ χ' k V J)) i j) x =
      phi X S B δ c le χ χ' k V J (i + 1) j ((((highChainRestrictionKernel X S B δ).obj V).d i (i + 1)).hom x) -
        gJ.negOnePow • ((((lowChainFunctor X S B (Fin.init δ)).obj V).d (i + gJ) j).hom (phi X S B δ c le χ χ' k V J i (i + gJ) x)) := rfl
  have A : (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j
      (phi X S B δ c le χ χ' k V J (i + 1) j ((((highChainRestrictionKernel X S B δ).obj V).d i (i + 1)).hom x)) =
      ((((deg K * n : ℕ) : ℤ) + J.card) * (i + 1) + J.card).negOnePow • TwistedKoszulComposite X S B δ V χ χ' (k J) (d (pre hh i x).1) := by
    refine (val_phi c le cl e hk V J (i := i + 1) (by omega) _).trans ?_
    exact congrArg _ (congrArg _ (pre_d hh i x))
  have Bv : (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j
      ((((lowChainFunctor X S B (Fin.init δ)).obj V).d (i + gJ) j).hom (phi X S B δ c le χ χ' k V J i (i + gJ) x)) =
      ((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow • d (TwistedKoszulComposite X S B δ V χ χ' (k J) (pre hh i x).1) := by
    refine (IsDifferentialGraded.val_d _ (by omega) _).trans ?_
    rw [val_phi c le cl e hk V J (i := i) (by rw [hgJ]) x, Units.smul_def, Units.smul_def, map_zsmul]
  have RHS : (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j
      (∑ a ∈ Jᶜ, (((-1) ^ {b ∈ J | b < a}.card * t a) • phi X S B δ c le χ χ' k V (insert a J) i j) x) =
      ∑ a ∈ Jᶜ, ((-1) ^ {b ∈ J | b < a}.card * t a) • ((((deg K * n : ℕ) : ℤ) + (insert a J).card) * i + (insert a J).card).negOnePow •
        TwistedKoszulComposite X S B δ V χ χ' (k (insert a J)) (pre hh i x).1 :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun a ha => (LinearMap.map_smul _ _ _).trans (congrArg _
      (val_phi c le cl e hk V (insert a J) (i := i) (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ha)]; push_cast; omega) x)))
  rw [ArtinAllFields.CyclicPatchedModules.comm, lhs, LinearMap.sum_apply]
  refine ((map_sub _ _ _).trans (congrArg₂ (· - ·) A ((val_units_smul _ _ _ _).trans (congrArg _ Bv)))).trans (Eq.trans ?_ RHS.symm)
  rw [koszulMap_differential c le cl e hk V J ym]
  refine kos_alg _ _ _ _ _ _ _ _ _ ?_ fun a ha => ?_
  · rw [← Int.negOnePow_add]; congr 1; ring
  · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ha), ← Int.negOnePow_add]
    exact (Int.negOnePow_eq_iff _ _).2 ⟨i + 1, by push_cast; ring⟩
end kos2
end ArtinAllFieldsProofs.StageKoszulMapReduction

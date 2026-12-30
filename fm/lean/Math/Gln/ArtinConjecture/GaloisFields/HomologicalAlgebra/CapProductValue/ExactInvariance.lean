import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.LevelInvariance
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open Matrix

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

theorem cob_short {B : Type} [AddCommGroup B] (θ : List (GL (Fin N) K) → B) (hn : θ [] = 0)
    (l : List (GL (Fin N) K)) (hl : l.length ≤ 1) : cob θ l = 0 := by
  match l, hl with
  | [], _ => rfl
  | [x], _ => rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ArtinGaloisProofs.EilenbergZilberSlant.cob_nil, hn, sub_zero]

theorem cob_erase_apply {B : Type} [AddCommGroup B] (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → B)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    cob F s a = ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • F (s.eraseIdx j) a := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.cob_erase]; simp [Finset.sum_apply]

variable (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

theorem cap_cob (T : ℕ) (f : Chain K N) (hdeg : ∀ x ∈ f.support, x.1.length = T)
    (hst : ∀ C : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (δ → ℂ), (∀ t, ¬ Spans t → C t = 0) →
      (∀ γ t a, ∀ u ∈ U, C (t.map (γ * ·)) (iK K N γ * a * u) = C t a) → integ f (cob C) = 0)
    {r : ℕ} (c : Ker K N ℂ δ δ) (hc : IsAbsoluteCochain V U r c) (hcob : cob c = 0)
    (hrel : ∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) (hnil : c [] = 0)
    (θ : AdelicCochain K N ℂ δ) (hθ : IsComplexCochain V U θ) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    cap f c (cob θ) s a = (if 2 ≤ s.length ∧ s.length ≤ T then (1 : ℤ) else 0) • cob (cap f c θ) s a := by
  by_cases hp : 2 ≤ s.length ∧ s.length ≤ T
  swap
  · rw [if_neg hp, zero_smul]
    unfold cap
    rw [integ_zero, smul_zero]
    intro x hx
    have hT := hdeg x hx
    by_cases h0 : s.length = 0
    · rw [List.length_eq_zero_iff.1 h0, eilenbergZilber_nil_left_eq_zero]; simp
    by_cases h1 : s.length = 1
    · rw [h1, cob_short θ hθ.nil _ (by simp)]; simp
    · rw [List.drop_eq_nil_of_le (by omega), eilenbergZilber_nil_right_eq_zero]; simp
  rw [if_pos hp, one_smul]
  obtain ⟨k, hk⟩ : ∃ k, s.length = k + 2 := ⟨s.length - 2, by omega⟩
  let C : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (δ → ℂ) := fun t a' => θ (t.take (k + 1)) a' ᵥ* ez c s (t.drop k) a a'
  have hrelC : ∀ t, ¬ Spans t → C t = 0 := by
    intro t ht; funext a'
    simp only [C]
    rw [shuffle_value_eq_zero_of_not_spans c hrel s _ (fun h => ht (spans_mono h (fun γ hγ => List.mem_of_mem_drop hγ)))]
    simp
  have hinvC : ∀ γ t a', ∀ u ∈ U, C (t.map (γ * ·)) (iK K N γ * a' * u) = C t a' := by
    intro γ t a' u hu
    simp only [C]
    have e1 : (t.map (γ * ·)).take (k + 1) = (t.take (k + 1)).map (γ * ·) := by simp
    have e2 : (t.map (γ * ·)).drop k = (t.drop k).map (γ * ·) := by simp
    rw [e1, e2, hθ.right u hu, shuffle_value_mul_level_right V U hc _ _ _ _ _ hu, eilenbergZilber_equivariant_right V U hc, ← Matrix.vecMul_vecMul, hθ.left]
  have hS := hst C hrelC hinvC
  have hM : ∀ (l : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N), cob (fun l => ez c s l a a') l =
      ∑ j ∈ Finset.range (k + 2), ((-1 : ℤ) ^ (k + 2) * (-1) ^ j) • ez c (s.eraseIdx j) l a a' := by
    intro l a'
    have h1 := cob_hom (ev2 (δ := δ) a a') l (fun l => ez c s l)
    simp only [ev2, AddMonoidHom.mk'_apply] at h1
    rw [h1, coboundary_shuffle_swap_of_cocycle c hcob hnil s l, ArtinGaloisProofs.EilenbergZilberLists.cob_erase, hk]
    simp [Finset.sum_apply, mul_smul, Finset.mul_sum]
  have hsign : ∀ j : ℕ, (-1 : ℤ) ^ k * ((-1) ^ (k + 2) * (-1) ^ j) = (-1) ^ j := by
    intro j; rw [← mul_assoc, ← pow_add, show k + (k + 2) = 2 * (k + 1) by ring, pow_mul]; simp
  have hpt : ∀ x ∈ f.support, cob C x.1 x.2 =
      cob θ (x.1.take (k + 2)) x.2 ᵥ* ez c s (x.1.drop (k + 1)) a x.2 +
      ∑ j ∈ Finset.range (k + 2), ((-1 : ℤ) ^ j) • (θ (x.1.take (k + 1)) x.2 ᵥ* ez c (s.eraseIdx j) (x.1.drop k) a x.2) := by
    intro x hx
    have hT := hdeg x hx
    rw [cob_apply]
    have h2 := cup_cob k (fun l => θ l x.2) (fun l => ez c s l a x.2) x.1 (by omega)
    rw [h2, ← cob_apply, hM]
    congr 1
    have h3 := map_sum (vecMulAddHomMatrix (θ (x.1.take (k + 1)) x.2))
      (fun j => ((-1 : ℤ) ^ (k + 2) * (-1) ^ j) • ez c (s.eraseIdx j) (x.1.drop k) a x.2) (Finset.range (k + 2))
    simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply, map_zsmul] at h3
    rw [h3, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul, hsign]
  rw [integ_congr f _ (fun t a' => cob θ (t.take (k + 2)) a' ᵥ* ez c s (t.drop (k + 1)) a a' +
      ∑ j ∈ Finset.range (k + 2), ((-1 : ℤ) ^ j) • (θ (t.take (k + 1)) a' ᵥ* ez c (s.eraseIdx j) (t.drop k) a a')) hpt,
    integ_add, integ_sum] at hS
  have hP := eq_neg_iff_add_eq_zero.2 hS
  rw [cob_erase_apply, hk]
  have hQ : ∀ j ∈ Finset.range (k + 2), ((-1 : ℤ) ^ j) • cap f c θ (s.eraseIdx j) a =
      ((-1 : ℤ) ^ (k + 1)) • integ f (fun t a' => ((-1 : ℤ) ^ j) • (θ (t.take (k + 1)) a' ᵥ* ez c (s.eraseIdx j) (t.drop k) a a')) := by
    intro j hj
    have hl : (s.eraseIdx j).length = k + 1 := by
      rw [List.length_eraseIdx_of_lt (by rw [hk]; exact Finset.mem_range.1 hj), hk]; rfl
    unfold cap
    rw [hl, show k + 1 - 1 = k by omega, smul_comm]
    congr 1
    exact (integ_hom (DistribSMul.toAddMonoidHom (δ → ℂ) ((-1 : ℤ) ^ j)) f _).symm
  rw [Finset.sum_congr rfl hQ, ← Finset.smul_sum]
  unfold cap
  rw [hk, show k + 2 - 1 = k + 1 by omega, hP, pow_succ (-1 : ℤ) (k + 1), mul_neg_one, neg_smul, smul_neg, neg_neg]

theorem cap_equiv (f : Chain K N) {r : ℕ} (c : Ker K N ℂ δ δ) (hc : IsAbsoluteCochain V U r c) (θ : AdelicCochain K N ℂ δ)
    (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    cap f c θ (s.map (γ * ·)) (iK K N γ * a) ᵥ* V γ = cap f c θ s a := by
  unfold cap
  rw [List.length_map]
  have h := map_zsmul (vecMulAddHomVector (V γ)) ((-1 : ℤ) ^ s.length)
    (integ f fun t a' => θ (t.take s.length) a' ᵥ* ez c (s.map (γ * ·)) (t.drop (s.length - 1)) (iK K N γ * a) a')
  simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply] at h
  rw [h]
  congr 1
  have h2 := integ_hom (vecMulAddHomVector (V γ)) f
    (fun t a' => θ (t.take s.length) a' ᵥ* ez c (s.map (γ * ·)) (t.drop (s.length - 1)) (iK K N γ * a) a')
  simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply] at h2
  rw [← h2]
  congr 1; funext t a'
  rw [Matrix.vecMul_vecMul, eilenbergZilber_equivariant_left V U hc]

theorem cap_rightU (f : Chain K N) {r : ℕ} (c : Ker K N ℂ δ δ) (hc : IsAbsoluteCochain V U r c) (θ : AdelicCochain K N ℂ δ)
    (s : List (GL (Fin N) K)) (a u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ U) : cap f c θ s (a * u) = cap f c θ s a := by
  unfold cap
  congr 2; funext t a'
  rw [shuffle_value_mul_level_left V U hc _ _ _ _ _ hu]

theorem xi_cap (T : ℕ) (f : Chain K N) (hdeg : ∀ x ∈ f.support, x.1.length = T)
    (hst : ∀ C : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (δ → ℂ), (∀ t, ¬ Spans t → C t = 0) →
      (∀ γ t a, ∀ u ∈ U, C (t.map (γ * ·)) (iK K N γ * a * u) = C t a) → integ f (cob C) = 0)
    {r : ℕ} (c : Ker K N ℂ δ δ) (hc : IsAbsoluteCochain V U r c) (hcob : cob c = 0)
    (hrel : ∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) (hnil : c [] = 0)
    (ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ) (hξ : ∀ θ, IsComplexCochain V U θ → ξ (cob θ) = 0) (η η₁ : AdelicCochain K N ℂ δ)
    (hex : Exact (IsComplexCochain V U) (fun s a => η s a - η₁ s a)) : ξ (cap f c η) = ξ (cap f c η₁) := by
  obtain ⟨θ, hθ, hθe⟩ := hex
  have hη : η = fun s a => η₁ s a + cob θ s a := by
    funext s a
    have := congrFun (congrFun hθe s) a
    rw [this]; abel
  have hsplit : cap f c η = cap f c η₁ + cap f c (cob θ) := by
    funext s a
    rw [hη]
    unfold cap
    simp only [Pi.add_apply]
    rw [← smul_add, ← integ_add]
    simp only [Matrix.add_vecMul]
  let Ψ : AdelicCochain K N ℂ δ := fun s a => (if 1 ≤ s.length ∧ s.length + 1 ≤ T then (1 : ℤ) else 0) • cap f c θ s a
  have hΨ : IsComplexCochain V U Ψ := by
    refine ⟨?_, ?_, ?_⟩
    · funext a; simp [Ψ]
    · intro γ s a
      simp only [Ψ, List.length_map]
      have h := map_zsmul (vecMulAddHomVector (V γ)) (if 1 ≤ s.length ∧ s.length + 1 ≤ T then (1 : ℤ) else 0)
        (cap f c θ (s.map (γ * ·)) (iK K N γ * a))
      simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply] at h
      rw [h, cap_equiv V U f c hc]
    · intro u hu s a
      simp only [Ψ]
      rw [cap_rightU V U f c hc θ s a u hu]
  have hcobΨ : cap f c (cob θ) = cob Ψ := by
    funext s a
    rw [cap_cob V U T f hdeg hst c hc hcob hrel hnil θ hθ s a, cob_erase_apply, cob_erase_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hl : (s.eraseIdx j).length = s.length - 1 := List.length_eraseIdx_of_lt (Finset.mem_range.1 hj)
    have hj' := Finset.mem_range.1 hj
    simp only [Ψ, hl]
    rw [smul_comm]
    congr 2
    by_cases h : 2 ≤ s.length ∧ s.length ≤ T
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [hsplit, map_add, hcobΨ, hξ Ψ hΨ, add_zero]

end ArtinGaloisProofs.CapCoboundaryValue

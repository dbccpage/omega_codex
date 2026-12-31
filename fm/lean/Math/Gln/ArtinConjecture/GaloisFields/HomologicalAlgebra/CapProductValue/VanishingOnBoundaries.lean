import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.SlantCochain
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open ArtinGalois.FundamentalChainEigenclass
open Matrix
open scoped Classical

section gen
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
variable (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

theorem coboundary_shuffle_right_eq_sum_eraseIdx (c : Ker K N ℂ δ δ) (hcob : cob c = 0) (hnil : c [] = 0) (s l : List (GL (Fin N) K))
    (a a' : FiniteAdelicGeneralLinear₂ K N) : cob (fun l => ez c s l a a') l =
      ((-1 : ℤ) ^ s.length) • ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • ez c (s.eraseIdx j) l a a' := by
  have h1 := cob_hom (ev2 (δ := δ) a a') l (fun l => ez c s l)
  simp only [ev2, AddMonoidHom.mk'_apply] at h1
  rw [h1, coboundary_shuffle_swap_of_cocycle c hcob hnil s l, ArtinGaloisProofs.EilenbergZilberLists.cob_erase]
  simp [Finset.sum_apply]

theorem isCx_coboundary (Φ : AdelicCochain K N ℂ δ) (hΦ : IsComplexCochain V U Φ) : IsComplexCochain V U (cob Φ) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro γ s a
    rw [cob_erase_apply, cob_erase_apply, List.length_map]
    have h := map_sum (vecMulAddHomVector (V γ)) (fun j => ((-1 : ℤ) ^ j) • Φ ((s.map (γ * ·)).eraseIdx j) (iK K N γ * a))
      (Finset.range s.length)
    simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply, map_zsmul] at h
    rw [h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [List.eraseIdx_map, hΦ.left]
  · intro u hu s a
    rw [cob_erase_apply, cob_erase_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hΦ.right u hu]

theorem isCx_sub_of_isCx (Φ Ψ : AdelicCochain K N ℂ δ) (hΦ : IsComplexCochain V U Φ) (hΨ : IsComplexCochain V U Ψ) : IsComplexCochain V U (Φ - Ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hΦ.nil, hΨ.nil]
  · intro γ s a
    simp only [Pi.sub_apply]
    rw [Matrix.sub_vecMul, hΦ.left, hΨ.left]
  · intro u hu s a
    simp only [Pi.sub_apply]
    rw [hΦ.right u hu, hΨ.right u hu]

theorem isCx_finset_sum {ι : Type} (S : Finset ι) (Φ : ι → AdelicCochain K N ℂ δ) (hΦ : ∀ i ∈ S, IsComplexCochain V U (Φ i)) :
    IsComplexCochain V U (∑ i ∈ S, Φ i) := by
  refine ⟨?_, ?_, ?_⟩
  · funext a; simp only [Finset.sum_apply]; exact Finset.sum_eq_zero (fun i hi => by rw [(hΦ i hi).nil]; rfl)
  · intro γ s a
    simp only [Finset.sum_apply]
    have h := map_sum (vecMulAddHomVector (V γ)) (fun i => Φ i (s.map (γ * ·)) (iK K N γ * a)) S
    simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply] at h
    rw [h]
    exact Finset.sum_congr rfl (fun i hi => (hΦ i hi).left γ s a)
  · intro u hu s a
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i hi => (hΦ i hi).right u hu s a)

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N) {E : Type} [Fintype E] [DecidableEq E]
  {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d))

theorem neg_one_pow_smul_complex_eq_zsmul (k : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] (y : M) :
    ((-1 : ℂ) ^ k) • y = ((-1 : ℤ) ^ k) • y := by
  rw [← Int.cast_smul_eq_zsmul ℂ]; simp

theorem isCx_Lc_of_isAbsoluteCochain (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) {r : ℕ}
    (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain V U r c) (q : ℕ) (l : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N)
    (v : X.δ → ℂ) : IsComplexCochain V U (SlantCochain X eq c q l a' v) := by
  refine ⟨?_, ?_, ?_⟩
  · funext a; simp [SlantCochain]
  · intro γ s a
    unfold SlantCochain
    rw [List.length_map]
    split_ifs
    · rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, eilenbergZilber_equivariant_left V U hc]
    · simp
  · intro u hu s a
    unfold SlantCochain
    split_ifs
    · rw [shuffle_value_mul_level_left V U hc _ _ _ _ _ hu]
    · rfl

theorem eval_capProductFunctional_eq_zero_of_not_spans (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ) (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d))
    (hrel : ∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) (q : ℕ) (b : VCh X) (hb : ∀ x ∈ b.support, ¬ Spans x.1) :
    evV X (CapProductFunctional X eq ξ c q) b = 0 := by
  unfold evV Finsupp.sum
  refine Finset.sum_eq_zero (fun x hx => ?_)
  show CapProductFunctional X eq ξ c q x.1 x.2 (b x) = 0
  rw [Fc_apply_eq_Lc]
  have : SlantCochain X eq c q x.1 x.2 (b x) = 0 := by
    funext s a
    unfold SlantCochain
    split_ifs
    · rw [shuffle_value_eq_zero_of_not_spans c hrel s x.1 (hb x hx)]; simp
    · rfl
  rw [this, map_zero]

def Psi (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    AdelicCochain K N ℂ (E → 𝒱.d) := fun s a => if s.length = q then (fun j => v (eq.symm j)) ᵥ* ez c s r a a' else 0

theorem isCx_Psi_of_isAbsoluteCochain (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) {r : ℕ}
    (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain V U r c) (q : ℕ) (l : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N)
    (v : X.δ → ℂ) : IsComplexCochain V U (Psi X eq c q l a' v) := by
  refine ⟨?_, ?_, ?_⟩
  · funext a; simp [Psi, eilenbergZilber_nil_left_eq_zero]
  · intro γ s a
    unfold Psi
    rw [List.length_map]
    split_ifs
    · rw [Matrix.vecMul_vecMul, eilenbergZilber_equivariant_left V U hc]
    · simp
  · intro u hu s a
    unfold Psi
    split_ifs
    · rw [shuffle_value_mul_level_left V U hc _ _ _ _ _ hu]
    · rfl

theorem Lc_bd (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hcob : cob c = 0) (hnil : c [] = 0) (q : ℕ)
    (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    (∑ k ∈ Finset.range r.length, ((-1 : ℤ) ^ k) • SlantCochain X eq c q (r.eraseIdx k) a' v) = cob (Psi X eq c q r a' v) := by
  funext s a
  rw [cob_erase_apply, Finset.sum_apply, Finset.sum_apply]
  by_cases hs : s.length = q + 1
  · have h1 : ∀ k ∈ Finset.range r.length, (((-1 : ℤ) ^ k) • SlantCochain X eq c q (r.eraseIdx k) a' v) s a =
        ((-1 : ℤ) ^ (q + 1)) • vecMulAddHomMatrix (fun j => v (eq.symm j)) (((-1 : ℤ) ^ k) • ez c s (r.eraseIdx k) a a') := by
      intro k _
      simp only [Pi.smul_apply, SlantCochain, if_pos hs, map_zsmul, vecMulAddHomMatrix, AddMonoidHom.mk'_apply]
      rw [smul_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, ← map_sum]
    have h2 := ArtinGaloisProofs.EilenbergZilberLists.cob_erase r (fun l => ez c s l a a')
    rw [← h2, coboundary_shuffle_right_eq_sum_eraseIdx c hcob hnil, map_zsmul, smul_smul, hs, ← pow_add,
      show q + 1 + (q + 1) = 2 * (q + 1) by ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_smul, map_sum, map_zsmul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have hl : (s.eraseIdx j).length = q := by rw [List.length_eraseIdx_of_lt (by omega)]; omega
    simp only [Psi, hl, if_true, vecMulAddHomMatrix, AddMonoidHom.mk'_apply]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      have hl : (s.eraseIdx j).length ≠ q := by rw [List.length_eraseIdx_of_lt hj']; omega
      simp [Psi, hl]
    · intro k _
      simp [SlantCochain, hs]

theorem eval_capProductFunctional_boundary (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))
    (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ) (hξ : ∀ θ, IsComplexCochain V U θ → ξ (cob θ) = 0) {r : ℕ}
    (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain V U r c) (hcob : cob c = 0) (hnil : c [] = 0) (q : ℕ)
    (w : VCh X) : evV X (CapProductFunctional X eq ξ c q) (bdV X w) = 0 := by
  unfold bdV evV
  rw [Finsupp.sum_sum_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _), Finsupp.sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [← Finsupp.sum_finset_sum_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
  refine (Finset.sum_congr rfl (fun k _ => ?_) :
    _ = ∑ k ∈ Finset.range x.1.length, ξ (((-1 : ℤ) ^ k) • SlantCochain X eq c q (x.1.eraseIdx k) x.2 (w x))).trans ?_
  · rw [Finsupp.sum_single_index (by simp)]
    show CapProductFunctional X eq ξ c q (x.1.eraseIdx k) x.2 (((-1 : ℂ) ^ k) • w x) = _
    rw [Fc_apply_eq_Lc, Lc_smul, map_smul, map_zsmul, neg_one_pow_smul_complex_eq_zsmul]
  · rw [← map_sum, Lc_bd X eq c hcob hnil, hξ _ (isCx_Psi_of_isAbsoluteCochain X eq V U c hc q _ _ _)]

end ArtinGaloisProofs.CapCoboundaryValue

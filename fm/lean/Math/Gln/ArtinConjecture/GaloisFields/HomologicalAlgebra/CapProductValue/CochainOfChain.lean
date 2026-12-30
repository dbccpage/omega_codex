import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.VanishingOnCycles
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

theorem shuffle_coboundary_leibniz (β : Ker K N ℂ δ δ) (hnil : β [] = 0) (s l : List (GL (Fin N) K)) (a a' : FiniteAdelicGeneralLinear₂ K N) :
    ez (cob β) s l a a' = ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • ez β (s.eraseIdx j) l a a' +
      ((-1 : ℤ) ^ (s.length + 1)) • cob (fun l => ez β s l a a') l := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberSlant.sh_cob, hnil]
  simp only [ite_self, add_zero, Pi.add_apply, Pi.smul_apply]
  rw [ArtinGaloisProofs.EilenbergZilberLists.cob_erase]
  have h1 := cob_hom (ev2 (δ := δ) a a') l (fun l => ArtinGaloisProofs.EilenbergZilberSlant.sh s l β)
  simp only [ev2, AddMonoidHom.mk'_apply] at h1
  rw [← h1]
  simp only [Finset.sum_apply, Pi.smul_apply, ← ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, Pi.zero_apply, add_zero]

theorem isCx_zsmul_of_isCx (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (n : ℤ) (Φ : AdelicCochain K N ℂ δ)
    (hΦ : IsComplexCochain V U Φ) : IsComplexCochain V U (n • Φ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hΦ.nil]
  · intro γ s a
    have h := map_zsmul (vecMulAddHomVector (V γ)) n (Φ (s.map (γ * ·)) (iK K N γ * a))
    simp only [vecMulAddHomVector, AddMonoidHom.mk'_apply] at h
    simp only [Pi.smul_apply]
    rw [h, hΦ.left]
  · intro u hu s a
    simp only [Pi.smul_apply]
    rw [hΦ.right u hu]
end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N) {E : Type} [Fintype E] [DecidableEq E]
  {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d)) (L : X.Z → GL (Fin N) K)

def SlantCochainOfChain (κ : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) : AdelicCochain K N ℂ (E → 𝒱.d) :=
  ∑ c ∈ z.support, SlantCochain X eq κ q (lab X L c) c.1 (z c)

theorem Gz_apply_eq_ite_sum (κ : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : SlantCochainOfChain X eq L κ q z s a = if s.length = q + 1 then ((-1 : ℤ) ^ (q + 1)) •
      ∑ c ∈ z.support, (fun j => z c (eq.symm j)) ᵥ* ez κ s (lab X L c) a c.1 else 0 := by
  unfold SlantCochainOfChain
  rw [Finset.sum_apply, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_); simp [SlantCochain, h]
  · exact Finset.sum_eq_zero (fun c _ => by simp [SlantCochain, h])

theorem swap_sum (κ : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hcob : cob κ = 0) (hnil : κ [] = 0) {m : ℕ} (z : X.SimplexChains m)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    (∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) •
      ∑ c ∈ z.support, (fun j => z c (eq.symm j)) ᵥ* ez κ (s.eraseIdx j) (lab X L c) a c.1) =
    ((-1 : ℤ) ^ s.length) • ∑ c ∈ z.support, (fun j => z c (eq.symm j)) ᵥ* cob (fun l => ez κ s l a c.1) (lab X L c) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [coboundary_shuffle_right_eq_sum_eraseIdx κ hcob hnil]
  have h := map_zsmul (vecMulAddHomMatrix (fun j => z c (eq.symm j))) ((-1 : ℤ) ^ s.length)
    (∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • ez κ (s.eraseIdx j) (lab X L c) a c.1)
  simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply] at h
  rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_smul]
  have h2 := map_sum (vecMulAddHomMatrix (fun j => z c (eq.symm j)))
    (fun j => ((-1 : ℤ) ^ j) • ez κ (s.eraseIdx j) (lab X L c) a c.1) (Finset.range s.length)
  simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply, map_zsmul] at h2
  rw [h2]

theorem coboundary_slantCochainOfChain {r : ℕ} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ) (hM : Match X e Φ 𝒱 k X.U eq) (hL : IsLabelling₂ X L)
    (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r c) (hcob : cob c = 0) (hnil : c [] = 0)
    (q : ℕ) {m : ℕ} (z : X.SimplexChains m) (hz : X.Cycle false z) : cob (SlantCochainOfChain X eq L c q z) = 0 := by
  funext s a
  rw [cob_erase_apply]
  simp only [Pi.zero_apply]
  by_cases hs : s.length = q + 2
  · have h1 : ∀ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • SlantCochainOfChain X eq L c q z (s.eraseIdx j) a =
        ((-1 : ℤ) ^ (q + 1)) • (((-1 : ℤ) ^ j) •
          ∑ c' ∈ z.support, (fun j => z c' (eq.symm j)) ᵥ* ez c (s.eraseIdx j) (lab X L c') a c'.1) := by
      intro j hj
      have := Finset.mem_range.1 hj
      rw [Gz_apply_eq_ite_sum, if_pos (by rw [List.length_eraseIdx_of_lt this]; omega), smul_comm]
    have hc0 := cyc_zero X e Φ k eq hM L hL c hc z hz s a
    rw [Finsupp.sum] at hc0
    rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, swap_sum X eq L c hcob hnil z s a, hc0, smul_zero, smul_zero]
  · refine Finset.sum_eq_zero (fun j hj => ?_)
    have := Finset.mem_range.1 hj
    rw [Gz_apply_eq_ite_sum, if_neg (by rw [List.length_eraseIdx_of_lt this]; omega), smul_zero]

theorem Gz_eq_add_of_split (c θt β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) (T : ℕ)
    (hT : q + m + 1 = T) (hsplit : ∀ t, t.length = T → c t = θt t + cob β t) :
    SlantCochainOfChain X eq L c q z = SlantCochainOfChain X eq L θt q z + SlantCochainOfChain X eq L (cob β) q z := by
  funext s a
  rw [Pi.add_apply, Pi.add_apply, Gz_apply_eq_ite_sum, Gz_apply_eq_ite_sum, Gz_apply_eq_ite_sum]
  split_ifs with hs
  · rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    rw [← Matrix.vecMul_add]
    congr 1
    rw [eilenbergZilber_congr s (lab X L c') c (fun t => θt t + cob β t) (fun l hl => hsplit l (by simp [lab] at hl; omega)),
      eilenbergZilber_add]
    rfl
  · simp

def SlantPrimitiveCochain (β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) : AdelicCochain K N ℂ (E → 𝒱.d) :=
  ∑ c ∈ z.support, ((-1 : ℤ) ^ (q + 1)) • Psi X eq β q (lab X L c) c.1 (z c)

theorem slantPrimitiveCochain_apply (β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : SlantPrimitiveCochain X eq L β q z s a = if s.length = q then ((-1 : ℤ) ^ (q + 1)) •
      ∑ c ∈ z.support, (fun j => z c (eq.symm j)) ᵥ* ez β s (lab X L c) a c.1 else 0 := by
  unfold SlantPrimitiveCochain
  rw [Finset.sum_apply, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_); simp [Psi, h]
  · exact Finset.sum_eq_zero (fun c _ => by simp [Psi, h])

theorem isCx_primitive_of_isAbsoluteCochain {r : ℕ} (e : E ≃ (K →+* ℂ)) (k : E → ℤ) (β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d))
    (hβ : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r β) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) : IsComplexCochain (complexTwistedRep e 𝒱 k) X.U (SlantPrimitiveCochain X eq L β q z) :=
  isCx_finset_sum _ _ _ _ (fun c _ => isCx_zsmul_of_isCx _ _ _ _ (isCx_Psi_of_isAbsoluteCochain X eq _ _ β hβ q _ _ _))

theorem Gz_coboundary_eq_coboundary {r : ℕ} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ) (hM : Match X e Φ 𝒱 k X.U eq) (hL : IsLabelling₂ X L)
    (β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hβ : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r β) (hnil : β [] = 0)
    (q : ℕ) {m : ℕ} (z : X.SimplexChains m) (hz : X.Cycle false z) : SlantCochainOfChain X eq L (cob β) q z = cob (SlantPrimitiveCochain X eq L β q z) := by
  funext s a
  rw [cob_erase_apply, Gz_apply_eq_ite_sum]
  split_ifs with hs
  · have h1 : ∀ c' ∈ z.support, (fun j => z c' (eq.symm j)) ᵥ* ez (cob β) s (lab X L c') a c'.1 =
        ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • ((fun j => z c' (eq.symm j)) ᵥ* ez β (s.eraseIdx j) (lab X L c') a c'.1) +
        ((-1 : ℤ) ^ (s.length + 1)) • ((fun j => z c' (eq.symm j)) ᵥ* cob (fun l => ez β s l a c'.1) (lab X L c')) := by
      intro c' _
      rw [shuffle_coboundary_leibniz β hnil, Matrix.vecMul_add]
      have h2 := map_sum (vecMulAddHomMatrix (fun j => z c' (eq.symm j)))
        (fun j => ((-1 : ℤ) ^ j) • ez β (s.eraseIdx j) (lab X L c') a c'.1) (Finset.range s.length)
      have h3 := map_zsmul (vecMulAddHomMatrix (fun j => z c' (eq.symm j))) ((-1 : ℤ) ^ (s.length + 1))
        (cob (fun l => ez β s l a c'.1) (lab X L c'))
      simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply, map_zsmul] at h2
      simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply] at h3
      rw [h2, h3]
    have hc0 := cyc_zero X e Φ k eq hM L hL β hβ z hz s a
    rw [Finsupp.sum] at hc0
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.smul_sum, hc0, smul_zero, add_zero,
      Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.1 hj
    rw [slantPrimitiveCochain_apply, if_pos (by rw [List.length_eraseIdx_of_lt this]; omega), Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    rw [smul_comm]
  · refine (Finset.sum_eq_zero (fun j hj => ?_)).symm
    have := Finset.mem_range.1 hj
    rw [slantPrimitiveCochain_apply, if_neg (by rw [List.length_eraseIdx_of_lt this]; omega), smul_zero]

end ArtinGaloisProofs.CapCoboundaryValue

import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.LabelPairing
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.PoincareDualCycles ArtinSoluble ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem getD_map' {α β : Type*} (s : List α) (g : α → β) (i : ℕ) (hi : i < s.length) (d : α) (d' : β) :
    (s.map g).getD i d' = g (s.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem getD_eraseIdx' {α : Type*} (s : List α) (n : ℕ) (hs : s.length = n + 1) (i : Fin (n + 1)) (m : Fin n) (d : α) :
    (s.eraseIdx i.val).getD m.val d = s.getD (i.succAbove m).val d := by
  have hl : (s.eraseIdx i.val).length = n := by
    have := i.isLt
    rw [List.length_eraseIdx, if_pos (by omega)]; omega
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem_eraseIdx]
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.mpr (by simpa using h1)) h2
  · exact absurd h2 (fun h => h1 (by simpa [Fin.lt_def] using h))
  · rfl

variable {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ (K →+* ℂ)} {Φ : Finset E} {𝒱 : ArtinSoluble.L.Loc.Weight N} {k : E → ℤ}
  {eq : X.δ ≃ (E → 𝒱.d)}

theorem rho_dual (hM : Match X e Φ 𝒱 k X.U eq) (γ : GL (Fin N) K) (f : X.δ → ℂ) :
    (fun j => (X.ρ false γ *ᵥ f) (eq.symm j)) = (fun j => f (eq.symm j)) ᵥ* ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k γ⁻¹ := by
  funext j
  simp only [mulVec, vecMul, dotProduct, hM.2.2.2.2, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp eq]
  simp [mul_comm]

theorem rho_one (hM : Match X e Φ 𝒱 k X.U eq) : X.ρ false 1 = 1 := by
  ext a b
  rw [hM.2.2.2.2]
  simp [Matrix.one_apply, eq.injective.eq_iff, eq_comm]

def thF (eq : X.δ ≃ (E → 𝒱.d)) (F : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) :=
  fun s a j => if s.length = X.q then F a (fun i => X.act (s.getD i.val 1) (x0 X)) (eq.symm j) else 0

theorem isCx_thF_of_equivariant (hM : Match X e Φ 𝒱 k X.U eq) (F : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ) (hq : 0 < X.q)
    (hF : ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
      F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ F a y) :
    ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U (thF X eq F) where
  nil := by funext a j; simp [thF, hq.ne]
  left := by
    intro γ s a
    by_cases hs : s.length = X.q
    · have hy : ∀ i : Fin X.q, X.act (s.getD i.val 1) (x0 X) ∈ X.cone := fun i => act_cone X _ _ (x0_cone X)
      have e1 : (fun i : Fin X.q => X.act ((s.map (γ * ·)).getD i.val 1) (x0 X)) =
          fun i => X.act γ (X.act (s.getD i.val 1) (x0 X)) := by
        funext i
        rw [getD_map' s (γ * ·) i.val (by omega) 1 1, act_mul]
      have e2 := hF γ a 1 X.U.one_mem _ hy
      rw [mul_one] at e2
      have h3 : thF X eq F (s.map (γ * ·)) (iK K N γ * a) =
          fun j => F (iK K N γ * a) (fun i => X.act γ (X.act (s.getD i.val 1) (x0 X))) (eq.symm j) := by
        funext j
        simp only [thF, List.length_map, hs, if_true]
        rw [e1]
      have h4 : thF X eq F s a = fun j => F a (fun i => X.act (s.getD i.val 1) (x0 X)) (eq.symm j) := by
        funext j
        simp [thF, hs]
      rw [h3, h4, e2, rho_dual X hM, vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, vecMul_one]
    · have h3 : thF X eq F (s.map (γ * ·)) (iK K N γ * a) = 0 := by
        funext j
        simp [thF, hs]
      have h4 : thF X eq F s a = 0 := by
        funext j
        simp [thF, hs]
      rw [h3, h4, zero_vecMul]
  right := by
    intro u hu s a
    funext j
    simp only [thF]
    split_ifs
    · have hy : ∀ i : Fin X.q, X.act (s.getD i.val 1) (x0 X) ∈ X.cone := fun i => act_cone X _ _ (x0_cone X)
      have e2 := hF 1 a u hu _ hy
      simp only [map_one, one_mul, act_one, rho_one X hM, one_mulVec] at e2
      rw [e2]
    · rfl

end ArtinGaloisProofs.ListUniversalCoefficients

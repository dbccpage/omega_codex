import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.VanishingOnBoundaries
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open ArtinGalois.FundamentalChainEigenclass
open Matrix
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N) {E : Type} [Fintype E] [DecidableEq E]

def lab (L : X.Z → GL (Fin N) K) {m : ℕ} (c : FiniteAdelicGeneralLinear₂ K N × (Fin (m + 1) → X.H)) : List (GL (Fin N) K) :=
  List.ofFn fun i => L (c.2 i, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))

theorem rho_true {𝒱 : ArtinSoluble.L.Loc.Weight N} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ)
    (eq : X.δ ≃ (E → 𝒱.d)) (hM : Match X e Φ 𝒱 k X.U eq) (g : GL (Fin N) K) (d d' : X.δ) :
    X.ρ true g d d' = complexTwistedRep e 𝒱 k g (eq d) (eq d') := by
  have h1 := hM.2.2.2.2 g⁻¹ d' d
  simp only [inv_inv] at h1
  rw [← h1]
  simp [ArtinGalois.Z.Setup.ρ]

theorem vecMul_eq_dot {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d)) (v : X.δ → ℂ)
    (M : Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (j' : E → 𝒱.d) :
    ((fun j => v (eq.symm j)) ᵥ* M) j' = (fun d => M (eq d) j') ⬝ᵥ v := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp eq]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp [mul_comm]

theorem cyc_zero {𝒱 : ArtinSoluble.L.Loc.Weight N} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ)
    (eq : X.δ ≃ (E → 𝒱.d)) (hM : Match X e Φ 𝒱 k X.U eq) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) {r : ℕ}
    (κ : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hκ : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r κ) {m : ℕ} (z : X.SimplexChains m)
    (hz : X.Cycle false z) (s : List (GL (Fin N) K)) (b : FiniteAdelicGeneralLinear₂ K N) :
    (z.sum fun c v => (fun j => v (eq.symm j)) ᵥ* cob (fun l => ez κ s l b c.1) (lab X L c)) = 0 := by
  cases m with
  | zero =>
    refine Finset.sum_eq_zero (fun c _ => ?_)
    simp [lab, List.ofFn_succ, ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ArtinGaloisProofs.EilenbergZilberSlant.cob_nil, eilenbergZilber_nil_right_eq_zero]
  | succ m' =>
    funext j'
    let F' : FiniteAdelicGeneralLinear₂ K N → (Fin (m' + 1) → X.H) → X.δ → ℂ := fun a y d =>
      ez κ s (List.ofFn fun i => L (y i, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) b a (eq d) j'
    have hF : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (m' + 1) → X.H, (∀ i, y i ∈ X.cone) →
        F' (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!false) g *ᵥ F' a y := by
      intro g a u hu y hy
      funext d
      have hlab : (List.ofFn fun i => L (X.act g (y i), (QuotientGroup.mk (iK K N g * a * u) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) =
          (List.ofFn fun i => L (y i, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))).map (g * ·) := by
        rw [List.map_ofFn]
        congr 1
        funext i
        have h := hL.1 g (y i, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (hy i)
        simp only [Function.comp_apply]
        rw [← h]
        congr 1
        simp only [ArtinGalois.Z.Setup.vertexAction₂, Prod.mk.injEq, true_and]
        rw [QuotientGroup.mk_mul_of_mem _ hu]
        rfl
      simp only [F']
      rw [hlab, shuffle_value_mul_level_right (complexTwistedRep e 𝒱 k) X.U hκ _ _ _ _ _ hu, eilenbergZilber_equivariant_right (complexTwistedRep e 𝒱 k) X.U hκ]
      simp only [Bool.not_false, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_apply]
      rw [← Equiv.sum_comp eq]
      refine Finset.sum_congr rfl (fun d' _ => ?_)
      rw [rho_true X e Φ k eq hM]
    have hcyc := hz.2 F' (Nat.succ_pos m') hF
    rw [Finsupp.sum] at hcyc ⊢
    rw [Finset.sum_apply, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) hcyc
    rw [lab, ArtinGaloisProofs.EilenbergZilberSlant.cob_ofFn]
    have h3 := map_sum (vecMulAddHomMatrix (fun j => z c (eq.symm j)))
      (fun i : Fin (m' + 1 + 1) => ((-1 : ℤ) ^ i.val) •
        ez κ s (List.ofFn ((fun i => L (c.2 i, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) ∘ i.succAbove)) b c.1)
      Finset.univ
    simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply, map_zsmul] at h3
    rw [h3, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, vecMul_eq_dot, zsmul_eq_mul]
    push_cast
    rfl

end ArtinGaloisProofs.CapCoboundaryValue

import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.ExactInvariance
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
  {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d))

def SlantCochain (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    AdelicCochain K N ℂ (E → 𝒱.d) := fun s a =>
  if s.length = q + 1 then ((-1 : ℤ) ^ (q + 1)) • ((fun j => v (eq.symm j)) ᵥ* ez c s r a a') else 0

theorem Lc_add (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (v w : X.δ → ℂ) :
    SlantCochain X eq c q r a' (v + w) = SlantCochain X eq c q r a' v + SlantCochain X eq c q r a' w := by
  funext s a
  simp only [SlantCochain, Pi.add_apply]
  split_ifs
  · rw [← smul_add, ← Matrix.add_vecMul]; rfl
  · simp

theorem Lc_smul (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (z : ℂ)
    (v : X.δ → ℂ) : SlantCochain X eq c q r a' (z • v) = z • SlantCochain X eq c q r a' v := by
  funext s a
  show SlantCochain X eq c q r a' (z • v) s a = z • SlantCochain X eq c q r a' v s a
  unfold SlantCochain
  split_ifs
  · have : (fun j => (z • v) (eq.symm j)) = z • (fun j => v (eq.symm j)) := rfl
    rw [this, Matrix.smul_vecMul, smul_comm]
  · simp

def CapProductFunctional (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ) (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ) :
    List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ := fun r a' =>
  { toFun := fun v => ξ (SlantCochain X eq c q r a' v)
    map_add' := fun v w => by rw [Lc_add, map_add]
    map_smul' := fun z v => by rw [Lc_smul, map_smul]; rfl }

theorem Fc_apply_eq_Lc (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ) (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (q : ℕ)
    (r : List (GL (Fin N) K)) (a' : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) : CapProductFunctional X eq ξ c q r a' v = ξ (SlantCochain X eq c q r a' v) := rfl

theorem evalVectorChain_sum (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) {ι : Type} (g : ι →₀ ℤ)
    (h : ι → ℤ → VCh X) : evV X F (g.sum h) = g.sum fun i m => evV X F (h i m) := by
  unfold evV
  rw [Finsupp.sum_sum_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]

theorem evalVectorChain_single (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N)
    (v : X.δ → ℂ) : evV X F (Finsupp.single x v) = F x.1 x.2 v := by
  unfold evV
  rw [Finsupp.sum_single_index (by simp)]

theorem evV_labV_eq_sum (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (L : X.Z → GL (Fin N) K) {m : ℕ}
    (z : X.SimplexChains m) : evV X F (chainLabels X L z) =
      z.sum fun c v => F (List.ofFn fun i => L (c.2 i, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) c.1 v := by
  unfold chainLabels evV
  rw [Finsupp.sum_sum_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
  refine Finsupp.sum_congr (fun x _ => ?_)
  rw [Finsupp.sum_single_index (by simp)]

theorem functional_cap_eq_eval_capProductFunctional (f : Chain K N) (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ)
    (ϑ : X.ValuedDifferentialForm X.q) :
    ξ (cap f c (fun s a j => dRγ X ϑ s a (eq.symm j))) = evV X (CapProductFunctional X eq ξ c X.q) (capV X f X.q (dRγ X ϑ)) := by
  have hco : cap f c (fun s a j => dRγ X ϑ s a (eq.symm j)) =
      ∑ x ∈ f.support, f x • SlantCochain X eq c X.q (x.1.drop X.q) x.2 (dRγ X ϑ (x.1.take (X.q + 1)) x.2) := by
    funext s a
    unfold cap integ
    rw [Finsupp.sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Pi.smul_apply]
    rw [smul_comm]
    congr 1
    unfold SlantCochain
    split_ifs with h
    · rw [h, show X.q + 1 - 1 = X.q by omega]
    · by_cases ht : (x.1.take s.length).length = X.q + 1
      · rw [List.length_take] at ht
        rw [List.drop_eq_nil_of_le (by omega), eilenbergZilber_nil_right_eq_zero]; simp
      · have : (fun j => dRγ X ϑ (x.1.take s.length) x.2 (eq.symm j)) = 0 := by
          funext j; unfold dRγ; rw [dif_neg ht]; rfl
        rw [this, Matrix.zero_vecMul, smul_zero]
  rw [hco, map_sum]
  unfold capV
  rw [evalVectorChain_sum, Finsupp.sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [evalVectorChain_single, map_zsmul, map_smul, Fc_apply_eq_Lc, Int.cast_smul_eq_zsmul]

theorem capProductFunctional_invariant {𝒱' : ArtinSoluble.L.Loc.Weight N} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ)
    (eq' : X.δ ≃ (E → 𝒱'.d)) (hM : Match X e Φ 𝒱' k X.U eq')
    (ξ : AdelicCochain K N ℂ (E → 𝒱'.d) →ₗ[ℂ] ℂ) {r : ℕ} (c : Ker K N ℂ (E → 𝒱'.d) (E → 𝒱'.d))
    (hc : IsAbsoluteCochain (complexTwistedRep e 𝒱' k) X.U r c) (q : ℕ) : Inv X (CapProductFunctional X eq' ξ c q) := by
  constructor
  · intro γ l a'
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, Fc_apply_eq_Lc, Fc_apply_eq_Lc]
    congr 1
    funext s a
    unfold SlantCochain
    split_ifs
    · rw [eilenbergZilber_equivariant_right (complexTwistedRep e 𝒱' k) X.U hc, ← Matrix.vecMul_vecMul]
      congr 2
      funext j
      simp only [Matrix.vecMul, dotProduct, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply]
      rw [← Equiv.sum_comp eq'.symm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have h1 := hM.2.2.2.2 γ⁻¹ (eq'.symm j) (eq'.symm d)
      simp only [inv_inv, Equiv.apply_symm_apply] at h1
      have h2 : X.ρ true γ (eq'.symm d) (eq'.symm j) = X.ρ false γ⁻¹ (eq'.symm j) (eq'.symm d) := by
        simp [ArtinGalois.Z.Setup.ρ]
      rw [h2, h1, mul_comm]
    · rfl
  · intro u hu l a'
    apply LinearMap.ext; intro v
    rw [Fc_apply_eq_Lc, Fc_apply_eq_Lc]
    congr 1
    funext s a
    unfold SlantCochain
    split_ifs
    · rw [shuffle_value_mul_level_right (complexTwistedRep e 𝒱' k) X.U hc _ _ _ _ _ hu]
    · rfl

end ArtinGaloisProofs.CapCoboundaryValue

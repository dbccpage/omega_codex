import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.CochainOfChain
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
  {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d)) (L : X.Z → GL (Fin N) K)

theorem labelledChain_sum {m : ℕ} (z : X.SimplexChains m) (h : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → ℂ) (h0 : ∀ x, h x 0 = 0)
    (hadd : ∀ x v w, h x (v + w) = h x v + h x w) :
    (chainLabels X L z).sum h = z.sum fun c v => h (lab X L c, c.1) v := by
  unfold chainLabels
  rw [Finsupp.sum_sum_index h0 hadd]
  refine Finsupp.sum_congr (fun c _ => ?_)
  rw [Finsupp.sum_single_index (h0 _)]
  rfl

theorem pair_calc {ι : Type} (n : ℤ) (S : Finset ι) (w : ι → (E → 𝒱.d) → ℂ) (M : ι → Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ)
    (v' : X.δ → ℂ) :
    ∑ j, (n • ∑ c ∈ S, w c ᵥ* M c) (eq j) * v' j =
      (n : ℂ) * ∑ c ∈ S, ∑ i, ∑ j', w c i * M c i j' * v' (eq.symm j') := by
  have hre : ∀ c i, ∑ j', w c i * M c i j' * v' (eq.symm j') = ∑ j, w c i * M c i (eq j) * v' j := by
    intro c i; rw [← Equiv.sum_comp eq]; simp
  simp only [hre, Pi.smul_apply, Finset.sum_apply, Matrix.vecMul, dotProduct, zsmul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem isCx_Gz_of_isAbsoluteCochain {r : ℕ} (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))
    (c : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain V U r c) (q : ℕ) {m : ℕ} (z : X.SimplexChains m) :
    IsComplexCochain V U (SlantCochainOfChain X eq L c q z) :=
  isCx_finset_sum _ _ _ _ (fun c' _ => isCx_Lc_of_isAbsoluteCochain X eq V U c hc q _ _ _)

set_option maxHeartbeats 800000 in
theorem functional_slantCochainOfChain {r₁ r₂ : ℕ} (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (k : E → ℤ) (hM : Match X e Φ 𝒱 k X.U eq)
    (hL : IsLabelling₂ X L) (c θt β : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (hc : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r₁ c)
    (hβ : IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U r₂ β) (hcob : cob c = 0) (hnil : c [] = 0) (hβnil : β [] = 0)
    (q m T : ℕ) (hT : q + m + 1 = T) (hsplit : ∀ t, t.length = T → c t = θt t + cob β t)
    (z : X.SimplexChains m) (hz : X.Cycle false z) (ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ)
    (hξ : ∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → ξ (cob θ) = 0) (z' : X.SimplexChains q)
    (hξz : ∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → cob θ = 0 → (∀ s, s.length ≠ q + 1 → θ s = 0) →
      ξ θ = (chainLabels X L z').sum fun x v => ∑ j, θ x.1 x.2 (eq j) * v j) :
    ξ (SlantCochainOfChain X eq L c q z) = (((-1 : ℤ) ^ (q + 1) : ℤ) : ℂ) * kernelShuffleProductValue X eq θt (chainLabels X L z') (chainLabels X L z) := by
  have hG : SlantCochainOfChain X eq L c q z = SlantCochainOfChain X eq L θt q z + cob (SlantPrimitiveCochain X eq L β q z) := by
    rw [Gz_eq_add_of_split X eq L c θt β q z T hT hsplit, Gz_coboundary_eq_coboundary X eq L e Φ k hM hL β hβ hβnil q z hz]
  have hΘ : SlantCochainOfChain X eq L θt q z = SlantCochainOfChain X eq L c q z - cob (SlantPrimitiveCochain X eq L β q z) := by rw [hG, add_sub_cancel_right]
  have hIs : IsComplexCochain (complexTwistedRep e 𝒱 k) X.U (SlantCochainOfChain X eq L θt q z) := by
    rw [hΘ]
    exact isCx_sub_of_isCx _ _ _ _ (isCx_Gz_of_isAbsoluteCochain X eq L _ _ c hc q z) (isCx_coboundary _ _ _ (isCx_primitive_of_isAbsoluteCochain X eq L e k β hβ q z))
  have hcobΘ : cob (SlantCochainOfChain X eq L θt q z) = 0 := by
    rw [hΘ]
    funext s
    have h2 := coboundary_slantCochainOfChain X eq L e Φ k hM hL c hc hcob hnil q z hz
    rw [show SlantCochainOfChain X eq L c q z - cob (SlantPrimitiveCochain X eq L β q z) = fun t => SlantCochainOfChain X eq L c q z t - cob (SlantPrimitiveCochain X eq L β q z) t from rfl,
      cob_sub', h2, cob_cob, sub_zero]
  have hdeg : ∀ s, s.length ≠ q + 1 → SlantCochainOfChain X eq L θt q z s = 0 := by
    intro s hs; funext a; rw [Gz_apply_eq_ite_sum, if_neg hs]; rfl
  rw [hG, map_add, hξ _ (isCx_primitive_of_isAbsoluteCochain X eq L e k β hβ q z), add_zero, hξz _ hIs hcobΘ hdeg]
  unfold kernelShuffleProductValue
  rw [labelledChain_sum X L z' _ (by intro x; simp) (by intro x v w; simp [mul_add, Finset.sum_add_distrib]),
    labelledChain_sum X L z' _ (by intro x; simp) (by intro x v w; simp [mul_add, Finset.sum_add_distrib, Finsupp.sum_add]),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun c' _ => ?_)
  rw [labelledChain_sum X L z _ (by intro x; simp) (by intro x v w; simp [mul_add, add_mul, Finset.sum_add_distrib])]
  have hl : (lab X L c').length = q + 1 := by simp [lab]
  simp only [Gz_apply_eq_ite_sum, hl, if_true]
  rw [pair_calc X eq, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _)
    (fun _ _ => Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl))

end ArtinGaloisProofs.CapCoboundaryValue

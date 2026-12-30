import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.LevelSubgroup

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenDataFromTilt.Claim
  AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def frameCombination {J I : Type} [Fintype J] (g : J → I → ℂ_[p]) :
    (J → ℂ_[p]) →ₗ[ℂ_[p]] (I → ℂ_[p]) where
  toFun c := fun i => ∑ j, c j * g j i
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem frameCombination_apply {J I : Type} [Fintype J] (g : J → I → ℂ_[p]) (c : J → ℂ_[p]) (i : I) :
    frameCombination p g c i = ∑ j, c j * g j i := rfl

def matrixFunLinearMap {J : Type} [Fintype J] (A : J → J → ℂ_[p]) : (J → ℂ_[p]) →ₗ[ℂ_[p]] (J → ℂ_[p]) :=
  Matrix.mulVecLin (Matrix.of A)

theorem infiniteMatrixMulVec_eq_matrixFunLinearMap {J : Type} [Fintype J] (A : J → J → ℂ_[p]) (v : J → ℂ_[p]) :
    infiniteMatrixMulVec p A v = matrixFunLinearMap p A v := by
  funext i
  simp [infiniteMatrixMulVec, matrixFunLinearMap, Matrix.mulVec, dotProduct, tsum_fintype]

theorem infiniteMatrixMulVec_nullColMatrix_mul {J : Type} [Fintype J] [Nonempty J] (A B : nullColMatrix ℂ_[p] J)
    (c : J → ℂ_[p]) : infiniteMatrixMulVec p (A * B).1 c = infiniteMatrixMulVec p A.1 (infiniteMatrixMulVec p B.1 c) := by
  rw [nullColMatrix_val_mul]
  funext i
  simp only [infiniteMatrixMulVec, tsumMatrixMul, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem infiniteMatrixMulVec_nullColMatrix_one {J : Type} [Fintype J] [Nonempty J] (c : J → ℂ_[p]) :
    infiniteMatrixMulVec p (1 : nullColMatrix ℂ_[p] J).1 c = c := by
  funext i
  simp only [infiniteMatrixMulVec, nullColMatrix_val_one, tsum_fintype]
  rw [Finset.sum_eq_single i]
  · simp [infiniteIdentityMatrix]
  · intro b _ hb
    simp [infiniteIdentityMatrix, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem vanishes_at_infinity_of_finite {I : Type} [Finite I] (v : I → ℂ_[p]) : tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem baseGaloisGroup_smul_sum₃ {J : Type} (σ : baseGaloisGroup p) (s : Finset J) (f : J → ℂ_[p]) :
    σ • ∑ j ∈ s, f j = ∑ j ∈ s, σ • f j :=
  Finset.smul_sum

theorem baseGaloisGroup_smul_zero₂ (σ : baseGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 :=
  smul_zero σ

theorem baseGaloisGroup_smul_mul₂ (σ : baseGaloisGroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  smul_mul' σ x y

theorem rho_pi {J I : Type} [Fintype J] [Fintype I] (V : baseGaloisGroup p → I → I → ℂ_[p])
    (σ : baseGaloisGroup p) (g : J → I → ℂ_[p]) (c : J → ℂ_[p]) :
    semilinearMatrixAction p V σ (frameCombination p g c) = fun i => ∑ j, σ • c j * semilinearMatrixAction p V σ (g j) i := by
  funext i
  simp only [semilinearMatrixAction, tsum_fintype, frameCombination_apply, baseGaloisGroup_smul_sum₃ p, baseGaloisGroup_smul_mul₂ p,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem senKernelLemmaOfFrame_holds : senKernelLemmaOfFrame p := by
  intro hb hc2 hd I _ _ _ Hr H1 H' U Θ L hp hH1o hle hU hΘ hH'o hH'1 hF
  obtain ⟨d, g, Y1, Λ, lam, lg, i0, F', -, -, hlam, hY1, hlg, hFr, hΛ, hD, -, -, hMF, -, -⟩ := hF
  set G := levelSubgroupOf H' L with hGdef
  have hGo : IsOpen (G : Set (padicInertiaSubgroup p)) := levelSubgroupOf_open hH'o L
  have hG1 : G ≤ H1 := fun σ hσ => hH'1 hσ.1
  obtain ⟨hnat, hadd, -, -, -⟩ := matrixPadicPowProps_holds (p := p) (Fin (d + 1) × I) Y1 hY1
  have hmp0 : matrixPadicPow p Y1 0 = 1 := by simpa using hnat 0
  have hΘg : ∀ j, infiniteMatrixMulVec p Θ (g j) =
      fun i => ∑' j', (nullColScalarMatrix lam⁻¹ * Λ).1 j' j * g j' i := by
    intro j
    refine (hΘ.1 (g j) _ (vanishes_at_infinity_of_finite p _) ⟨vanishes_at_infinity_of_finite p _, G, hGo, hG1, ?_, ?_⟩).symm
    · intro σ hσ hχ
      funext i
      rw [hFr σ hσ j i, hlg σ hχ, hmp0, tsum_fintype, Finset.sum_eq_single j]
      · simp [infiniteIdentityMatrix]
      · intro b _ hb
        simp [infiniteIdentityMatrix, hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hD (ε / 2) (half_pos hε)] with σ hσ
      rw [Real.dist_eq, sub_zero]
      unfold vectorSupNorm
      rw [abs_of_nonneg (Real.iSup_nonneg fun i => norm_nonneg _)]
      exact lt_of_le_of_lt (ciSup_le fun i => hσ j i) (half_lt_self hε)
  have hscal : ∀ j' j, (nullColScalarMatrix lam⁻¹ * Λ).1 j' j = lam⁻¹ * Λ.1 j' j := by
    intro j' j
    rw [nullColMatrix_val_mul]
    unfold tsumMatrixMul
    rw [tsum_fintype, Finset.sum_eq_single j']
    · simp [nullColScalarMatrix, infiniteIdentityMatrix]
    · intro b _ hb
      simp [nullColScalarMatrix, infiniteIdentityMatrix, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hΘpi : ∀ c, infiniteMatrixMulVec p Θ (frameCombination p g c) =
      lam⁻¹ • frameCombination p g (infiniteMatrixMulVec p Λ.1 c) := by
    intro c
    funext i
    have e : infiniteMatrixMulVec p Θ (frameCombination p g c) i = ∑ j, c j * infiniteMatrixMulVec p Θ (g j) i := by
      simp only [infiniteMatrixMulVec, tsum_fintype, frameCombination_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [hΘg, hscal]
    simp only [tsum_fintype, Pi.smul_apply, smul_eq_mul, frameCombination_apply, infiniteMatrixMulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrho0 : ∀ σ, semilinearMatrixAction p (repMatrixComplexPadic p U) σ 0 = 0 := by
    intro σ
    funext i
    simp [semilinearMatrixAction, baseGaloisGroup_smul_zero₂ p]
  have hrhopi : ∀ σ ∈ G, ∀ c, semilinearMatrixAction p (repMatrixComplexPadic p U) σ (frameCombination p g c) =
      frameCombination p g (infiniteMatrixMulVec p (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1
        (fun j => σ • c j)) := by
    intro σ hσ c
    funext i
    rw [rho_pi]
    simp only [hFr σ hσ]
    simp only [tsum_fintype, frameCombination_apply, infiniteMatrixMulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hker : ∀ c, infiniteMatrixMulVec p Θ (frameCombination p g c) = 0 ↔
      frameCombination p g (infiniteMatrixMulVec p Λ.1 c) = 0 := by
    intro c
    rw [hΘpi, smul_eq_zero, or_iff_right (inv_ne_zero hlam)]
  have happ0 : infiniteMatrixMulVec p Θ 0 = 0 := by
    funext i
    simp [infiniteMatrixMulVec]
  let K : Submodule ℂ_[p] (Fin (d + 1) × I → ℂ_[p]) := LinearMap.ker (frameCombination p g)
  let W0 : Submodule ℂ_[p] (Fin (d + 1) × I → ℂ_[p]) := K.comap (matrixFunLinearMap p Λ.1)
  have hmemK : ∀ c, c ∈ K ↔ frameCombination p g c = 0 := fun c => LinearMap.mem_ker
  have hmemW : ∀ c, c ∈ W0 ↔ frameCombination p g (infiniteMatrixMulVec p Λ.1 c) = 0 := by
    intro c
    rw [infiniteMatrixMulVec_eq_matrixFunLinearMap, Submodule.mem_comap, LinearMap.mem_ker]
  have hKst : ∀ c ∈ K, infiniteMatrixMulVec p Λ.1 c ∈ K := by
    intro c hc
    rw [hmemK] at hc ⊢
    rw [← hker c, hc, happ0]
  have hWst : ∀ c ∈ W0, infiniteMatrixMulVec p Λ.1 c ∈ W0 := by
    intro c hc
    exact (hmemW _).2 ((hmemK _).1 (hKst _ ((hmemK _).2 ((hmemW c).1 hc))))
  have hGst : ∀ σ ∈ G, ∀ c ∈ W0, (fun j => σ • c j) ∈ W0 := by
    intro σ hσ c hc
    have hc' : infiniteMatrixMulVec p (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1 (fun j => σ • c j) ∈ W0 := by
      rw [hmemW, ← hker, ← hrhopi σ hσ, ← hb I Hr H1 U Θ hH1o hle hU hΘ σ (hG1 hσ),
        (hker c).2 ((hmemW c).1 hc), hrho0]
    have h2 := hc2 (Fin (d + 1) × I) Y1 Λ hp hY1 hΛ W0 hWst _ (hWst _ hc')
      (-lg (cyclotomicCharValue p σ))
    have h3 : infiniteMatrixMulVec p (matrixPadicPow p Y1 (-lg (cyclotomicCharValue p σ))).1
        (infiniteMatrixMulVec p (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1 (fun j => σ • c j)) =
        fun j => σ • c j := by
      rw [← infiniteMatrixMulVec_nullColMatrix_mul, ← hadd, neg_add_cancel, hmp0, infiniteMatrixMulVec_nullColMatrix_one]
    have h4 := W0.add_mem h2 hc'
    rwa [sub_add_cancel, h3] at h4
  have hfixim : ∀ y ∈ W0, (∀ σ ∈ G, ∀ j, σ • y j = y j) → ∀ σ ∈ G,
      semilinearMatrixAction p (repMatrixComplexPadic p U) σ (frameCombination p g y) = frameCombination p g y := by
    intro y hy hfy σ hσ
    have hsy : (fun j => σ • y j) = y := funext (hfy σ hσ)
    have h2 := hc2 _ Y1 Λ hp hY1 hΛ K hKst y ((hmemK _).2 ((hmemW y).1 hy))
      (lg (cyclotomicCharValue p σ))
    rw [hmemK, map_sub, sub_eq_zero] at h2
    rw [hrhopi σ hσ, hsy, h2]
  have hMF' : ∀ i i', ∑ k, g (i0, k) i * F' k i' = infiniteIdentityMatrix i i' := by
    intro i i'
    have := congrFun (congrFun hMF i) i'
    simpa [tsumMatrixMul, tsum_fintype] using this
  have hsurj : ∀ v : I → ℂ_[p], ∃ c, frameCombination p g c = v := by
    intro v
    refine ⟨fun q => if q.1 = i0 then ∑ i', F' q.2 i' * v i' else 0, ?_⟩
    funext i
    rw [frameCombination_apply, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single i0 (fun x _ hx => by simp [hx])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_pos rfl]
    calc ∑ k, (∑ i', F' k i' * v i') * g (i0, k) i
        = ∑ i', (∑ k, g (i0, k) i * F' k i') * v i' := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i', infiniteIdentityMatrix i i' * v i' := by simp only [hMF']
      _ = v i := by
          rw [Finset.sum_eq_single i]
          · simp [infiniteIdentityMatrix]
          · intro b _ hb
            simp [infiniteIdentityMatrix, Ne.symm hb]
          · intro h
            exact absurd (Finset.mem_univ _) h
  refine ⟨G, hGo, hG1, fun v hv => ?_⟩
  obtain ⟨c, rfl⟩ := hsurj v
  have hcW : c ∈ W0 := (hmemW c).2 ((hker c).1 hv)
  obtain ⟨m, y, t, hy, hcy⟩ := hd _ G W0 hGst c hcW
  refine ⟨m, fun l => frameCombination p g (y l), t,
    fun l σ hσ => hfixim (y l) (hy l).1 (hy l).2 σ hσ, ?_⟩
  rw [hcy, map_sum]
  simp only [map_smul]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

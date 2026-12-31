import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.Projectors

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem idempotent_matrices_commute_modelRingConnection (hDec : WeightZeroOneDecomposition CC μ0 r) (y : Point CC μ0 r) (E : Edge y)
    (B : Matrix (Fin r) (Fin r) y.Ψ) (hB : y.Gauge B (E.A.map E.ι)) (Γ : Finset CC) (lam : ℝ)
    (hlam : 0 < lam) (hμ : μ0 ≤ lam) (hsep : IsSeparatedPointSet Γ lam) (hact : y.Acts Γ lam) :
    ∃ M : CC → Matrix (Fin r) (Fin r) (T1 E.K),
      (∀ w, ∑ x' ∈ Γ, M x' *ᵥ w = w) ∧
      (∀ x' ∈ Γ, ∀ w, B *ᵥ vectorMapRingHom E.ι (M x' *ᵥ w) ∈ y.GrowthSpace₂ x' lam) ∧
      (∀ x' ∈ Γ, ∀ w, M x' *ᵥ (M x' *ᵥ w) = M x' *ᵥ w) ∧
      (∀ x' ∈ Γ, ∀ w, modelRingConnection E.D E.A (M x' *ᵥ w) = M x' *ᵥ modelRingConnection E.D E.A w) := by
  obtain ⟨e, he1, he⟩ := hDec y Γ lam hlam hμ hsep hact
  have hstab : ∀ v ∈ tateGaugeSubmodule y E B, y.na v ∈ tateGaugeSubmodule y E B := by
    intro v hv
    obtain ⟨w, rfl⟩ := (mem_edge_Y_iff y E B hB.1 _).1 hv
    rw [na_mulVec_vm_of_gauge y E.ι E.D E.A B E.ι_D hB]
    exact (mem_edge_Y_iff y E B hB.1 _).2 ⟨_, rfl⟩
  have hc : ∀ (x' : CC) (i : Fin r), ∃ c : Fin r → T1 E.K,
      x' ∈ Γ → e x' (B *ᵥ vectorMapRingHom E.ι (Pi.single i 1)) = B *ᵥ vectorMapRingHom E.ι c := by
    intro x' i
    by_cases hx' : x' ∈ Γ
    · have hm : B *ᵥ vectorMapRingHom E.ι (Pi.single i 1) ∈ tateGaugeSubmodule y E B := (mem_edge_Y_iff y E B hB.1 _).2 ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := (mem_edge_Y_iff y E B hB.1 _).1
        ((he x' hx').2.2.2.2 (tateGaugeSubmodule y E B) (isClosed_edge_Y y E B) hstab _ hm)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hx'⟩
  choose c hc using hc
  let M : CC → Matrix (Fin r) (Fin r) (T1 E.K) := fun x' => Matrix.of fun a i => c x' i a
  have hMw : ∀ x' w, M x' *ᵥ w = ∑ i, w i • c x' i := by
    intro x' w; funext a
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have key : ∀ x' ∈ Γ, ∀ w, e x' (B *ᵥ vectorMapRingHom E.ι w) = B *ᵥ vectorMapRingHom E.ι (M x' *ᵥ w) := by
    intro x' hx' w
    conv_lhs => rw [eq_sum_smul_single_one w, mulVec_vm_sum_smul, map_sum]
    rw [hMw, mulVec_vm_sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hc x' i hx']
  have hinj := fun {w w' : Fin r → T1 E.K} (h : B *ᵥ vectorMapRingHom E.ι w = B *ᵥ vectorMapRingHom E.ι w') =>
    eq_of_mulVec_vm_eq E.ι (edge_iota_injective y E) B hB.1 h
  refine ⟨M, fun w => hinj ?_, fun x' hx' w => ?_, fun x' hx' w => hinj ?_, fun x' hx' w => hinj ?_⟩
  · rw [vm_sum, Matrix.mulVec_sum]
    rw [← Finset.sum_congr rfl fun x' hx' => key x' hx' w]
    exact he1 _
  · rw [← key x' hx']; exact (he x' hx').1 _
  · rw [← key x' hx', ← key x' hx', (he x' hx').2.1 _ ((he x' hx').1 _)]
  · rw [← na_mulVec_vm_of_gauge y E.ι E.D E.A B E.ι_D hB, ← key x' hx', ← (he x' hx').2.2.1,
      na_mulVec_vm_of_gauge y E.ι E.D E.A B E.ι_D hB, key x' hx']

end
end AbsoluteGrothendieck.DifferentialModuleFamily

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.BoundedGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.DimensionComparison

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h h' R R' f f' : ℕ}

def leafConjugationMatrix (L' : LeafModule₂ p CC 0 h' R' f') (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ)
    (A : Matrix (Fin R') (Fin R) (LeafSeriesFractionField 0 CC)) (z : Fin h → ℤ_[p]) (e : Fin R → LeafSeriesFractionField 0 CC) : Prop :=
  ∃ C : Matrix (Fin R') (Fin R') (LeafSeriesFractionField 0 CC), (∀ i j, NLe L'.β r (C i j) 1) ∧ C *ᵥ L'.dK = L'.dK ∧
    ∀ ψ, C *ᵥ (A *ᵥ ψ) = sh_e β z • A *ᵥ ψ - (ψ ⬝ᵥ e) • L'.dK

theorem sh_conj (L' : LeafModule₂ p CC 0 h' R' f') (hL : leafCompatibility L') {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ}
    {Q : Finset (Fin h → ℤ_[p])} (hC : localisationDirectSumComponents β L'.β r Q) (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, L'.β i (a + b) = L'.β i a + L'.β i b) {C : Matrix (Fin R') (Fin R') (LeafSeriesFractionField 0 CC)}
    (h1 : ∀ i j, NLe L'.β r (C i j) 1) (h2 : C *ᵥ L'.dK = L'.dK) {z : Fin h → ℤ_[p]} {φ : Fin R' → LeafSeriesFractionField 0 CC}
    {c : LeafSeriesFractionField 0 CC} (h3 : C *ᵥ φ = sh_e β z • φ - c • L'.dK) {u : (Fin h → ℤ_[p]) → Fin R' → LeafSeriesFractionField 0 CC}
    (hu : ∀ q ∈ Q, ∀ i j, ∃ K, NLe L'.β r (sh_w L'.dK i j (u q)) K)
    (hφ : φ - ∑ q ∈ Q, sh_e β q • u q ∈ L'.W0) {q0 q : Fin h → ℤ_[p]} (hq0 : q0 ∈ Q) (hq : q ∈ Q)
    (hz : β 0 q + β 0 z = β 0 q0) : C *ᵥ u q0 - u q ∈ L'.W0 := by
  refine mem_W0_of_cross L' (dK_ne_zero hL) fun i j => ?_
  rw [← sh_w_apply, map_sub, sub_eq_zero]
  refine hC.auxiliaryTransform (fun q => sh_w L'.dK i j (C *ᵥ u q)) (fun q => sh_w L'.dK i j (u q)) z (fun q hq => ?_)
    (fun q hq => hu q hq i j) ?_ q0 hq0 q hq hz
  · obtain ⟨K, hK⟩ := sh_Bd_ex L' (hr 0) (hu q hq)
    have := sh_w_le hr hβ C h1 hK i j
    rw [h2] at this
    exact ⟨K, this⟩
  · obtain ⟨a, ha⟩ := (mem_leafCoboundaries_iff L' _).1 hφ
    have e : C *ᵥ φ - ∑ q ∈ Q, sh_e β q • C *ᵥ u q ∈ L'.W0 := by
      refine (mem_leafCoboundaries_iff L' _).2 ⟨a, ?_⟩
      have := congrArg C.mulVecLin ha
      simpa only [map_smul, map_sub, map_sum, mulVecLin_apply, h2] using this
    rw [← sh_w_sum L' Q _ _ e, ← sh_w_sum L' Q _ _ hφ, h3, map_sub, map_smul, map_smul,
      wedge_differential_eq_zero_of_mem L' (dK_mem_W0 L'), smul_zero, sub_zero, smul_eq_mul]

theorem sh_leaf (L : LeafModule₂ p CC 0 h R f) (L' : LeafModule₂ p CC 0 h' R' f') (hL : leafCompatibility L') {r : Fin 1 → ℝ}
    {Q : Finset (Fin h → ℤ_[p])} (hC : localisationDirectSumComponents L.β L'.β r Q) (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hβ' : ∀ i a b, L'.β i (a + b) = L'.β i a + L'.β i b)
    (hd : ∀ i, L'.dK i ∈ sh_O L'.β r hr hβ') (hρ : ∀ k i, (ik (L'.ρ k i) : LeafSeriesFractionField 0 CC) ∈ sh_O L'.β r hr hβ')
    {μ : ℝ} (hμ : 0 ≤ μ) {Γ : Finset CC} (hA : L'.Acts r Γ μ) (A : Matrix (Fin R') (Fin R) (LeafSeriesFractionField 0 CC))
    (a1 : ∀ i j, NLe L.β r (A i j) 1) (a2 : A *ᵥ L.dK = L'.dK) (a3 : ∀ ψ ∈ L.W1, A *ᵥ ψ ∈ L'.W1)
    (a4 : ∀ ψ, L'.LeafThetaConnection (A *ᵥ ψ) = A *ᵥ L.LeafThetaConnection ψ) (a5 : ∀ z, ∃ e, leafConjugationMatrix L' L.β r A z e)
    (a6 : ∀ i, ∃ z, leafConjugationMatrix L' L.β r A z (Pi.single i 1)) {q0 : Fin h → ℤ_[p]} (hq0 : q0 ∈ Q) (x : CC) :
    Module.finrank (LeafSeriesFractionField 0 CC) (L.GrowthClassSpan r μ x) - 1 ≤ Module.finrank (LeafSeriesFractionField 0 CC) (L'.GrowthClassSpan r μ (x - L.β 0 q0)) - 1 := by
  have hb : ∀ s : L.GrowthSpace r μ x, ∃ K : ℝ, ∀ (k : ℕ) i j, NLe L.β r
      (sh_w L'.dK i j (L'.pol ((Polynomial.X - Polynomial.C x) ^ k) (A *ᵥ s))) (K * μ ^ k) := fun s => by
    obtain ⟨K, hK⟩ := s.2.2
    refine ⟨K, fun k i j => ?_⟩
    rw [sh_res_pol L L' A a4, ← a2]
    exact sh_w_le hr hβ A a1 (hK k) i j
  choose K hK using hb
  choose u hu hφ using fun s : L.GrowthSpace r μ x => sh_dec L' hL hC hr hβ' hd hρ (a3 _ s.2.1) fun i j =>
    ⟨_, by simpa only [pow_zero, connectionPolynomial_one] using hK s 0 i j⟩
  have hdG : L'.dK ∈ L'.GrowthSpace r μ (x - L.β 0 q0) := ⟨dK_mem_W1 hL, 0, fun k =>
    Bd_of_mem_W0 L' (pol_W0 hL _ _ (dK_mem_W0 L')) _⟩
  refine sh_rank (L.GrowthSpace r μ x) L.dK L'.dK (dK_ne_zero hL) _ (Submodule.subset_span hdG) (fun s => u s q0)
    (fun s => Submodule.subset_span (sh_gr L' hL hC (hr 0) hμ hA (hu s) (hφ s) (hK s) q0 hq0)) ?_
  intro ι T s c h0
  have h1 : ∀ q ∈ Q, ∑ i ∈ T, c i • u (s i) q ∈ L'.W0 := fun q hq => by
    obtain ⟨e, C, c1, c2, c3⟩ := a5 (q0 - q)
    have hz : L.β 0 q + L.β 0 (q0 - q) = L.β 0 q0 := by rw [← hβ, add_sub_cancel]
    have k1 : ∑ i ∈ T, c i • (C *ᵥ u (s i) q0 - u (s i) q) ∈ L'.W0 := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (sh_conj L' hL hC hr hβ' c1 c2 (c3 _) (fun q hq => (hu _ q hq).2) (hφ _) hq0 hq hz)
    obtain ⟨a, ha⟩ := (mem_leafCoboundaries_iff L' _).1 h0
    have k2 : ∑ i ∈ T, c i • C *ᵥ u (s i) q0 ∈ L'.W0 := by
      refine (mem_leafCoboundaries_iff L' _).2 ⟨a, ?_⟩
      have := congrArg C.mulVecLin ha
      simpa only [map_smul, map_sum, mulVecLin_apply, c2] using this
    have := L'.W0.sub_mem k2 k1
    simpa only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel] using this
  have h2 : A *ᵥ (∑ i ∈ T, c i • (s i : Fin R → LeafSeriesFractionField 0 CC)) ∈ L'.W0 := by
    have k1 : ∑ i ∈ T, c i • (A *ᵥ s i - ∑ q ∈ Q, sh_e L.β q • u (s i) q) ∈ L'.W0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ _)
    have k2 : ∑ q ∈ Q, sh_e L.β q • ∑ i ∈ T, c i • u (s i) q ∈ L'.W0 :=
      Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (h1 q hq)
    have k3 := L'.W0.add_mem k1 k2
    have e : ∑ q ∈ Q, sh_e L.β q • ∑ i ∈ T, c i • u (s i) q = ∑ i ∈ T, c i • ∑ q ∈ Q, sh_e L.β q • u (s i) q := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [e] at k3
    simp only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel] at k3
    rw [← mulVecLin_apply, map_sum]
    simpa only [map_smul, mulVecLin_apply] using k3
  obtain ⟨a, ha⟩ := (mem_leafCoboundaries_iff L' _).1 h2
  refine Submodule.mem_span_singleton.2 ⟨a, (sub_eq_zero.1 (funext fun i => ?_)).symm⟩
  obtain ⟨z, C, -, -, c3⟩ := a6 i
  have e := c3 (∑ i ∈ T, c i • (s i : Fin R → LeafSeriesFractionField 0 CC) - a • L.dK)
  rw [mulVec_sub, mulVec_smul, a2, ha, sub_self, mulVec_zero, smul_zero, zero_sub, dotProduct_single, mul_one,
    eq_comm, neg_eq_zero] at e
  exact (smul_eq_zero.1 e).resolve_right (dK_ne_zero hL)

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.Weight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.WeightAtPoint


namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem genusBound_weight_holds_atEveryPrime (h : InAtEveryPrime p) : Wt_Cut_atEveryPrime p := by
  intro X M z hM hL
  obtain ⟨k0, hk0⟩ := h.vis X M z hM hL
  refine ⟨k0, fun M' z' s hM' hk hSt => ?_⟩
  obtain ⟨⟨μ0, hμ0, hS0⟩, ⟨C, hC⟩, -⟩ := h.w.step X M M' z z' s
  obtain ⟨XX0, hXX0⟩ := (h.w.cl X M z).2.2.2.1
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le_of_pos_on_finset (XX0 ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun t : z.G.CC × Fin M.h × Fin (M.d + 1) => ‖z.eta t.1 t.2.1 t.2.2‖)
  have hδκ : ∀ κ, z.Cl κ → ∀ i j, z.eta κ i j ≠ 0 → δ ≤ ‖z.eta κ i j‖ := by
    intro κ hκ i j hij
    obtain ⟨x0, hx0, hE⟩ := hXX0.2.2 κ hκ
    have hη : z.eta κ = z.eta x0 := (((h.w.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 κ hE).2
    rw [hη] at hij ⊢
    exact hδ' (x0, i, j) (by simp [hx0]) (norm_pos_iff.mpr hij)
  have hR : (0 : ℝ) < M'.R := by
    obtain ⟨XX1, hXX1⟩ := (h.w.cl X M' z').2.2.2.1
    have := (h.w.cl X M' z').2.2.2.2.1 XX1 hXX1
    exact_mod_cast (by omega : 0 < M'.R)
  set μ := min μ0 (δ / (2 * M'.R)) with hμdef
  have hμ : 0 < μ := lt_min hμ0 (div_pos hδ (by positivity))
  have hμR : μ * M'.R < δ := by
    have h1 : μ * M'.R ≤ δ / (2 * M'.R) * M'.R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
    have h2 : δ / (2 * M'.R) * M'.R = δ / 2 := by field_simp
    linarith
  have hS : z.Sep s.k μ := fun κ κ' h1 h2 hn => hS0 κ κ' h1 h2 (hn.trans (min_le_left _ _))
  filter_upwards [hC μ hμ hS, hk0 M' z' s hM' hk hSt] with N hFN hVN
  intro XX y x' w hXX hx' hA hw he
  exact weightAt_eq_of_eta_eq_mul_atEveryPrime (s.scale N) hFN hμR hδκ hL hVN.1
    (fun XX hXX => (h.w.cl X M' (s.pt N)).2.2.2.2.1 XX hXX) XX y x' w hXX hx' hA hw he

end

end AbsoluteGrothendieck.W83.TransferAndWeights

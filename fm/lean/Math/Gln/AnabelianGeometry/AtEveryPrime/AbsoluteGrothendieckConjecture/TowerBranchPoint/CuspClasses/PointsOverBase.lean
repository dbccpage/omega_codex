import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.PointsOverBase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.MarkedSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem not_multiplicity_one_of_eta_eq_zero₂_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hP : M.Perfect) (x : z.G.CC)
    (hx : z.m x = 1) (h0 : z.eta x = 0) : False := by
  obtain ⟨d⟩ := ConstantClassPlane.Dual.nonempty_markedGeneratorSystem_atEveryPrime M hP
  obtain ⟨-, -, -, pr, -, hpr⟩ := h.dual X M z d.g d.n d.α d.β d.y d.s _ d.mark d.cusp hP d.hs fun _ => rfl
  obtain ⟨h1, -, h2⟩ := hpr x
  have h3 := (h.ce X M z x hf hP (hx ▸ one_pos : 0 < z.m x) h0).1
  have := ((h.h.cl X M z).2.2.2.2.2.2.1 x).1
  have hle : z.KY x ≤ z.K x := Submodule.span_le.mpr fun w hw => hw.1
  have heq : z.KY x = z.K x := Submodule.eq_of_le_of_finrank_le hle (by
    change z.m x ≤ _
    omega)
  have hb : z.K x = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw =>
    h1 w hw fun w' hw' => h2 w (heq ▸ hw) w' (heq ▸ hw')
  rw [PtAtEveryPrime.m, hb, finrank_bot] at hx
  exact zero_ne_one hx

theorem levelGenusAndPoints_of_in₂_atEveryPrime (h : InAtEveryPrime p) : LevelStatementAtEveryPrime p := by
  classical
  intro X A c t y U M M' z z' s hn hB hk hf
  obtain ⟨⟨μ0, hμ0, hsep⟩, ⟨C, hC⟩, -⟩ := h.h.step X M M' z z' s
  obtain ⟨XX, hXX⟩ := (h.h.cl X M z).2.2.2.1
  have hcl := fun x x' => ((h.h.cl X M z).2.2.2.2.2.2.1 x).2.2.2.1 x'
  have h1 : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x ∈ XX, z.eta x ≠ 0 → μ < ‖z.eta x‖ := by
    refine (Filter.eventually_all_finset XX).mpr fun x _ => ?_
    by_cases h0 : z.eta x = 0
    · exact Eventually.of_forall fun _ h1 => (h1 h0).elim
    · exact (gt_mem_nhds (norm_pos_iff.mpr h0)).mono fun _ h1 _ => h1
  obtain ⟨μ, ⟨h2, h3⟩, h4⟩ := (((h1.and (gt_mem_nhds hμ0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  filter_upwards [hC μ h4 fun κ κ' a b d => hsep κ κ' a b (d.trans h3.le)] with N hF x' hx' h0
  obtain ⟨XX', hXX'⟩ := (h.h.cl X M' (s.pt N)).2.2.2.1
  obtain ⟨x0, hx0, he⟩ := hXX'.2.2 x' hx'
  have hc0 := hXX'.1 x0 hx0
  rw [(((h.h.cl X M' (s.pt N)).2.2.2.2.2.2.1 x0).2.2.2.1 x' he).2] at h0
  obtain ⟨-, -, -, hnear, hsum, hpar⟩ := hF
  obtain ⟨κ, hκ, -⟩ := hnear x0 hc0
  have hb0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  by_cases hη : z.eta κ = 0
  · obtain ⟨f, -, α, H, -, h5, h6⟩ := hB.2.2.2.2.2 κ hκ.1 hη
    have h7 := (hsum XX' hXX' κ hκ.1).1
    rw [(hcl _ _ h6).1, h5] at h7
    have h8 := Finset.single_le_sum (f := (s.pt N).m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hx0, κ, 0, hκ, by rw [smul_zero, hb0, add_zero]⟩ :
        x0 ∈ XX'.filter fun x' => (s.scale N).Clu x' κ)
    exact not_multiplicity_one_of_eta_eq_zero₂_atEveryPrime h (s.pt N) hf (h.perf X A M' hn hf) x0 (le_antisymm (h8.trans_eq h7) hc0) h0
  · obtain ⟨x1, hx1, he1⟩ := hXX.2.2 κ hκ.1
    have h5 := h2 x1 hx1 ((hcl _ _ he1).2 ▸ hη)
    rw [← (hcl _ _ he1).2] at h5
    refine absurd h5 (not_lt.mpr ((pi_norm_le_iff_of_nonneg (le_of_lt h4)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (le_of_lt h4)).mpr fun j => ?_))
    have h6 := (hpar x0 κ hc0 ⟨κ, hκ, 0, by rw [hb0, add_zero]⟩).1 i j
    rw [h0] at h6
    simpa [StepAtEveryPrime.πC, StepAtEveryPrime.φ_norm] using h6

end

end AbsoluteGrothendieck.W82.Eg

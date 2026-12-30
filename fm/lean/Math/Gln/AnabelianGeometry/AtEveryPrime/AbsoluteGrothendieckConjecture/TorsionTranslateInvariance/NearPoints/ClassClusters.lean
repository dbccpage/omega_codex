import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.Convergence


namespace AbsoluteGrothendieck.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ : ℝ}

theorem st_nr_atEveryPrime (hμ : 0 ≤ μ) (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) {y x x2 : z'.G.CC}
    (h : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x) (h' : Eqv z'.β x x2) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x2 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, rfl⟩ := h'
  refine ⟨a + b, ?_⟩
  have e : x + z'.β b - y - s.φ (z.β (s.π (a + b))) =
      (x - y - s.φ (z.β (s.π a))) + (z'.β b - s.φ (z.β (s.π b))) := by
    rw [map_add, et_add_atEveryPrime, map_add]; ring
  show ‖x + z'.β b - y - s.φ (z.β (s.π (a + b)))‖ ≤ μ
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (et_diff_atEveryPrime s hμ hl b))

theorem range_comp_iff_exists_pow_smul_atEveryPrime (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) (y : z.G.CC) :
    (∃ a', y = z.β (s.π a')) ↔ ∃ a : M.B, y = z.β ((p : ℤ_[p]) ^ s.k • a) := by
  rw [hr]
  constructor
  · rintro ⟨a, ha, rfl⟩
    choose t ht using ha
    exact ⟨t, congrArg z.β (funext fun i => by simpa using ht i)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, fun i => ⟨a i, by simp⟩, rfl⟩

theorem cluster_iff_near₃_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x' : z'.G.CC}
    (hx' : ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) {κ : z.G.CC} (hκ : z.Cl κ) :
    s.Clu x' κ ↔ IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) x' := by
  obtain ⟨κ1, h1, h1'⟩ := hx'
  constructor
  · rintro ⟨κ0, a, h0, rfl⟩
    obtain ⟨a', ha'⟩ := (range_comp_iff_exists_pow_smul_atEveryPrime s hr _).mpr ⟨a, rfl⟩
    refine ⟨-a', le_trans (le_of_eq (congrArg norm ?_)) ((h0.2 κ1 h1.1).trans h1')⟩
    simp only [map_neg, et_neg_atEveryPrime, map_add, ha']
    ring
  · rintro ⟨a', ha'⟩
    have h2 : ‖κ1 - (κ + z.β (s.π a'))‖ ≤ μ := by
      have e : s.φ (κ1 - (κ + z.β (s.π a'))) = (x' - s.φ κ - s.φ (z.β (s.π a'))) + -(x' - s.φ κ1) := by
        rw [map_sub, map_add]; ring
      rw [← s.φ_norm, e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    obtain ⟨b, hb⟩ := hs κ1 _ h1.1 (st_cl_atEveryPrime hC z ⟨_, rfl⟩ hκ) h2
    obtain ⟨a, ha⟩ := (range_comp_iff_exists_pow_smul_atEveryPrime s hr _).mp ⟨a', rfl⟩
    refine ⟨κ1, b - a, h1, ?_⟩
    rw [smul_sub, et_sub_atEveryPrime, ← ha, ← add_sub_assoc, ← hb]
    ring

theorem near_iff_eqv_of_class_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x κ : z.G.CC} (hx : z.Cl x)
    (hκ : z.Cl κ) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) (s.φ x) ↔ Eqv (fun a => z.β (s.π a)) x κ := by
  constructor
  · rintro ⟨a, ha⟩
    have h2 : ‖x + z.β (s.π (-a)) - κ‖ ≤ μ := by
      rw [← s.φ_norm]
      refine le_trans (le_of_eq (congrArg norm ?_)) ha
      simp only [map_neg, et_neg_atEveryPrime, map_add, map_sub]
      ring
    obtain ⟨b, hb⟩ := hs _ κ (st_cl_atEveryPrime hC z ⟨_, rfl⟩ hx) hκ h2
    obtain ⟨a', ha'⟩ := (range_comp_iff_exists_pow_smul_atEveryPrime s hr _).mpr ⟨b, rfl⟩
    exact ⟨-a + a', by rw [hb, ha']; simp only [map_add, et_add_atEveryPrime]; ring⟩
  · rintro ⟨a, rfl⟩
    refine ⟨-a, le_trans (le_of_eq ?_) hμ⟩
    simp [et_neg_atEveryPrime]

end

end AbsoluteGrothendieck.W72.Step

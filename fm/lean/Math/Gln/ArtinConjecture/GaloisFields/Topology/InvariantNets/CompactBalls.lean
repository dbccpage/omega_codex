import Gln.ArtinConjecture.GaloisFields.Topology.InvariantNets.UpperRatio

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.HilbertMetricBalls
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hd_symm₂ (Ω : Set E) (x y : E) : hd Ω y x = hd Ω x y := by unfold hd; rw [mul_comm]

theorem order [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : OpenCone Ω) (f : E → ℝ)
    (hhom : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x)
    (hanti : ∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x)
    {x y : E} (hx : x ∈ Ω) (hfx : f x = 1) (hy : y ∈ Ω) (hfy : f y = 1) {R : ℝ} (hR : hd Ω x y ≤ R) :
    birkhoffGauge Ω x y * birkhoffGauge Ω y x ≤ Real.exp R ∧ Real.exp R • x - y ∈ closure Ω := by
  have ha := one_le_upperRatio hΩ f hhom hanti hx hfx hy hfy
  have hb := one_le_upperRatio hΩ f hhom hanti hy hfy hx hfx
  have hab : birkhoffGauge Ω x y * birkhoffGauge Ω y x ≤ Real.exp R := by
    unfold hd at hR
    exact (Real.log_le_iff_le_exp (by positivity)).1 hR
  refine ⟨hab, cl_up hΩ (by nlinarith) hx (upperRatio_pos_and_smul_sub_mem_closure hΩ hy hx).2⟩

theorem ball_compact [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : OpenCone Ω) (f : E → ℝ)
    (hfc : ContinuousOn f Ω)
    (hhom : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x)
    (hanti : ∀ x ∈ Ω, ∀ y ∈ closure Ω, f (x + y) ≤ f x)
    {x : E} (hx : x ∈ Ω) (hfx : f x = 1) (R : ℝ) : IsCompact {y | y ∈ Ω ∧ f y = 1 ∧ hd Ω x y ≤ R} := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  set K := {y : E | Real.exp R • x - y ∈ closure Ω} ∩ {y : E | y - Real.exp (-R) • x ∈ closure Ω} with hK
  have hKcl : IsClosed K :=
    (isClosed_closure.preimage (by fun_prop)).inter (isClosed_closure.preimage (by fun_prop))
  obtain ⟨δ, hδ, hδb⟩ := pointed_bound hΩ
  have hKsub : K ⊆ Metric.closedBall 0 (‖(Real.exp R - Real.exp (-R)) • x‖ / δ + ‖Real.exp (-R) • x‖) := by
    rintro y ⟨h1, h2⟩
    have := hδb _ h2 _ h1
    have he : y - Real.exp (-R) • x + (Real.exp R • x - y) = (Real.exp R - Real.exp (-R)) • x := by
      rw [sub_smul]; abel
    rw [he] at this
    have h3 : ‖y - Real.exp (-R) • x‖ ≤ ‖(Real.exp R - Real.exp (-R)) • x‖ / δ := by
      rw [le_div_iff₀ hδ]; linarith [mul_comm δ ‖y - Real.exp (-R) • x‖]
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - Real.exp (-R) • x) + Real.exp (-R) • x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - Real.exp (-R) • x‖ + ‖Real.exp (-R) • x‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hKc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hKcl hKsub
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨-, h2⟩
    have := open_add_cl hΩ (hΩ.2.2.2.2.1 x hx _ (Real.exp_pos (-R))) h2
    rwa [add_sub_cancel] at this
  have hK'c : IsCompact (K ∩ f ⁻¹' {1}) :=
    hKc.of_isClosed_subset ((hfc.mono hKΩ).preimage_isClosed_of_isClosed hKcl isClosed_singleton)
      inter_subset_left
  set Z : Set (E × ℝ × ℝ) := ((K ∩ f ⁻¹' {1}) ×ˢ (Icc 1 (Real.exp R) ×ˢ Icc 1 (Real.exp R))) ∩
    ((fun p : E × ℝ × ℝ => p.2.1 • p.1 - x) ⁻¹' closure Ω ∩
      ((fun p : E × ℝ × ℝ => p.2.2 • x - p.1) ⁻¹' closure Ω ∩ {p | p.2.1 * p.2.2 ≤ Real.exp R})) with hZ
  have hZc : IsCompact Z :=
    (hK'c.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_closure.preimage (by fun_prop)).inter
        ((isClosed_closure.preimage (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)))
  have hEq : {y | y ∈ Ω ∧ f y = 1 ∧ hd Ω x y ≤ R} = Prod.fst '' Z := by
    ext y
    constructor
    · rintro ⟨hy, hfy, hR⟩
      obtain ⟨hab, o1⟩ := order hΩ f hhom hanti hx hfx hy hfy hR
      have o2 := (order hΩ f hhom hanti hy hfy hx hfx (R := R) (by rw [hd_symm₂]; exact hR)).2
      have h2 : y - Real.exp (-R) • x ∈ closure Ω := by
        have := cl_smul hΩ (Real.exp_pos (-R)) o2
        convert this using 1
        rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      have ha := one_le_upperRatio hΩ f hhom hanti hx hfx hy hfy
      have hb := one_le_upperRatio hΩ f hhom hanti hy hfy hx hfx
      refine ⟨(y, birkhoffGauge Ω x y, birkhoffGauge Ω y x), ⟨⟨⟨⟨o1, h2⟩, hfy⟩, ⟨ha, by nlinarith⟩, ⟨hb, by nlinarith⟩⟩,
        (upperRatio_pos_and_smul_sub_mem_closure hΩ hx hy).2, (upperRatio_pos_and_smul_sub_mem_closure hΩ hy hx).2, hab⟩, rfl⟩
    · rintro ⟨⟨y, M, N⟩, ⟨⟨⟨hK1, hfy⟩, ⟨hM1, -⟩, ⟨hN1, -⟩⟩, h1, h2, h3⟩, rfl⟩
      have hy : y ∈ Ω := hKΩ hK1
      have hfy' : f y = 1 := hfy
      refine ⟨hy, hfy', ?_⟩
      have ha := one_le_upperRatio hΩ f hhom hanti hx hfx hy hfy'
      have hb := one_le_upperRatio hΩ f hhom hanti hy hfy' hx hfx
      have ha' : birkhoffGauge Ω x y ≤ M := upperRatio_le (by linarith) h1
      have hb' : birkhoffGauge Ω y x ≤ N := upperRatio_le (by linarith) h2
      have h3' : M * N ≤ Real.exp R := h3
      unfold hd
      rw [Real.log_le_iff_le_exp (by positivity)]
      calc birkhoffGauge Ω x y * birkhoffGauge Ω y x ≤ M * N := mul_le_mul ha' hb' (by linarith) (by linarith)
        _ ≤ _ := h3'
  rw [hEq]
  exact hZc.image continuous_fst

end ArtinGaloisProofs.HilbertMetricBalls

theorem ArtinGalois.TFanR.coneDistBallCompact_holds : ArtinGalois.TFanR.ConeDistBallCompact := by
  unfold ArtinGalois.TFanR.ConeDistBallCompact
  intro E _ _ _ Ω f hΩ _ hfc hhom hanti _
  exact ⟨fun x hx hfx R => ArtinGaloisProofs.HilbertMetricBalls.ball_compact hΩ f hfc hhom hanti hx hfx R,
    fun x y hx hfx hy hfy R hR => (ArtinGaloisProofs.HilbertMetricBalls.order hΩ f hhom hanti hx hfx hy hfy hR).2⟩

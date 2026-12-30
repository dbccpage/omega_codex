import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.LevelSetBoundaryApproach
open Filter Topology ArtinGalois.TFan

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem add_closure_mem {Ω : Set E} (hΩ : OpenCone Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ closure Ω) :
    x + y ∈ Ω := by
  obtain ⟨ho, hc, _, _, hs, _⟩ := hΩ
  have h : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Ω := by
    have h' := hc.combo_interior_closure_mem_interior (x := x) (y := y) (by rwa [ho.interior_eq]) hy
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rwa [ho.interior_eq] at h'
  have h2 := hs _ h 2 two_pos
  rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
  exact h2

theorem smul_closure_mem {Ω : Set E} (hΩ : OpenCone Ω) {y : E} (hy : y ∈ closure Ω) {t : ℝ} (ht : 0 < t) :
    t • y ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) hy fun z hz => hΩ.2.2.2.2.1 z hz t ht

theorem bd [FiniteDimensional ℝ E] {Ω : Set E} {f : E → ℝ} (hΩ : OpenCone Ω) (hf : ArtinGalois.TFanR.KoszulVinbergProperties Ω f)
    (ℓ : E →L[ℝ] ℝ) {b : E} (hb : b ∈ closure Ω) (hb0 : b ≠ 0) (hlb : ℓ b = 0) {c : ℝ} (hc : 0 < c) :
    ∃ y ∈ Ω, f y = 1 ∧ ℓ y < c := by
  obtain ⟨x, hx⟩ := hΩ.2.2.1
  have : Nontrivial E := ⟨⟨b, 0, hb0⟩⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ) with harderNarasimhan_def
  have hn : 0 < n := by
    rw [harderNarasimhan_def]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have h0 : Tendsto (fun t : ℝ => f (x + t • b) ^ (1 / n) * ℓ x) atTop (𝓝 0) := by
    have h := ((hf.decay x hx b hb hb0).rpow_const (p := 1 / n) (Or.inr (by positivity))).mul_const (ℓ x)
    rwa [Real.zero_rpow (by positivity), zero_mul] at h
  obtain ⟨t, ht, htc⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h0.eventually_lt_const hc)).exists
  have hz : x + t • b ∈ Ω := add_closure_mem hΩ hx (smul_closure_mem hΩ hb ht)
  have hp : 0 < f (x + t • b) := hf.pos _ hz
  have hs : 0 < f (x + t • b) ^ (1 / n) := Real.rpow_pos_of_pos hp _
  refine ⟨f (x + t • b) ^ (1 / n) • (x + t • b), hΩ.2.2.2.2.1 _ hz _ hs, ?_, ?_⟩
  · rw [hf.hom _ hz _ hs, ← harderNarasimhan_def, ← Real.rpow_mul hp.le,
      show 1 / n * -n = -1 by field_simp, Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']
  · rw [map_smul, map_add, map_smul, hlb, smul_zero, add_zero, smul_eq_mul]
    exact htc

end ArtinGaloisProofs.LevelSetBoundaryApproach

theorem ArtinGalois.TFanR.bdApproach_holds : ArtinGalois.TFanR.BdApproach := by
  unfold ArtinGalois.TFanR.BdApproach
  intro E _ _ _ Ω f hΩ hf ℓ _ ⟨b, hb, hb0, hlb⟩ c hc
  exact ArtinGaloisProofs.LevelSetBoundaryApproach.bd hΩ hf ℓ hb hb0 hlb hc

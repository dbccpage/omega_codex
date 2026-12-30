import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem eq_one_or_neg_one_of_smul_eq {g : SL(2, ℤ)} (hg : G2 g) {τ : ℍ} (h : g • τ = τ) : g = 1 ∨ g = -1 := by
  have e := coe_specialLinearGroup_apply g τ
  rw [h] at e
  have hd : ((algebraMap ℤ ℝ (g 1 0) : ℂ) * τ + (algebraMap ℤ ℝ (g 1 1) : ℂ)) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at e
    exact τ.ne_zero e
  rw [eq_div_iff hd] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  have hy := τ.im_pos
  have det := g.2
  rw [Matrix.det_fin_two] at det
  obtain ⟨a, ha⟩ := hg 0 0
  obtain ⟨b, hb⟩ := hg 0 1
  obtain ⟨c, hc⟩ := hg 1 0
  obtain ⟨d, hd⟩ := hg 1 1
  simp at ha hb hc hd
  have ha' : g 0 0 = 2 * a + 1 := by linarith
  have hd' : g 1 1 = 2 * d + 1 := by linarith
  have e3 : (g 0 0 : ℝ) - g 1 1 = 2 * g 1 0 * τ.re := by
    apply mul_right_cancel₀ hy.ne'
    linarith
  have detR : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast det
  have e4 : ((g 0 0 : ℝ) + g 1 1) ^ 2 - 4 = -4 * (g 1 0 * τ.im) ^ 2 := by
    linear_combination 4 * detR - 4 * (g 1 0 : ℝ) * e1 + ((g 0 0 : ℝ) - g 1 1 - 2 * g 1 0 * τ.re) * e3
  have e5 : 4 ≤ (g 0 0 + g 1 1) ^ 2 := by
    have : g 0 0 + g 1 1 = 4 * (b * c - a * d) + 2 := by
      rw [ha', hd', hb, hc] at det
      rw [ha', hd']
      linarith
    rw [this]
    generalize b * c - a * d = m
    rcases le_or_gt 0 m with h | h <;> nlinarith
  have e5' : (4 : ℝ) ≤ ((g 0 0 : ℝ) + g 1 1) ^ 2 := by exact_mod_cast e5
  have e6 : (g 1 0 : ℝ) = 0 := by
    have : (g 1 0 : ℝ) * τ.im = 0 := by nlinarith [sq_nonneg ((g 1 0 : ℝ) * τ.im)]
    exact (mul_eq_zero.1 this).resolve_right hy.ne'
  have e7 : (g 0 0 : ℝ) = g 1 1 := by rw [e6] at e3; linarith
  have e8 : (g 0 1 : ℝ) = 0 := by rw [e6, e7] at e1; linarith
  have i6 : g 1 0 = 0 := by exact_mod_cast e6
  have i8 : g 0 1 = 0 := by exact_mod_cast e8
  rw [i6, mul_zero, sub_zero] at det
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' det with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, i6, i8]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, i6, i8]

theorem exists_nhds_smul_mem_imp_eq_one_or_neg_one (τ : ℍ) : ∃ U ∈ 𝓝 τ, ∀ g : SL(2, ℤ), G2 g → ∀ z ∈ U, g • z ∈ U → g = 1 ∨ g = -1 := by
  obtain ⟨U, hU, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self 𝒮ℒ τ
  exact ⟨U, hU, fun g hg z hz hz' => eq_one_or_neg_one_of_smul_eq hg (h ⟨_, g, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, hz'⟩)⟩

theorem exists_nhds_eq_of_lat_two {v : V} (hv : ¬ Lat 1 v) :
    ∃ S ∈ 𝓝 v, ∀ a ∈ S, ∀ b ∈ S, Lat 2 (a - b) ∨ Lat 2 (a + b) → a = b := by
  have h1 : ¬ Lat 2 (v + v) := fun h => hv fun k => by
    obtain ⟨m, hm⟩ := h k
    refine ⟨m, ?_⟩
    simp at hm ⊢
    linarith
  have h2 : ∀ᶠ p : V × V in 𝓝 (v, v), ¬ Lat 2 (p.1 + p.2) := eventually_not_lat continuous_add.continuousAt h1
  have h3 : ∀ᶠ p : V × V in 𝓝 (v, v), ‖p.1 - p.2‖ < 1 :=
    continuous_sub.norm.continuousAt.eventually_lt continuousAt_const (by simp)
  have h4 := h2.and h3
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h4
  obtain ⟨S, hS, h⟩ := h4
  refine ⟨S, hS, fun a ha b hb hl => ?_⟩
  obtain ⟨h5, h6⟩ := h a ha b hb
  ext k
  obtain ⟨m, hm⟩ := hl.resolve_right h5 k
  have h7 := (norm_le_pi_norm (a - b) k).trans_lt h6
  rw [hm, Real.norm_eq_abs] at h7
  have h8 : |2 * m| < 1 := by exact_mod_cast h7
  rw [Int.abs_lt_one_iff.1 h8] at hm
  simpa [sub_eq_zero] using hm

theorem lattice_two_even_vector (t : Fin 2 → ℤ) : Lat 2 (fun k => ((2 * t k : ℤ) : ℝ)) := fun k => ⟨t k, rfl⟩

theorem exists_nhds_eq_of_isDeckRelated {K : Type} [Finite K] (x : X K) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ g s t, IsDeckRelated y z g s t → y = z := by
  obtain ⟨U, hU, h⟩ := exists_nhds_smul_mem_imp_eq_one_or_neg_one x.1.1
  choose S hS hS' using fun i => exists_nhds_eq_of_lat_two (x.2.1 i)
  have h1 : ∀ᶠ y : X K in 𝓝 x, y.1.1 ∈ U := continuous_subtype_val.fst.continuousAt hU
  have h2 : ∀ᶠ y : X K in 𝓝 x, ∀ i, y.1.2 i ∈ S i := eventually_all.2 fun i =>
    ((continuous_apply i).comp continuous_subtype_val.snd).continuousAt (hS i)
  refine ⟨_, h1.and h2, fun y hy z hz g s t ⟨hg, e, e'⟩ => ?_⟩
  have hg' := h g hg z.1.1 hz.1 (e ▸ hy.1)
  refine Subtype.ext (Prod.ext ?_ (funext fun i => (hS' i _ (hz.2 i) _ (hy.2 i) ?_).symm))
  · rcases hg' with rfl | rfl
    · simpa using e
    · rw [e, ModularGroup.SL_neg_smul, one_smul]
  · have r1 : ∀ v, rm v 1 = v := fun v => by simp [rm]
    have r2 : ∀ v, rm v (-1) = -v := fun v => by
      ext k; fin_cases k <;> simp [rm, vecMul, dotProduct]
    have := lattice_two_even_vector (t i)
    rw [e' i]
    generalize (fun k => ((2 * t i k : ℤ) : ℝ)) = T at this
    rcases hg' with rfl | rfl <;> rcases Int.units_eq_one_or (s i) with hs | hs <;>
      simp [hs, r1, r2, this]

theorem Lat_of_Lat_rm {n : ℤ} {v : V} (g : SL(2, ℤ)) (h : Lat n (rm v g)) : Lat n v := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  have det := g.2
  rw [Matrix.det_fin_two] at det
  have detR : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast det
  simp [rm, vecMul, dotProduct] at ha hb
  intro k
  fin_cases k
  · refine ⟨a * g 1 1 - b * g 1 0, ?_⟩
    simp
    linear_combination (g 1 1 : ℝ) * ha - (g 1 0 : ℝ) * hb - v 0 * detR
  · refine ⟨b * g 0 0 - a * g 0 1, ?_⟩
    simp
    linear_combination (g 0 0 : ℝ) * hb - (g 0 1 : ℝ) * ha - v 1 * detR

theorem lattice_of_eq_or_neg {n : ℤ} {v w : V} (h : Lat n v) (e : w = v ∨ w = -v) : Lat n w := by
  rcases e with rfl | rfl
  exacts [h, lat_neg₂ h]

theorem admissible_affine_action {K : Type} {A : K → V} (h : IsAdmissibleTuple A) (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) :
    IsAdmissibleTuple fun i => ((s i : ℤ) : ℝ) • rm (A i) g + fun k => ((2 * t i k : ℤ) : ℝ) := by
  have hT := fun i => lattice_two_even_vector (t i)
  have hT1 : ∀ i, Lat 1 (fun k => ((2 * t i k : ℤ) : ℝ)) := fun i k => ⟨2 * t i k, by simp⟩
  constructor
  · intro i hl
    have := lat_add₂ hl (lat_neg₂ (hT1 i))
    rw [add_neg_cancel_right] at this
    refine h.1 i (Lat_of_Lat_rm g (lattice_of_eq_or_neg this ?_))
    rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs]
  · intro i j hij
    have h1 : ¬ Lat 2 (rm (A i) g - rm (A j) g) := fun hl => (h.2 i j hij).1
      (Lat_of_Lat_rm g (by simpa only [rm, sub_vecMul] using hl))
    have h2 : ¬ Lat 2 (rm (A i) g + rm (A j) g) := fun hl => (h.2 i j hij).2
      (Lat_of_Lat_rm g (by simpa only [rm, add_vecMul] using hl))
    have a := hT i
    have b := hT j
    dsimp only
    generalize (fun k => ((2 * t i k : ℤ) : ℝ)) = T at a
    generalize (fun k => ((2 * t j k : ℤ) : ℝ)) = T' at b
    constructor <;> intro hl
    · have := lat_add₂ (lat_add₂ hl (lat_neg₂ a)) b
      rcases Int.units_eq_one_or (s i) with hs | hs <;> rcases Int.units_eq_one_or (s j) with hs' | hs'
      · exact h1 (lattice_of_eq_or_neg this (.inl (by simp [hs, hs']; abel)))
      · exact h2 (lattice_of_eq_or_neg this (.inl (by simp [hs, hs']; abel)))
      · exact h2 (lattice_of_eq_or_neg this (.inr (by simp [hs, hs']; abel)))
      · exact h1 (lattice_of_eq_or_neg this (.inr (by simp [hs, hs']; abel)))
    · have := lat_add₂ (lat_add₂ hl (lat_neg₂ a)) (lat_neg₂ b)
      rcases Int.units_eq_one_or (s i) with hs | hs <;> rcases Int.units_eq_one_or (s j) with hs' | hs'
      · exact h2 (lattice_of_eq_or_neg this (.inl (by simp [hs, hs']; abel)))
      · exact h1 (lattice_of_eq_or_neg this (.inl (by simp [hs, hs']; abel)))
      · exact h1 (lattice_of_eq_or_neg this (.inr (by simp [hs, hs']; abel)))
      · exact h2 (lattice_of_eq_or_neg this (.inr (by simp [hs, hs']; abel)))

theorem exists_continuous_deck_of_isDeckRelated {K : Type} {x y : X K} {g s t} (h : IsDeckRelated x y g s t) :
    ∃ φ : X K → X K, Continuous φ ∧ (∀ z, IsDeckRelated z (φ z) g s t) ∧ φ x = y := by
  refine ⟨fun z => ⟨(g⁻¹ • z.1.1, _), admissible_affine_action z.2 g s t⟩, ?_, fun z => ⟨h.1, by simp, fun _ => rfl⟩,
    Subtype.ext (Prod.ext (by simp [h.2.1]) (funext fun i => (h.2.2 i).symm))⟩
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _
  · exact continuous_subtype_val.fst.const_smul (SpecialLinearGroup.mapGL ℝ g⁻¹)
  · have c : Continuous fun z : X K => z.1.2 i := (continuous_apply i).comp continuous_subtype_val.snd
    have c' : Continuous fun z : X K => rm (z.1.2 i) g := c.matrix_vecMul continuous_const
    exact (c'.const_smul ((s i : ℤ) : ℝ)).add continuous_const

end PadicSections.GrothendieckTeichmullerTheory.R

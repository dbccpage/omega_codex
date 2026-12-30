import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.PointReduction
open ProPGrothendieck.CurveTowers.G

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω]
  {abs : AbsoluteValue Ω ℝ} {L : IntermediateField (PadicAlgCl p) Ω} {x y a b : Ω}
  {W z : ValuationSubring Ω} {c c' : PadicAlgCl p}

theorem algebraMap_mem_chart (hc : ‖c‖ ≤ 1) : algebraMap _ Ω c ∈ ModelChart L y :=
  ⟨L.algebraMap_mem c, isIntegral_algebraMap (A := Ω)
    (x := (⟨_, Subring.subset_closure (.inr ⟨c, hc, rfl⟩)⟩ :
      Subring.closure (insert y (algebraMap (PadicAlgCl p) Ω '' {c | ‖c‖ ≤ 1}))))⟩

theorem one_mem_chart : (1 : Ω) ∈ ModelChart L y := ⟨one_mem L, isIntegral_one⟩

theorem mem_of_mem_chart (hW : IsSpecialFibrePoint₂ p abs W) (hy : y ∈ W) (ha : a ∈ ModelChart L y) : a ∈ W := by
  have le : Subring.closure (insert y (algebraMap (PadicAlgCl p) Ω '' {c | ‖c‖ ≤ 1})) ≤ W.toSubring :=
    Subring.closure_le.2 (Set.insert_subset hy (Set.image_subset_iff.2 hW.2.2.1))
  have h : IsIntegral W a :=
    ha.2.map_of_comp_eq (T := W) (Subring.inclusion le) (RingHom.id Ω) (RingHom.ext fun _ => rfl)
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact b.2

theorem value_unique (hz : ProPGrothendieck.IsPlaceTrivialOnConstants (PadicAlgCl p) z) (h : z.valuation (a - algebraMap _ Ω c) < 1)
    (h' : z.valuation (a - algebraMap _ Ω c') < 1) : c = c' := by
  have lt : algebraMap _ Ω (c - c') ∈ z.nonunits := by
    simpa [ValuationSubring.mem_nonunits_iff] using z.valuation.map_sub_lt h' h
  rcases z.mem_nonunits_iff_or.1 lt with e | e
  · exact sub_eq_zero.1 ((map_eq_zero _).1 e)
  · exact absurd (hz.2 _ (isAlgebraic_algebraMap _).inv) e

theorem exists_value (habs : ∀ c : PadicAlgCl p, abs (algebraMap _ Ω c) = ‖c‖) (hW : IsSpecialFibrePoint₂ p abs W)
    (hz : PlaceLiesInResidueDisc L x W z) (hy : y ∈ W) (hx : y = x ∨ y = x⁻¹) (hb : b ∈ ModelChart L y) :
    ∃ c : PadicAlgCl p, z.valuation (b - algebraMap _ Ω c) < 1 ∧ (W.valuation b < 1 ↔ ‖c‖ < 1) := by
  obtain ⟨c, hc, small⟩ := hz.2 b ⟨y, hy, hx, 1, one_mem_chart, map_one _, by rwa [mul_one]⟩
  refine ⟨c, hc, small, fun h => ?_⟩
  refine ((W.valuation_le_one_iff b).2 (mem_of_mem_chart hW hy hb)).lt_of_ne fun unit => ?_
  have b0 : b ≠ 0 := by rintro rfl; simp at unit
  obtain ⟨d, hd, -⟩ := hz.2 b⁻¹ ⟨y, hy, hx, b, hb, unit, by simpa [b0] using one_mem_chart⟩
  obtain ⟨e, he, he'⟩ := hz.2 (algebraMap _ Ω c * b⁻¹)
    ⟨y, hy, hx, b, hb, unit, by simpa [b0] using algebraMap_mem_chart h.le⟩
  have inv : z.valuation b⁻¹ ≤ 1 := by
    simpa only [sub_add_cancel] using z.valuation.map_add_le hd.le
      ((z.valuation_le_one_iff _).2 (hz.1.2 _ (isAlgebraic_algebraMap d)))
  obtain rfl : e = 1 := value_unique hz.1 he <| by
    rw [map_one, ← mul_inv_cancel₀ b0, ← sub_mul, map_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right' inv).trans_lt hc
  refine (he' ?_).ne norm_one
  rw [map_mul, map_inv₀, unit, inv_one, mul_one, ← W.mem_nonunits_iff, W.mem_nonunits_iff_or,
    or_iff_not_imp_left, map_eq_zero]
  intro c0 mem
  have := hW.1 _ mem
  rw [map_inv₀, habs, inv_le_one₀ (norm_pos_iff.2 c0)] at this
  exact this.not_gt h

variable {δ : Ω →+* Ω}
  (hconst : ∀ c : PadicAlgCl p, ∃ c' : PadicAlgCl p, δ (algebraMap _ Ω c) = algebraMap _ Ω c' ∧
    (‖c‖ ≤ 1 → ‖c'‖ ≤ 1) ∧ (‖c'‖ < 1 → ‖c‖ < 1))
  (hL : ∀ a ∈ L, δ a ∈ L)
include hconst hL

theorem apply_mem_chart (hy : δ y = y) (ha : a ∈ ModelChart L y) : δ a ∈ ModelChart L y := by
  set A := Subring.closure (insert y (algebraMap (PadicAlgCl p) Ω '' {c | ‖c‖ ≤ 1}))
  have le : A ≤ A.comap δ := by
    refine Subring.closure_le.2 (Set.insert_subset (Subring.subset_closure (.inl hy)) ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c', e, h, -⟩ := hconst c
    exact Subring.subset_closure (.inr ⟨c', h hc, e.symm⟩)
  exact ⟨hL a ha.1, ha.2.map_of_comp_eq (δ.restrict A A le) δ (RingHom.ext fun _ => rfl)⟩

theorem apply_mem {D : Derivation (PadicAlgCl p) Ω Ω}
    (habs : ∀ c : PadicAlgCl p, abs (algebraMap _ Ω c) = ‖c‖) (good : Gd abs D L x) (hW : IsSpecialFibrePoint₂ p abs W)
    (hz : PlaceLiesInResidueDisc L x W z) (hδx : δ x = x) (hδv : ∀ a ∈ L, abs a < 1 → abs (δ a) < 1)
    (hδz : ∀ a, z.valuation a < 1 → z.valuation (δ a) < 1) (ha : a ∈ L) (haW : a ∈ W) : δ a ∈ W := by
  obtain ⟨a', ⟨y, hy, hx, b, hb, unit, hab⟩, near⟩ := good.2.2 W hW a ha haW
  have hδy : δ y = y := by rcases hx with rfl | rfl <;> simp [hδx]
  have b0 : b ≠ 0 := by rintro rfl; simp at unit
  have hδb := apply_mem_chart hconst hL hδy hb
  have unit' : W.valuation (δ b) = 1 := by
    refine ((W.valuation_le_one_iff _).2 (mem_of_mem_chart hW hy hδb)).eq_of_not_lt fun lt => ?_
    obtain ⟨c, hc, small⟩ := exists_value habs hW hz hy hx hb
    obtain ⟨d, hd, small'⟩ := exists_value habs hW hz hy hx hδb
    obtain ⟨c', e, -, h⟩ := hconst c
    obtain rfl : d = c' := value_unique hz.1 hd (by simpa only [map_sub, e] using hδz _ hc)
    exact (small.2 (h (small'.1 lt))).ne unit
  have mem : δ a' ∈ W := by
    have := mem_of_mem_chart hW hy (apply_mem_chart hconst hL hδy hab)
    rwa [← W.valuation_le_one_iff, map_mul, map_mul, unit', mul_one, W.valuation_le_one_iff] at this
  have ha' : a' ∈ L := by simpa [b0] using div_mem hab.1 hb.1
  simpa using add_mem (hW.2.1 _ (hδv _ (sub_mem ha ha') near)) mem

end MainClauses.AnabelianReciprocity.PadicSection.Covers.PointReduction

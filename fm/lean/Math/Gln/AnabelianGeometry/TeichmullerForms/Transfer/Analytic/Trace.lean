import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Affine

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace AffineModel
variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} (ι : Qbar →+* ℂ) (R : AffineModel C)

theorem exists_ncard_le : ∃ n, ∀ x, ((R.domain ι).proj ⁻¹' {x}).Finite ∧ ((R.domain ι).proj ⁻¹' {x}).ncard ≤ n := by
  classical
  obtain ⟨T, hT⟩ := R.exists_diagonal (ι := ι)
  refine ⟨T.card, fun x => ?_⟩
  have h : LinearIndependent ℂ fun (p : (R.domain ι).proj ⁻¹' {x}) (a : T) => value a.1.1.1 p.1 := by
    refine .of_comp (Matrix.vecMulLinear (.of fun (a : T) (q : (R.domain ι).proj ⁻¹' {x}) => value a.1.2.1 q.1)) ?_
    convert Pi.linearIndependent_single_one ((R.domain ι).proj ⁻¹' {x}) ℂ with p
    ext q
    refine ((Finset.sum_coe_sort T _).trans (hT p q (p.2.trans q.2.symm))).trans ?_
    simp [Pi.single_apply, Subtype.ext_iff, eq_comm]
  have := h.finite
  have := Fintype.ofFinite ((R.domain ι).proj ⁻¹' {x})
  exact ⟨toFinite _, by simpa using h.fintype_card_le_finrank⟩

def fibre (x : Fin d → ℂ) : Finset (R.domain ι) := ((R.exists_ncard_le ι).choose_spec x).1.toFinset

theorem exists_card_fibre_le : ∃ n, ∀ x, (R.fibre ι x).card ≤ n :=
  (R.exists_ncard_le ι).imp fun _ h x => (ncard_eq_toFinset_card _ _).ge.trans (h x).2

variable {ι R} {x : Fin d → ℂ}

@[simp] theorem mem_fibre {p : R.domain ι} : p ∈ R.fibre ι x ↔ (R.domain ι).proj p = x := by simp [fibre]

theorem lintegral_eq_lintegral_sum {G : R.domain ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p = ∫⁻ x, ∑ p ∈ R.fibre ι x, G p := by
  refine (lintegral_eq_lintegral_tsum hG).trans (lintegral_congr fun x => ?_)
  rw [← Finset.tsum_subtype', fibre, Finite.coe_toFinset]

theorem volume_preimage_lt_top {K : Set (Fin d → ℂ)} (hK : IsCompact K) : volume ((R.domain ι).proj ⁻¹' K) < ∞ := by
  obtain ⟨n, hn⟩ := R.exists_card_fibre_le ι
  have hm := (continuous_proj (M := R.domain ι)).measurable hK.measurableSet
  rw [← lintegral_indicator_one hm, lintegral_eq_lintegral_sum (measurable_one.indicator hm)]
  refine (lintegral_mono (g := fun x => n * K.indicator 1 x) fun x => ?_).trans_lt ?_
  · refine (Finset.sum_le_card_nsmul _ _ (K.indicator 1 x) fun p hp => mem_fibre.1 hp ▸ le_rfl).trans ?_
    grw [nsmul_eq_mul, hn]
  · rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator_one hK.measurableSet]
    exact ENNReal.mul_lt_top (by simp) hK.measure_lt_top

theorem differentiableAt_trace {U : Set (Fin d → ℂ)} (hU : U ∈ 𝓝 x) (hc : IsCompact ((R.domain ι).proj ⁻¹' U))
    {h : R.domain ι → ℂ} (hh : ∀ p, SmoothAt ℂ h p) : DifferentiableAt ℂ (fun y => ∑ p ∈ R.fibre ι y, h p) x := by
  refine (DifferentiableAt.fun_sum (u := R.fibre ι x) (A := fun p y => h (sheet p y)) fun p hp =>
    mem_fibre.1 hp ▸ (hh p).differentiableAt (by simp)).congr_of_eventuallyEq ?_
  have ht p (hp : p ∈ R.fibre ι x) : Tendsto (sheet p) (𝓝 x) (𝓝 p) := mem_fibre.1 hp ▸ tendsto_sheet p
  have h1 : ∀ᶠ y in 𝓝 x, ∀ p ∈ R.fibre ι x, sheet p y ∈ R.fibre ι y := (Finset.eventually_all _).2 fun p hp => by
    simpa [mem_fibre.1 hp] using eventually_proj_sheet p
  have h2 : ∀ᶠ y in 𝓝 x, ∀ p ∈ R.fibre ι x, ∀ q ∈ R.fibre ι x, p ≠ q → sheet p y ≠ sheet q y := by
    simp only [Finset.eventually_all, eventually_imp_distrib_left]
    exact fun p hp q hq hn => ((ht p hp).prodMk_nhds (ht q hq)).eventually (isClosed_diagonal.compl_mem_nhds hn)
  have h3 : ∀ᶠ y in 𝓝 x, ∀ q ∈ (R.domain ι).proj ⁻¹' U, (R.domain ι).proj q = y → ∃ p ∈ R.fibre ι x, sheet p y = q := by
    refine hc.eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : (R.domain ι).proj p = x
    · exact ((eventually_sheet_proj p).prod_inr_nhds x).mono fun k hk he => ⟨p, mem_fibre.2 hp, he ▸ hk⟩
    · exact eventually_of_mem ((isOpen_ne_fun continuous_proj.snd' continuous_fst).mem_nhds hp) fun k hk he => (hk he).elim
  filter_upwards [h1, h2, h3, hU] with y h1 h2 h3 hy
  exact (Finset.sum_nbij (sheet · y) h1 (fun p hp q hq => not_imp_not.1 (h2 p hp q hq))
    (fun q hq => h3 q (by simpa [mem_fibre.1 hq]) (mem_fibre.1 hq)) fun _ _ => rfl).symm

theorem lintegral_trace_ne_top {h : R.domain ι → ℂ} (hh : Measurable h) {w : (Fin d → ℂ) → ℝ} (hw : Measurable w)
    (hi : ∫⁻ p, ENNReal.ofReal ((‖h p‖ / w ((R.domain ι).proj p)) ^ 2) ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal ((‖∑ p ∈ R.fibre ι x, h p‖ / w x) ^ 2) ≠ ∞ := by
  obtain ⟨n, hn⟩ := R.exists_card_fibre_le ι
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := n)) hi) ?_
  rw [lintegral_eq_lintegral_sum (by exact ((hh.norm.div (hw.comp continuous_proj.measurable)).pow_const 2).ennreal_ofReal),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul n.cast_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  grw [div_pow, norm_sum_le, sq_sum_le_card_mul_sum_sq, hn, mul_div_assoc, Finset.sum_div]
  exact (congrArg _ (Finset.sum_congr rfl fun p hp => by rw [mem_fibre.1 hp, div_pow])).le

end AffineModel

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic

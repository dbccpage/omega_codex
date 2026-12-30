import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers

noncomputable section
namespace FiniteCoverTheory.Converse.Build
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set
open Trace (part)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {Γ : Type} [Group Γ] {s : Z →* Γ} {Φ B C : Z → ℝ}

theorem integrable_correlation (b : 𝓔.Tame B) (c : 𝓔.Tame C) (z) : Integrable fun σ => Z.exp σ * B σ * C (σ * z) :=
  have := b.continuous; have := c.continuous
  Continuous.integrable_of_hasCompactSupport (by fun_prop) b.compact.mul_left.mul_right

theorem integrableOn_corr_of_isLocallyConstant (k : 𝓔.Crosses κ) (l : IsLocallyConstant s) (b : Within univ B) : IntegrableOn (corr B B) (s ⁻¹' {1}ᶜ) κ :=
  have : IsFiniteMeasureOnCompacts (κ.restrict (s ⁻¹' {1}ᶜ)) :=
    ⟨fun K c => (Measure.restrict_apply c.measurableSet).trans_lt (k.finite (c.inter_right (l {1}).isClosed_compl) (by simp))⟩
  (b.corr b).continuous.integrable_of_hasCompactSupport (b.corr b).compact

theorem integral_correlation_le (k : 𝓔.Crosses κ) (l : IsLocallyConstant s) (t : ∀ g, 𝓔.Tame (part s g Φ)) (T : Finset Γ) :
    letI S := ∑ g ∈ T, part s g Φ
    𝓔.Tame S ∧ ∫ z in s ⁻¹' {1}ᶜ, corr S S z ∂κ ≤ 2 * (mass S * comass S - 𝓔.E S + ∑ g ∈ T, 𝓔.E (part s g Φ)) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨.zero, by simp [corr, mass]⟩
  | insert g T n h =>
    simp only [Finset.sum_insert n]
    have d : Disjoint (tsupport (part s g Φ)) (tsupport (∑ g ∈ T, part s g Φ)) := by
      refine (disjoint_compl_right (a := s ⁻¹' {g})).mono (closure_minimal support_indicator_subset (l.isClosed_fiber g))
        (closure_minimal (fun z ne (e : s z = g) => ne (by simp [Trace.part_apply, e, n])) (l {g}).isClosed_compl)
    have zero {z} (ne : s z ≠ 1) σ : part s g Φ σ * part s g Φ (σ * z) = 0 := by by_cases e : s σ = g <;> simp [Trace.part_apply, e, ne]
    have b := t g
    generalize ∑ g ∈ T, part s g Φ = C, part s g Φ = B at *
    obtain ⟨c, le⟩ := h
    have x := k.radon.integrable (b.self.within_compl_one_corr_of_disjoint c.self d)
    have y := k.radon.integrable (c.self.within_compl_one_corr_of_disjoint b.self d.symm)
    refine ⟨b.add c, ?_⟩
    rw [setIntegral_congr_fun (g := corr B C + corr C B + corr C C) (l _).measurableSet,
      integral_add' (x.add y).integrableOn (integrableOn_corr_of_isLocallyConstant k l (c.self.mono (subset_univ _)))]
    · have := setIntegral_le_integral (s := s ⁻¹' {1}ᶜ) (x.add y) (.of_forall (add_nonneg (b.self.corr c.self).nonneg (c.self.corr b.self).nonneg))
      rw [integral_add' x y, ← show _ = ∫ z, corr B C z ∂κ from k.len .zero b c d, ← show _ = ∫ z, corr C B z ∂κ from k.len .zero c b d.symm] at this
      simp only [Energy.len, zero_add, Energy.energy_zero, add_comm C B] at this
      have pos : 0 ≤ mass B * comass B := mul_nonneg (integral_nonneg b.nonneg) (integral_nonneg b.self.exp.nonneg)
      rw [b.mass_add c, b.comass_add c]; linarith
    intro z ne
    simp only [Pi.add_apply, corr]
    rw [← integral_add' (integrable_correlation b c z) (integrable_correlation c b z),
      ← integral_add' ((integrable_correlation b c z).add (integrable_correlation c b z)) (integrable_correlation c c z)]
    congr with σ
    simp only [Pi.add_apply]; linear_combination Z.exp σ * zero ne σ

def tentFunction (ξ : ℝ) : ℝ := max (4⁻¹ - |ξ|) 0

@[fun_prop] theorem continuous_tentFunction : Continuous tentFunction := by unfold tentFunction; fun_prop

theorem support_tent_subset_Ioo : tentFunction.support ⊆ Ioo (-4⁻¹) 4⁻¹ := fun ξ n => abs_lt.1 (by simpa [tentFunction] using n)

theorem isShortUnimodal_tent : IsShortUnimodal tentFunction := by
  refine ⟨fun ξ => ⟨le_max_right .., max_le (by linarith [abs_nonneg ξ]) zero_le_one⟩, continuous_tentFunction.lowerSemicontinuous,
    fun r => convex_iff_ordConnected.2 ⟨fun x a y b z m => ?_⟩, -4⁻¹, support_tent_subset_Ioo.trans (by norm_num)⟩
  simp only [tentFunction] at *; grind

theorem crossings_le {L : Lin} [World L] [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} (mat : Conductors.Matches γ c) :
    ∃ C : ℝ, ∀ j H, SlidingFunctions.Tame j H → c.κTotal {u | |Z.pos u| ≤ 1 / 2 ∧ γ u ∉ H} ≤ .ofReal (C * j) := by
  classical
  have := Zeros.riemann Main.riemann; have A := Crossings.arith mat.arithmetic
  obtain ⟨S, solved⟩ := A.solved
  obtain ⟨C₀, strips⟩ := Conductors.Strips.out mat
  obtain ⟨C, hump⟩ := Curves.tsum_energy_part_le_of_hump (𝓔 := c.square.energy) (χ := fun _ => 1) (h := 1) A.slabFinite (by simp)
    (fun t => ⟨Z.real t, by simp⟩) solved.gives continuous_const (C₀ * 1)
  let Φ (z : Z) := tentFunction (Z.pos z)
  have w : Within univ Φ := ⟨by fun_prop, .intro (Z.isCompact_preimage_pos (isCompact_Icc (a := -4⁻¹) (b := 4⁻¹))) fun z n =>
    by_contra fun h => n (Ioo_subset_Icc_self (support_tent_subset_Ioo h)), fun _ => le_max_right .., subset_univ _⟩
  obtain ⟨a, pos, lt⟩ : ∃ a, 0 < a ∧ a < corr Φ Φ 1 := exists_between <| Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (by fun_prop) w.compact.mul_left.mul_right (fun σ => mul_nonneg (w.exp.nonneg σ) (w.nonneg _)) (by simp [Φ, tentFunction])
  let far := Z.pos ⁻¹' Icc (-(1 / 2)) (1 / 2) ∩ {z | corr Φ Φ z ≤ a}
  have fin : c.κTotal far < ⊤ := solved.crosses.finite ((Z.isCompact_preimage_pos isCompact_Icc).inter_right
    (isClosed_le (w.corr w).continuous continuous_const)) fun m => lt.not_ge m.2
  let C' := C * ∫ ξ, Real.exp ξ * tentFunction ξ
  let b := Real.log (∫ ξ, tentFunction ξ)⁻¹
  refine ⟨c.κTotal.real far + 2 * (|mass Φ * comass Φ| + |C'| * (1 + |b|)) / a, ?_⟩
  rintro j _ ⟨K, _, gal, rfl, le, -⟩
  have := (InfiniteGalois.normal_iff_isGalois K).2 gal
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (GalQ ⧸ K.fixingSubgroup)
  have := QuotientGroup.discreteTopology K.fixingSubgroup_isOpen
  have one := Motives.Arithmetic.one_le_genus K
  have j1 := one.trans le
  let s := (QuotientGroup.mk' K.fixingSubgroup).comp γ.toMonoidHom
  have l : IsLocallyConstant s := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp γ.continuous)
  have sum := (hump s l _ one (fun ι i ξ => QuotientGroup.forall_mk.2 fun g => by
    have := strips K g ξ 1 one_pos ι i
    simp only [← QuotientGroup.eq, eq_comm (a := (g : GalQ ⧸ K.fixingSubgroup))] at this
    exact this) _ isShortUnimodal_tent).trans (ENNReal.ofReal_le_ofReal (q := |C'| * (1 + |b|) * j) <| by
      rw [mul_right_comm, mul_assoc |C'|]
      refine (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _)))
      rw [abs_of_nonneg (by linarith)]; change _ + |b| ≤ _; nlinarith [abs_nonneg b])
  simp only [one_mul, tsum_fintype] at sum
  have f g : c.square.energy.Fin (part s g Φ) :=
    by_contra fun n => ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum) g (Finset.mem_univ _) (ite_eq_right n)
  replace sum : ∑ g, c.square.energy.E (part s g Φ) ≤ |C'| * (1 + |b|) * j := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun g _ => Energy.nonneg _ (f g)]
    exact le_of_eq_of_le (Finset.sum_congr rfl fun g _ => (ite_eq_left (f g)).symm) sum
  have main := integral_correlation_le solved.crosses l (fun g => ⟨f g, (l.isClopen_fiber g).continuous_indicator w.continuous⟩) .univ
  rw [show ∑ g, part s g Φ = Φ by ext; simp [Trace.part_apply]] at main
  have i := integrableOn_corr_of_isLocallyConstant solved.crosses l w
  have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall (w.corr w).nonneg) i a
  calc _ ≤ c.κTotal far + c.κTotal.restrict (s ⁻¹' {1}ᶜ) {z | a ≤ corr Φ Φ z} := by
        rw [Measure.restrict_apply' (l _).measurableSet]
        exact (measure_mono fun z m => (le_total (corr Φ Φ z) a).imp (⟨abs_le.1 m.1, ·⟩) (⟨·, mt (QuotientGroup.eq_one_iff _).1 m.2⟩)).trans
          (measure_union_le ..)
    _ ≤ _ := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_measureReal fin.ne, ← ofReal_measureReal (i.measure_ge_lt_top pos).ne]
      gcongr
      · exact le_mul_of_one_le_right measureReal_nonneg j1
      rw [div_mul_eq_mul_div, le_div_iff₀ pos]
      linarith [main.2, Energy.nonneg _ main.1.1, le_abs_self (mass Φ * comass Φ), le_mul_of_one_le_right (abs_nonneg (mass Φ * comass Φ)) j1]

end FiniteCoverTheory.Converse.Build

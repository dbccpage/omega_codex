import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.FinitelyManyNorms
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U0K1
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem residue_eq_zero_of_norm_lt_one₃ (b : ConstantFieldWithResidueMap l Ω κ) (d : b.O) (h : ‖b.j d‖ < 1) : b.r d = 0 := by
  by_contra hr
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hu : IsUnit d := isUnit_of_map_unit b.r d (Ne.isUnit hr)
  obtain ⟨v, hv⟩ := hu
  have h1 : ‖b.j (v : b.O)‖ * ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ = 1 := by
    rw [← norm_mul, ← map_mul]
    have : ((v : b.O) : Ω) * ((v⁻¹ : b.Oˣ) : b.O) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [this, map_one, norm_one]
  have h2 : ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ ≤ 1 := (b.ok.2.2.1 _).1 (v⁻¹ : b.Oˣ).1.2
  rw [hv] at h1
  have : ‖b.j d‖ * ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ < 1 := by
    calc ‖b.j d‖ * ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ ≤ ‖b.j d‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact h
  rw [h1] at this; exact lt_irrefl _ this

theorem exists_bound_lt_one_of_finset {α : Type} (s : Finset α) (g : α → ℝ) (hg : ∀ x ∈ s, g x < 1) :
    ∃ M, M < 1 ∧ ∀ x ∈ s, g x ≤ M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨M, hM, hM'⟩ := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
    refine ⟨max M (g a), max_lt hM (hg a (Finset.mem_insert_self _ _)), fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact le_max_right _ _
    · exact (hM' x hx).trans (le_max_left _ _)

theorem exists_integer_eq_of_norm_le_one (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) {c : ℂ_[l]} (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1) :
    ∃ c0 : b.O, b.j c0 = c := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have hal : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k.1) := Algebra.IsAlgebraic.isAlgebraic _
  have hal' : IsAlgebraic ℚ_[l] c := by
    have := hal.algebraMap (A := ℂ_[l]) (S := k.1)
    simpa using this
  obtain ⟨c0, hc0⟩ := (b.ok.2.2.2 c).2 hal'
  exact ⟨⟨c0, (b.ok.2.2.1 c0).2 (by rw [hc0]; exact hc1)⟩, hc0⟩

theorem approximateHom_norm_add_sub_le_max {S S' : Type} [NormedCommRing S] [NormedCommRing S'] [IsUltrametricDist S'] {s : S → S'} {ρ : ℝ}
    (hs : IsApproximateHom s ρ) {a d : S} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ‖s (a + d) - s a‖ ≤ max ‖d‖ ρ := by
  obtain ⟨-, h⟩ := hs
  have e1 := (h a d ha hd).2.1
  have e2 := (h d d hd hd).1
  have : s (a + d) - s a = (s (a + d) - s a - s d) + s d := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e1.trans (le_max_right _ _)) e2)

theorem exists_radius_lt_one_flat_sub_residue_le (b : ConstantFieldWithResidueMap l Ω κ) {B : Type} [NormedField B] [Algebra κ B] {ρ : ℝ} {sh : B → ℂ_[l]} {fl : ℂ_[l] → B}
    (hT : NormedTilt b ρ B sh fl) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (rd : ℂ_[l] → B)
    (hrd : ∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) (k : FinitePadicSubfield l) :
    ∃ ρ', ρ ≤ ρ' ∧ ρ' < 1 ∧ ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖fl c - rd c‖ ≤ ρ' ∧ ‖sh (rd c) - c‖ ≤ ρ' := by
  have : IsUltrametricDist B := hT.ul.1.1
  have hfl : IsApproximateHom fl ρ := hT.ul.2.2.2.1
  set q : ℂ_[l] → ℝ := fun c => max ‖fl c - rd c‖ ‖sh (rd c) - c‖ with hq
  have hpt : ∀ c ∈ k.1, ‖c‖ ≤ 1 → q c < 1 := fun c hc hc1 => by
    obtain ⟨c0, rfl⟩ := exists_integer_eq_of_norm_le_one b k hc hc1
    set x := algebraMap κ B (b.r c0) with hx
    have hrx : rd (b.j c0) = x := hrd c0
    have h1 : ‖sh x - b.j c0‖ < 1 := (hT.ul.2.2.2.2 c0).1
    have hxn : ‖x‖ ≤ 1 := by
      rw [← (hT.iv.1 x).1]
      have : sh x = (sh x - b.j c0) + b.j c0 := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hc1)
    have hshx : ‖sh x‖ ≤ 1 := by rw [(hT.iv.1 x).1]; exact hxn
    set d := b.j c0 - sh x with hd
    have hdn : ‖d‖ < 1 := by rw [hd, norm_sub_rev]; exact h1
    have e1 := approximateHom_norm_add_sub_le_max hfl hshx hdn.le
    rw [show sh x + d = b.j c0 by rw [hd]; ring] at e1
    have e2 := (hT.iv.1 x).2 hxn
    have hfc : ‖fl (b.j c0) - x‖ ≤ max ‖d‖ ρ := by
      have : fl (b.j c0) - x = (fl (b.j c0) - fl (sh x)) + (fl (sh x) - x) := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 (e2.trans (le_max_right _ _)))
    simp only [hq, hrx]
    refine max_lt (lt_of_le_of_lt hfc (max_lt hdn hρ1)) h1
  have hcpt := PadicSections.G.LocalFieldCompactness.cpt k 1
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hcpt hρ0
  obtain ⟨M, hM1, hM⟩ := exists_bound_lt_one_of_finset htf.toFinset q fun c hc => by
    have := hts (htf.mem_toFinset.1 hc); exact hpt c this.1 this.2
  refine ⟨max ρ M, le_max_left _ _, max_lt hρ1 hM1, fun c hc hc1 => ?_⟩
  obtain ⟨ci, hci, hcci⟩ := Set.mem_iUnion₂.1 (hcov ⟨hc, hc1⟩)
  have hqi : q ci ≤ M := hM ci (htf.mem_toFinset.2 hci)
  have hci' := hts hci
  rw [Metric.mem_ball, dist_eq_norm] at hcci
  obtain ⟨c0, rfl⟩ := exists_integer_eq_of_norm_le_one b k hc hc1
  obtain ⟨c1, rfl⟩ := exists_integer_eq_of_norm_le_one b k hci'.1 hci'.2
  have hr : b.r c0 = b.r c1 := by
    have : b.r (c0 - c1) = 0 := residue_eq_zero_of_norm_lt_one₃ b _ (by
      rw [show b.j ((c0 - c1 : b.O) : Ω) = b.j c0 - b.j c1 by simp]; exact hcci.trans hρ1)
    rw [map_sub, sub_eq_zero] at this; exact this
  have hrr : rd (b.j c0) = rd (b.j c1) := by rw [hrd, hrd, hr]
  have hq1 : ‖fl (b.j c1) - rd (b.j c1)‖ ≤ M := (le_max_left _ _).trans hqi
  have hq2 : ‖sh (rd (b.j c1)) - b.j c1‖ ≤ M := (le_max_right _ _).trans hqi
  constructor
  · have e := approximateHom_norm_add_sub_le_max hfl hci'.2 (show ‖b.j c0 - b.j c1‖ ≤ 1 from (hcci.trans hρ1).le)
    rw [show b.j c1 + (b.j c0 - b.j c1) = b.j c0 by ring] at e
    rw [hrr]
    have : fl (b.j c0) - rd (b.j c1) = (fl (b.j c0) - fl (b.j c1)) + (fl (b.j c1) - rd (b.j c1)) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e.trans ?_) (hq1.trans (le_max_right _ _)))
    exact max_le (hcci.le.trans (le_max_left _ _)) (le_max_left _ _)
  · rw [hrr]
    have : sh (rd (b.j c1)) - b.j c0 = (sh (rd (b.j c1)) - b.j c1) - (b.j c0 - b.j c1) := by ring
    rw [this]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq2.trans (le_max_right _ _)) ?_)
    rw [norm_neg]; exact hcci.le.trans (le_max_left _ _)
end U0K1
end PadicSections.G.LocalCurveModels

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part08

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField ProPGrothendieck.PlaceModelReduction.L Module
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {κ F : Type} [Field κ] [Field F] [Algebra (Qb p) F] {b : ConstantFieldWithResidueMap p (Qb p) κ} {L : IntermediateField (Qb p) F}
theorem mem_chart_iff_mem_integral (hO : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1) (u a : L) : (a : F) ∈ CurveTowers.G.ModelChart L (u : F) ↔ a ∈ IntegralOverChart b u := by
  have hS : {c : Qb p | ‖c‖ ≤ 1} = (b.O : Set (Qb p)) := (Set.ext hO).symm
  constructor
  · intro h
    have h2 := h.2
    rw [hS] at h2
    exact (d3_cg (b.O : Set (Qb p)) u a).1 h2
  · intro h
    refine ⟨a.2, ?_⟩
    rw [hS]
    exact (d3_cg (b.O : Set (Qb p)) u a).2 h
end
theorem d3_of (d2 : ProPGrothendieck.PlaceModelReduction.L.K.D2) : ProPGrothendieck.PlaceModelReduction.L.K.D3 := by
  intro p _ κ F _ _ _ b L nj cv M i gi on np
  have tx := M.ff.2.1
  refine ⟨M.t.2, (transcendental_algebraMap_iff (algebraMap L F).injective).2 tx, fun v na vc gx => ?_⟩
  have hO : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1 := fun c => by rw [b.ok.2.2.1, nj]
  have h0 : ∀ a : L, a ∈ (absoluteValueValuationSubring₂ v na).comap (algebraMap L F) ↔ v (algebraMap L F a) ≤ 1 := fun _ => Iff.rfl
  obtain ⟨i', hi⟩ := (M.ff.2.2.2 _).1 (show LiesOverGaussPoint₂ b M.t ((absoluteValueValuationSubring₂ v na).comap (algebraMap L F)) from ⟨fun c => by rw [hO, h0, ← vc c]; rfl, fun c hc => by
    rw [valuation_eq_one_iff_abs_eq_one h0]; exact (gx c).trans (max_eq_left ((hO c).1 hc))⟩)
  rw [on i'] at hi
  have hm : ∀ a : L, a ∈ M.V i ↔ v (algebraMap L F a) ≤ 1 := fun a => hi ▸ h0 a
  have gs := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have sj := (M.rd i).2.2.1
  have loc := (M.rd i).2.1
  have h2 := (M.rd i).2.2.2
  obtain ⟨fg, ⟨x0, tx0, ax0⟩, cl⟩ := (M.rd i).1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have t1 : (M.V i).valuation M.t = 1 := by simpa using gs.2 0 b.O.zero_mem
  have t0 : M.t ≠ 0 := fun o => by simp [o] at t1
  have tU : M.t ∈ M.V i := ((valuation_eq_one_iff_mem_and_inv_mem₃ _ t0).1 t1).1
  have rt : M.red i M.t = M.R i ⟨M.t, tU⟩ := dif_pos tU
  have nc : ∀ c, algebraMap κ (M.Fb i) c ≠ M.R i ⟨M.t, tU⟩ := fun c o => by
    obtain ⟨c, rfl⟩ := b.ok.2.1 c
    have cU := (gs.1 c.1).2 c.2
    have z : M.R i (⟨M.t, tU⟩ - ⟨_, cU⟩) = 0 := by rw [map_sub, h2 c cU, o, sub_self]
    exact ((((M.V i).valuation_eq_one_iff (⟨M.t, tU⟩ - ⟨_, cU⟩)).2 (gs.2 c.1 c.2)).map (M.R i)).ne_zero z
  have tr : Transcendental κ (M.R i ⟨M.t, tU⟩) := fun al => let ⟨c, hc⟩ := cl _ al; nc c hc
  have m1 := fun u hu => (hM1 p (Qb p) κ L b M u hu).1
  refine ⟨?_, ?_, ?_⟩
  · have cp : CharP κ p := ((hM0 p (Qb p) L).2 κ b).1
    haveI : CharP (M.Fb i) p := charP_of_injective_algebraMap (algebraMap κ (M.Fb i)).injective p
    obtain ⟨u, su⟩ := exists_separating_element₂ fg tx0 ax0
    have ht := adjoin_frobenius_eq_top_of_not_pow p (d3_top (κ := κ) p (u := u)) (s := M.R i ⟨M.t, tU⟩) fun h o => np h (o.trans rt.symm)
    haveI := d3_fd fg tx0 ax0 tr
    obtain ⟨fgL, ⟨xL, txL, axL⟩, -⟩ := M.ff.1
    haveI := d3_fd fgL txL axL tx
    have nd := hND p (Qb p) κ L b M
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ ne => absurd (on j) ne, rt] at nd
    have en : relfinrank (Qb p)⟮(M.t : F)⟯ L = finrank (Qb p)⟮M.t⟯ L := by
      have e := relfinrank_map_map (Qb p)⟮M.t⟯ ⊤ L.val
      rw [relfinrank_top_right, show IntermediateField.map L.val _ = (Qb p)⟮(M.t : F)⟯ from lift_adjoin_simple _ L M.t, show IntermediateField.map L.val ⊤ = L from lift_top _ L] at e
      exact e
    let z := (Module.finBasis κ⟮M.R i ⟨M.t, tU⟩⟯ (M.Fb i)).reindex (finCongr (nd.trans en.symm))
    choose β hβ using fun j => sj (z j)
    have li : LinearIndependent κ⟮M.R i ⟨M.t, tU⟩⟯ fun j => M.R i (β j ^ p) := by simpa only [map_pow, hβ] using linearIndependent_basis_pow_char p ht z
    have no := d3_on gs.1 h2 loc tU tr (fun j => β j ^ p) li
    have lL : LinearIndependent (Qb p)⟮M.t⟯ fun j => ((β j ^ p : M.V i) : L) := Fintype.linearIndependent_iff.2 fun ρ h j => by
      have := no ρ j
      rw [show ∑ j, (ρ j : L) * ((β j ^ p : M.V i) : L) = 0 from h, map_zero, le_zero_iff, map_eq_zero] at this
      exact Subtype.ext this
    have sp := lL.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, en])
    have lm : ∀ w : (Qb p)⟮M.t⟯, ((w : L) : F) ∈ (Qb p)⟮(M.t : F)⟯ := fun w => by
      rw [← lift_adjoin_simple _ L M.t]
      exact (IntermediateField.mem_map _).2 ⟨_, w.2, rfl⟩
    refine ⟨fun j => (β j : L), fun j => (hm _).1 (β j).2, fun a aL => ?_⟩
    obtain ⟨ρ, hρ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp ▸ Submodule.mem_top : (⟨a, aL⟩ : L) ∈ _)
    have hρ' : ∑ j, (ρ j : L) * ((β j ^ p : M.V i) : L) = ⟨a, aL⟩ := hρ
    refine ⟨fun j => ⟨((ρ j : L) : F), lm _⟩, ?_, fun j => ?_⟩
    · have := congrArg (algebraMap L F) hρ'
      rw [map_sum] at this
      exact this.symm
    · have := d3_le hm (no ρ j)
      rw [hρ'] at this
      exact this
  · intro y hy a ha c hc
    obtain ⟨u, hu, rfl⟩ : ∃ u : L, (u = M.t ∨ u = M.t⁻¹) ∧ (u : F) = y := by
      rcases hy with rfl | rfl
      · exact ⟨_, .inl rfl, rfl⟩
      · exact ⟨_, .inr rfl, rfl⟩
    obtain ⟨-, n2⟩ := (m1 u hu ⟨a, ha.1⟩).1 ((mem_chart_iff_mem_integral hO u ⟨a, ha.1⟩).1 ha)
    exact (mem_chart_iff_mem_integral hO u (c • ⟨a, ha.1⟩)).2 ((m1 u hu _).2 ⟨fun j => by rw [on j]; exact (hm _).2 hc, fun P uP => by
      rw [Algebra.smul_def]; exact P.1.mul_mem _ _ (P.2.1 c) (n2 P uP)⟩)
  · intro W P a aL aW
    have l : W.comap (algebraMap L F) ≤ M.V i := fun a o => (hm a).2 (P.1 _ o)
    have m : ∀ a, (M.V i).valuation a < 1 → a ∈ W.comap (algebraMap L F) := fun a o => P.2.1 _ ((valuation_lt_one_iff_abs_lt_one hm a).1 o)
    have hP := fun a (h : a ∈ M.V i) => residueExtendedByZero_mem_imageValuationSubring_iff sj l m h
    have Q1 : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ imageValuationSubring sj l := fun c => by
      obtain ⟨c', rfl⟩ := b.ok.2.1 c
      rw [← h2 c' ((gs.1 _).2 c'.2)]
      exact ⟨⟨_, (gs.1 _).2 c'.2⟩, P.2.2.1 _ ((hO _).1 c'.2), rfl⟩
    obtain ⟨u, hu, uW⟩ : ∃ u : L, (u = M.t ∨ u = M.t⁻¹) ∧ (u : F) ∈ W := (W.mem_or_inv_mem (M.t : F)).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
    have uU : u ∈ M.V i := l uW
    have ty : Transcendental κ (residueExtendedByZero₂ (M.V i) (M.R i) u) := fun al => by
      obtain ⟨c, hc⟩ := cl _ al
      rcases hu with rfl | rfl
      · exact nc c (hc.trans (extendedReduction_of_mem tU))
      · rw [residueExtendedByZero_inv t1, extendedReduction_of_mem tU] at hc
        exact nc c⁻¹ (by rw [map_inv₀, hc, inv_inv])
    haveI := d3_fd fg tx0 ax0 ty
    obtain ⟨s, s1, hs⟩ := d3_den (d3_rel (Algebra.IsAlgebraic.isAlgebraic (residueExtendedByZero₂ (M.V i) (M.R i) ⟨a, aL⟩))) ty (imageValuationSubring sj l) Q1 ((hP u uU).2 uW) ((hP ⟨a, aL⟩ (l aW)).2 aW)
    obtain ⟨σ, σI, σr⟩ := d2 p (Qb p) κ L b M i gi on u hu s fun W' h => (hs W'.1 W'.2.1 h).1
    obtain ⟨ϱ, ϱI, ϱr⟩ := d2 p (Qb p) κ L b M i gi on u hu _ fun W' h => (hs W'.1 W'.2.1 h).2
    have σU : σ ∈ M.V i := ((m1 u hu σ).1 σI).1 i
    have ϱU : ϱ ∈ M.V i := ((m1 u hu ϱ).1 ϱI).1 i
    have s0 : s ≠ 0 := fun o => by simp [o] at s1
    have σR : M.R i ⟨σ, σU⟩ = s := (extendedReduction_of_mem σU).symm.trans σr
    have ϱR : M.R i ⟨ϱ, ϱU⟩ = s * residueExtendedByZero₂ (M.V i) (M.R i) ⟨a, aL⟩ := (extendedReduction_of_mem ϱU).symm.trans ϱr
    have σ1 : (M.V i).valuation σ = 1 := ((M.V i).valuation_eq_one_iff ⟨σ, σU⟩).1 (loc.map_nonunit _ (isUnit_iff_ne_zero.2 (σR ▸ s0)))
    have σ0 : σ ≠ 0 := fun o => by simp [o] at σ1
    have σ0' : (σ : F) ≠ 0 := fun o => σ0 (Subtype.ext o)
    have σW : W.valuation (σ : F) = 1 := by
      obtain ⟨x1, x2⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ _ σ0).1 ((valuation_reduction_eq_one_iff hP σ1).1 (by rw [show residueExtendedByZero₂ (M.V i) (M.R i) σ = s from σr]; exact s1))
      exact (valuation_eq_one_iff_mem_and_inv_mem₃ W σ0').2 ⟨x1, x2⟩
    refine ⟨(ϱ : F) / σ, ⟨u, uW, hu.imp (congrArg Subtype.val) (congrArg Subtype.val), σ, (mem_chart_iff_mem_integral hO u σ).2 σI, σW, by
      rw [div_mul_cancel₀ _ σ0']; exact (mem_chart_iff_mem_integral hO u ϱ).2 ϱI⟩, ?_⟩
    have z : M.R i (⟨⟨a, aL⟩, l aW⟩ * ⟨σ, σU⟩ - ⟨ϱ, ϱU⟩) = 0 := by
      rw [map_sub, map_mul, σR, ϱR, extendedReduction_of_mem (l aW), mul_comm, sub_self]
    have lt := ((M.V i).valuation_lt_one_or_eq_one (⟨⟨a, aL⟩, l aW⟩ * ⟨σ, σU⟩ - ⟨ϱ, ϱU⟩)).resolve_right fun q => ((((M.V i).valuation_eq_one_iff _).2 q).map (M.R i)).ne_zero z
    have lv : v (a * σ - ϱ) < 1 := (valuation_lt_one_iff_abs_lt_one hm _).1 lt
    have vσ : v (σ : F) = 1 := (valuation_eq_one_iff_abs_eq_one hm σ).1 σ1
    have e : a - (ϱ : F) / σ = (a * σ - ϱ) / σ := by field_simp
    rw [e, map_div₀, vσ, div_one]
    exact lv
end ProPGrothendieck.PlaceModelReduction.L.K

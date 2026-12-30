import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartApproximation.FinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ChartGluingRegularity
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem transcendental_of_liesOverGaussPoint_iff (hn : 0 < M.n) {t : F} (hG : ∀ U, LiesOverGaussPoint₂ b t U ↔ ∃ i, M.V i = U) : Transcendental Ω t := by
  intro halg
  obtain ⟨c, rfl⟩ := M.ff.1.2.2 t halg
  have hGs : LiesOverGaussPoint₂ b (algebraMap Ω F c) (M.V ⟨0, hn⟩) := (hG _).2 ⟨_, rfl⟩
  have h0 := hGs.2 0 b.O.zero_mem
  rw [map_zero, sub_zero] at h0
  have hc : c ∈ b.O := (hGs.1 c).1 ((M.V ⟨0, hn⟩).valuation_le_one_iff _ |>.1 h0.le)
  have h1 := hGs.2 c hc
  rw [sub_self, map_zero] at h1
  exact zero_ne_one h1
end M
end ChartGluingRegularity
theorem chartApproximation_of_chart_independence (hND : NoDefect₂) (hM1 : M1) (hM2 : M2) (hV : ChartChangeTransfer) : M3x := by
  intro l _ Ω κ F _ _ _ _ b M
  by_cases hn : M.n = 0
  · refine ⟨0, fun t _ g _ => ⟨0, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.zero_mem _), fun i => absurd i.isLt (by omega)⟩⟩
  have hn' : 0 < M.n := Nat.pos_of_ne_zero hn
  have := ZeroSetFiniteness.residueField_isAlgClosed_of_constants b
  obtain ⟨hBd, m, hm3⟩ := specialFibreConductor_of_noDefect hND hM1 l Ω κ F b M
  refine ⟨m, fun t hG g hg => ?_⟩
  have h : IsFunField Ω F ∧ Transcendental Ω t ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t U ↔ ∃ i, M.V i = U :=
    ⟨M.ff.1, ChartGluingRegularity.transcendental_of_liesOverGaussPoint_iff M hn' hG, M.ff.2.2.1, hG⟩
  have hGd : ∀ w, (ChartGluingRegularity.ChangeChart M t h).Gd w ↔ M.Gd w := fun w => (hV l Ω κ F b M t h w).2.2
  have hBt : ({w : M.SpecialFibrePlace | ¬ M.Gd w} ∩ {w : M.SpecialFibrePlace | M.red w.1 t ∈ w.2.1}).Finite := hBd.subset Set.inter_subset_left
  set B := hBt.toFinset with hBdef
  have hBm : ∀ w ∈ B, ¬ M.Gd w ∧ M.red w.1 t ∈ w.2.1 := fun w hw => hBt.mem_toFinset.1 hw
  obtain ⟨-, m', hm'⟩ := specialFibreConductor_of_noDefect hND hM1 l Ω κ F b (ChartGluingRegularity.ChangeChart M t h)
  obtain ⟨x, hx⟩ := ChartGluingRegularity.glue (ChartGluingRegularity.ChangeChart M t h) hM1 (Or.inl rfl) g m' B (fun w hw => by
    have hwt := (hBm w hw).2
    obtain ⟨f, hfI, hfw, a, haI, hra⟩ := ChartGluingRegularity.exists_unit_multiplier_red_eq_mul M hM1 hM2 hV h hm3 hg hwt
    refine ⟨hwt, ZeroSetFiniteness.ch_eq_t_of_red_mem (ChartGluingRegularity.ChangeChart M t h) hwt, (hg w hwt).1, f, hfI, ?_, a, haI, hra⟩
    obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex (M.rd w.1).1 w.2 ((w.2.1.valuation_le_one_iff _).1 hfw.le)
    refine ⟨c, fun hc0 => ?_, hc⟩
    rw [hc0] at hc
    unfold Val PadicSections.V.IsValueAtPlace at hc
    rw [map_zero, sub_zero] at hc
    change w.2.1.valuation (M.red w.1 f) < 1 at hc
    rw [hfw] at hc; exact lt_irrefl _ hc)
  obtain ⟨y, hyI, hry⟩ := hm' t (Or.inl rfl) (fun i => g i - ZeroSetFiniteness.rh (ChartGluingRegularity.ChangeChart M t h) hM1 (Or.inl rfl) i x) (by
    intro w hwt
    refine ⟨sub_mem (hg w hwt).1 (ZeroSetFiniteness.rh_mem_of_red_mem (ChartGluingRegularity.ChangeChart M t h) hM1 (Or.inl rfl) w hwt x), fun hb => ?_⟩
    have hb' : ¬ M.Gd w := fun h' => hb ((hGd w).2 h')
    have hwB : w ∈ B := hBt.mem_toFinset.2 ⟨hb', hwt⟩
    have := ZeroSetFiniteness.vanishesToOrder_neg₂ (hx w hwB)
    rwa [neg_sub] at this)
  refine ⟨x.1 + y, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.add_mem _ x.2 ((IntegralClosureSubalgebra.mem_It_iff_mem_I).1 hyI)), fun i => ?_⟩
  have hxV : x.1 ∈ M.V i := ZeroSetFiniteness.itV (ChartGluingRegularity.ChangeChart M t h) hM1 (Or.inl rfl) x.2 i
  have hyV : y ∈ M.V i := ZeroSetFiniteness.itV (ChartGluingRegularity.ChangeChart M t h) hM1 (Or.inl rfl) hyI i
  rw [ZeroSetFiniteness.red_add M hxV hyV]
  have := hry i
  change M.red i y = g i - M.red i x.1 at this
  rw [this]; ring
end PadicSections.G.LocalCurveModels

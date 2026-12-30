import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussModel_reduction_of_mem (M : GaussModel b F) (i : Fin M.n) {a : F} (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := by
  simp [GaussModel.red, h]

theorem valuation_t_eq_one (M : GaussModel b F) (i : Fin M.n) : (M.V i).valuation M.t = 1 := by
  have h := ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).2 0 (b.O.zero_mem)
  simpa using h

theorem gaussModel_parameter_mem (M : GaussModel b F) (i : Fin M.n) : M.t ∈ M.V i :=
  (ValuationSubring.valuation_le_one_iff _ _).1 (valuation_t_eq_one M i).le

theorem red_t_ne_algebraMap (M : GaussModel b F) (i : Fin M.n) (β : κ) : M.red i M.t ≠ algebraMap κ (M.Fb i) β := by
  obtain ⟨c, rfl⟩ := b.ok.2.1 β
  have hg := ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).2 c.1 c.2
  have hc : algebraMap Ω F c.1 ∈ M.V i := ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c.1 |>.2 c.2
  have hm : M.t - algebraMap Ω F c.1 ∈ M.V i := (M.V i).sub_mem (gaussModel_parameter_mem M i) hc
  have hu : IsUnit (⟨M.t - algebraMap Ω F c.1, hm⟩ : M.V i) := by
    exact ((M.V i).valuation_eq_one_iff _).2 (by simpa using hg)
  have hR := (M.rd i).2.1
  have hne : M.R i ⟨M.t - algebraMap Ω F c.1, hm⟩ ≠ 0 := (hu.map (M.R i)).ne_zero
  intro heq
  apply hne
  have e1 : (⟨M.t - algebraMap Ω F c.1, hm⟩ : M.V i) = ⟨M.t, gaussModel_parameter_mem M i⟩ - ⟨algebraMap Ω F c.1, hc⟩ := rfl
  rw [e1, map_sub, (M.rd i).2.2.2 c hc, ← gaussModel_reduction_of_mem M i (gaussModel_parameter_mem M i), heq, sub_self]

theorem LtL_A_sig (M : GaussModel b F) (P : ∀ i, HPlace κ (M.Fb i) → Prop) (h : ∀ i, {W | P i W}.Finite) :
    {w : M.SpecialFibrePlace | P w.1 w.2}.Finite := by
  have e : {w : M.SpecialFibrePlace | P w.1 w.2} ⊆ ⋃ i, Sigma.mk i '' {W | P i W} := by
    rintro ⟨i, W⟩ hw; exact Set.mem_iUnion.2 ⟨i, W, hw, rfl⟩
  exact (Set.finite_iUnion fun i => (h i).image _).subset e

theorem LtL_A_fib (M : GaussModel b F) (i : Fin M.n) (β : κ) : {W : HPlace κ (M.Fb i) | Val W (M.red i M.t) β}.Finite := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hf : M.red i M.t - algebraMap κ (M.Fb i) β ≠ 0 := sub_ne_zero.2 (red_t_ne_algebraMap M i β)
  exact PadicSections.G.PlaceZerosFinite.zeros_finite (M.rd i).1 hf

theorem LtL_A_pol (M : GaussModel b F) (i : Fin M.n) : {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}.Finite := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hf : M.red i M.t ≠ 0 := by simpa using red_t_ne_algebraMap M i 0
  refine (PadicSections.G.PlaceZerosFinite.zeros_finite (M.rd i).1 (inv_ne_zero hf)).subset ?_
  intro W hW
  have h1 : 1 < W.1.valuation (M.red i M.t) := lt_of_not_ge fun h => hW ((W.1.valuation_le_one_iff _).1 h)
  show W.1.valuation (M.red i M.t)⁻¹ < 1
  rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1

theorem exists_value_at_place {L : Type} [Field L] [Algebra κ L] [IsAlgClosed κ] (hL : IsFunField κ L) (W : HPlace κ L) {f : L}
    (hf : f ∈ W.1) : ∃ c, Val W f c :=
  PadicSections.V.exists_value_of_deg_eq_one W ((PadicSections.V.CBaseT_base κ L hL).2.2.2.2.2.1 W) ((W.1.valuation_le_one_iff _).2 hf)

theorem value_at_place_unique₃ {L : Type} [Field L] [Algebra κ L] (W : HPlace κ L) {f : L} {c c' : κ}
    (h : Val W f c) (h' : Val W f c') : c = c' := by
  by_contra hne
  have hc : W.1.valuation (algebraMap κ L (c' - c)) = 1 := PadicSections.V.place_valuation_nonzero_const W (sub_ne_zero.2 (Ne.symm hne))
  have e : algebraMap κ L (c' - c) = (f - algebraMap κ L c) - (f - algebraMap κ L c') := by rw [map_sub]; ring
  have hlt : W.1.valuation (algebraMap κ L (c' - c)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [hc] at hlt; exact lt_irrefl _ hlt
end D
end PadicSections.G.LocalCurveModels

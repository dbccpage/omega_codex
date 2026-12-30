import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.QuotientCardinality

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt MumfordTateTateForms.LU
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
variable {π : c.Pt p} {ι : ExponentialSizeIndexSets c.b}
theorem Cx.Pt.red (π : c.Pt p) (j) : MumfordTateTateForms.LU.Red (π.o.k j) (π.r j) _ (π.o.π j) := ⟨(π.o.fin j).1, (π.o.fin j).2.1, mem_closure_unitBall_iff _, π.o.surj j, π.o.ker j⟩
theorem Cx.Pt.nearlyInvertible_small_prime_pow {m : ℕ → ℕ} (h : Lil c.b (m ·) (π.r ·)) : π.w.S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun j => (p : π.o.O j) ^ m j • 1 :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, squeeze_zero (fun j => div_nonneg (sub_nonneg.2 (π.w.S.rk_le _).1) (ι.pos j).le) (fun j => by
    have := le_log_card_range_pow_smul_div_log_card (m := m j) (π.red j) (ι.ι j)
    rw [← π.w.rk] at this
    rw [div_le_iff₀ (ι.pos j)]; linarith) h⟩
theorem Cx.Pt.littleO_div (π : c.Pt p) : Lil c.b (fun j => (π.r j / c.τ j : ℕ)) (π.r ·) :=
  squeeze_zero (fun _ => by positivity) (fun j => by
    rw [div_le_iff₀ (Nat.cast_pos.2 (π.o.fin j).2.1), Pi.inv_apply, inv_mul_eq_div]; exact Nat.cast_div_le)
    (tendsto_natCast_atTop_atTop.comp c.τ_top).inv_tendsto_atTop
theorem admissibility_holds₂ (Λ : π.Loc) (e) : JetsTransferToDiscPoint Λ e := fun ι ν Ψ u z z' μ v v' t q h => by
  obtain ⟨-, i, m⟩ := c.bk.into Ψ u z v
  have L := moduleSystemLawsStatement_holds _ _ _ π.w.S
  have D := gradingProjectionStatement_holds π.w.D
  have Q := π.nearlyInvertible_small_prime_pow (ι := (Λ.I ι).mul μ) π.littleO_div
  have a := D.into _ _ _ _ _ (i.sp (.of_forall fun _ => le_rfl))
  rw [← L.rename_one₂ 1 (.of_forall fun _ => rfl) (π.w.D.red u), ← L.op_one (π.w.S.ren 1 _)] at a
  have a' := UltrafilterModuleSystem.Into.conj 1 1 UltrafilterModuleSystem.AsymptoticMatrixCondition.one q a
  rw [L.rename_one₂ 1 (.of_forall fun _ => rfl), ← L.op_one (π.w.S.op t _), ← (L.op_smul _ _ Q).2] at a'
  refine (v'.2 μ _).1 ⟨into_cancel Q (a'.sp (𝒱' := RenamingMatrixPairSets.sp _) (.of_forall fun _ => le_rfl)) (h.mono fun j h s o => ?_), le_of_eq ?_⟩
  · obtain ⟨s', x, s'', y, w⟩ := h s o
    choose y₁ y₂ using y
    have o₁ : s.1 = 1 := o.1
    have x' : ((1 : GG Name), s'.2) ∈ (Ψ.ev (G := CoverAuxTypeFamily) ι e).sp j := Submodule.span_mono (by intro θ a; exact And.intro rfl (And.right a)) x
    refine Submodule.subset_span ⟨(1, s''), ⟨1, fun a b => ⟨s'.2 a b, y₁ a b⟩, x', Prod.ext rfl ?_⟩, Prod.ext (by simp [o₁]) ?_⟩
    · ext a b; exact (y₂ a b).trans (π.o.ρ_eq j ⟨s'.2 a b, y₁ a b⟩).symm
    · exact (Matrix.mul_one _).trans (w.trans ((Matrix.smul_mul _ _ _).trans (congrArg _ (Matrix.one_mul _))).symm)
  · rw [Fil.mean, Fil.mean, (L.law (ν := ι) t 1 1 0 1 _).1 q, ((D.lip _).2.1 z).2, m]
theorem local_values_small_powers : JetTransferStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e Λ => admissibility_holds₂ Λ e

end TranscendenceDegreeOne.E

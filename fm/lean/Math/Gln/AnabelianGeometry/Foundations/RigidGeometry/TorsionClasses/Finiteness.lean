import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.RadiusOneStatement
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem primePowerTorsionFinite_of_picTorsionFinite (hFin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) : PrimePowerTorsionFinite := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X n
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hc0 : CharZero Ω := b.j.charZero
  have hF : IsFunField Ω F := M.ff.1
  have hl0 : ((l ^ n : ℕ) : Ω) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hfin : Finite (Pic0Tors Ω F (l ^ n)) :=
    hFin Ω F (Or.inl hc0) hF (l ^ n) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)) hl0
  have hdeg1 : ∀ V : HPlace Ω F, V.deg = 1 := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1
  let ι0 : PicardZero Ω F →+ Pic Ω F := QuotientAddGroup.map _ _ (DegreeZeroDivisors Ω F).subtype (fun x hx => hx)
  have hι0 : Function.Injective ι0 := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with
    | H d =>
      have h1 : (d : HDiv Ω F) ∈ Prin Ω F := (QuotientAddGroup.eq_zero_iff _).1 hx
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 h1)
  have hrange : M.SameDiscClasses ≤ ι0.range := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨Q, Q', w, -, -, -, rfl⟩
    have hd : (Finsupp.single Q 1 - Finsupp.single Q' 1 : HDiv Ω F) ∈ DegreeZeroDivisors Ω F := by
      show HDiv.deg _ = 0
      rw [divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hdeg1, hdeg1, sub_self]
    exact ⟨QuotientAddGroup.mk ⟨_, hd⟩, rfl⟩
  have hpre : ∀ x : {x : M.SameDiscClasses | l ^ n • x = 0}, ∃ x0 : Pic0Tors Ω F (l ^ n), ι0 x0.1 = x.1.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨x0, hx0⟩ := hrange x.2
    refine ⟨⟨x0, ?_⟩, hx0⟩
    show (l ^ n) • x0 = 0
    apply hι0
    rw [map_nsmul, hx0, map_zero]
    have := congrArg Subtype.val (show l ^ n • x = 0 from hx)
    simpa using this
  choose g hg using hpre
  have hginj : Function.Injective g := by
    intro a a' h
    have : a.1.1 = a'.1.1 := by rw [← hg a, ← hg a', h]
    exact Subtype.ext (Subtype.ext this)
  exact Set.finite_coe_iff.1 (Finite.of_injective g hginj)

end PadicSections.G.LocalCurveModels

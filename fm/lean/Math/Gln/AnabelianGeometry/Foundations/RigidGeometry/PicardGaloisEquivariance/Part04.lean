import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DensityStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem single_sub_single_mem_Div0 {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (hF : IsFunField Ω F)
    (Q Q' : HPlace Ω F) : Finsupp.single Q 1 - Finsupp.single Q' 1 ∈ DegreeZeroDivisors Ω F := by
  have hdeg := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1
  show degHom Ω F _ = 0
  rw [map_sub]
  show HDiv.deg _ - HDiv.deg _ = 0
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg Q, hdeg Q']
  simp

theorem picClassIsSystemLevel_of_picDivisible (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite) : PicClassIsSystemLevel := by
  intro l _ Ω κ F _ _ _ _ b M hA hFF x hx N
  have hl : l.Prime := Fact.out
  have hchar : CharZero Ω := RingHom.charZero b.j
  let ι0 : PicardZero Ω F →+ Pic Ω F := QuotientAddGroup.map ((Prin Ω F).addSubgroupOf (DegreeZeroDivisors Ω F)) (Prin Ω F)
    (DegreeZeroDivisors Ω F).subtype (fun _ hx => AddSubgroup.mem_addSubgroupOf.1 hx)
  have hrange : M.SameDiscClasses ≤ ι0.range := by
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨Q, Q', w, -, -, -, rfl⟩
    exact ⟨QuotientAddGroup.mk ⟨_, single_sub_single_mem_Div0 hFF Q Q'⟩, rfl⟩
  obtain ⟨x0, rfl⟩ := hrange hx
  have hdiv : ∀ v : PicardZero Ω F, ∃ v', l • v' = v := fun v =>
    hDiv Ω F (Or.inl hchar) hFF l hl.one_lt.le (Nat.cast_ne_zero.2 hl.ne_zero) v
  let d : ℕ → PicardZero Ω F := fun i => Nat.rec x0 (fun _ v => (hdiv v).choose) i
  have hd : ∀ i, l • d (i + 1) = d i := fun i => (hdiv (d i)).choose_spec
  have hdN : ∀ i, l ^ i • d i = d 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, hd, ih]
  refine ⟨fun i => ι0 (l ^ N • d i), AddMonoidHom.mem_ker.mpr (funext fun i => ?_), ?_⟩
  · have h0 : l • ι0 (l ^ N • d (i + 1)) - ι0 (l ^ N • d i) = 0 := by
      rw [← map_nsmul, ← map_sub, smul_comm, hd, sub_self, map_zero]
    simpa [LinearMap.funLeft] using h0
  · show ι0 (l ^ N • d N) = ι0 x0
    rw [hdN]
    rfl
end PadicSections.G.LocalCurveModels

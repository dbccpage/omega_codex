import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.PencilDimension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IdentitySpecialization
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem RationalPointSpecialization.mem2 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (V W : C.CurvePlace₂) : C.pnt V - C.pnt W ∈ B.DegreeZeroDivisors Ω C.F := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.2.1
  show B.degHom Ω C.F (C.pnt V - C.pnt W) = 0
  rw [map_sub]
  show B.HDiv.deg (C.pnt V) - B.HDiv.deg (C.pnt W) = 0
  unfold Cv.pnt B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg1, hdeg1]
  simp

theorem RationalPointSpecialization.spec {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hk : k0 K k Ω ≤ L)
    {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P) {D : C.Dv} (hD : ∀ W ∈ D.support, C.IsRationalPointOver L W) (y : C.CurvePlace₂) :
    C.ℓ (C.pnt P + D) ≤ C.ℓ (C.pnt y + D) := by
  obtain ⟨s, hag, hrp⟩ := ((placeDivisorEleventhStatement_of jR_holds) p K k Ω hp hU C hC L P hk hP).1 (BaseSpecialization.sp0 Ω) y
    (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hsL : s.IsSpecializationOver L := fun c hc => hag c hc c (BaseSpecialization.identitySpecialization_to_self c)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hsk
  have hPy := hrp u rd rp hRj
  have hfix : ∀ W ∈ D.support, rp W = id W := fun W hW =>
    (JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hsk hRj).2.1 L W hsL hL (hD W hW)
  have hmap : Finsupp.mapDomain rp (C.pnt P + D) = C.pnt y + D := by
    rw [Finsupp.mapDomain_add]
    unfold Cv.pnt
    rw [Finsupp.mapDomain_single, hPy, Finsupp.mapDomain_congr hfix, Finsupp.mapDomain_id]
  have := (JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hsk hRj).2.1 (C.pnt P + D)
  rwa [hmap] at this

theorem RationalPointSpecialization.ptL {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : C.CurvePlace₂}
    (hfl : C.fl (C.pnt a - C.pnt C.inf) ≤ L) : C.IsRationalPointOver L a := by
  have hPc := JacobianConstruction.pc p K k Ω hp hU C hC L a hL
  refine hPc.1.1 (fun σ hσ => ?_)
  have hX := RationalPointSpecialization.mem2 hp hU hC a C.inf
  have hJ5 := JacobianConstruction.j5 p K k Ω hp hU C hC L _ _ hX hX
  have h4 := (hJ5.2.2.2.1 σ).2 (fun c hc => hσ c (hfl hc))
  have hPtbot : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hbot : ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := by
    intro c hc
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
    exact σ.commutes r
  have hinf : C.gp σ C.inf = C.inf :=
    ((JacobianConstruction.ac p K k Ω hp hU C hC).2.2 σ).2.2 ⊥ C.inf hPtbot hbot
  have hgs : C.gs σ (C.pnt a - C.pnt C.inf) = C.pnt (C.gp σ a) - C.pnt C.inf := by
    show B.HDiv.push (C.lift σ) (Finsupp.single a 1 - Finsupp.single C.inf 1) = _
    rw [map_sub]
    simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    conv_rhs => rw [← hinf]
    rfl
  rw [hgs] at h4
  have e : C.pnt (C.gp σ a) - C.pnt C.inf - (C.pnt a - C.pnt C.inf) = C.pnt (C.gp σ a) - C.pnt a := by
    abel
  rw [e] at h4
  exact (gn_holds₃ p K k Ω hp hU C hC).2.2.1 _ _ h4

end PadicSections.G.Mv

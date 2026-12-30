import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.DivisorDegreeMapDomain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem ph_algHom_id_self {k E : Type} [Field k] [Field E] [Algebra k E] (D : B.HDiv k E) :
    ZarhinThetaJacobians.IsDivisorPushforward (AlgHom.id k E) D D := by
  intro V
  have h : ∀ W : B.HPlace k E, (W.1.comap (AlgHom.id k E).toRingHom = V.1) ↔ W = V := by
    intro W
    have : W.1.comap (AlgHom.id k E).toRingHom = W.1 := by
      ext x; simp [ValuationSubring.mem_comap]
    rw [this]; exact Subtype.ext_iff.symm
  simp only [h]
  rw [Finsupp.sum_ite_eq']
  split_ifs with hV
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hV)

theorem deg_mapDomain_of_deg_one {k Ω Fk CF : Type} [Field k] [Field Ω] [Field Fk] [Field CF] [Algebra k Fk] [Algebra Ω CF]
    (e : B.HPlace k Fk → B.HPlace Ω CF) (h1 : ∀ V : B.HPlace k Fk, V.deg = 1)
    (h2 : ∀ V : B.HPlace Ω CF, V.deg = 1) (D : B.HDiv k Fk) :
    B.HDiv.deg (Finsupp.mapDomain e D) = B.HDiv.deg D := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [h1, h2]

theorem cR1_of (hBase : PadicSections.V.CurveBasicProperties.{0}) (hHw : FunctionFieldRiemannHurwitz) (hGnB : GnB) (hMdE : MdE) (hJac : Jac)
    (hEx2 : CurveMapExistence) (hTp : JacobianGaloisActionStatementB) (hCg : ZarhinThetaJacobians.CorrespondenceKeepsDegreeZero) : PadicSections.G.CorrespondenceStatement.CorrespondenceGivesMap := by
  intro p k Ω _ _ _ hp hU F F' _ _ _ _ M M' hM hM' T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT' E _ _ hE a b
  have hk : IsAlgClosed k := by have := hU.2.1; exact IsAlgClosure.isAlgClosed k
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨⟨gE, hgE⟩, -, -, -, -, hdE, -⟩ := hBase k E hE
  have hgF := hGnB p k Ω hp hU F M hM
  have hHwF := hHw k F E hk hM.1 hE a M.C.g gE hgF hgE hM.2.1.1.2.2.1
  have h1E : 1 ≤ gE := by
    have h0 : (0 : ℤ) ≤ ((@Field.finSepDegree F E _ _ a.toRingHom.toAlgebra : ℕ) : ℤ) * ((M.C.g : ℤ) - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (by have := hM.2.1.1.2.2.1; omega)
    omega
  obtain ⟨ME, hME⟩ := hMdE p k Ω hp hU E hE gE hgE h1E
  obtain ⟨TE, ⟨ΦE, dE, ηE, iE, hJE⟩, hTE⟩ := hJac p k k Ω hp hU ME.C hME.2.1
  obtain ⟨Ja, -, hMpa, hPua, -, -⟩ := hEx2 p k Ω hp hU M.C ME.C hM.2.1.1 hME.2.1.1 M.C.g ME.C.g F E
    hM.1 hME.1 M.j M.e ME.j ME.e hM.2.2 hME.2.2 a
  obtain ⟨Jb, -, hMpb, -, hPhb, -⟩ := hEx2 p k Ω hp hU M'.C ME.C hM'.2.1.1 hME.2.1.1 M'.C.g ME.C.g F' E
    hM'.1 hME.1 M'.j M'.e ME.j ME.e hM'.2.2 hME.2.2 b
  obtain ⟨pua, hpuaH, -, -, hpua, -, -⟩ := hTp p k k Ω hp hU M.C hM.2.1.1 ME.C hME.2.1.1
    T Φ d η i hJ TE ΦE dE ηE iE hJE hT hTE Ja hMpa
  obtain ⟨-, -, phb, hphbH, -, hphb, -⟩ := hTp p k k Ω hp hU M'.C hM'.2.1.1 ME.C hME.2.1.1
    T' Φ' d' η' i' hJ' TE ΦE dE ηE iE hJE hT' hTE Jb hMpb
  have hwH := (PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds p k k Ω hp hU M.C.g ME.C.g M'.C.g T TE T' hT hTE hT').2.1 pua hpuaH phb hphbH
  refine ⟨phb.comp pua, hwH, ?_⟩
  intro D D₁ D'' X hPu hPh hX
  have hdF := (hBase k F hM.1).2.2.2.2.2.1
  have hdF' := (hBase k F' hM'.1).2.2.2.2.2.1
  have hdC := (hBase Ω M.C.F hM.2.1.1.1).2.2.2.2.2.1
  have hdC' := (hBase Ω M'.C.F hM'.2.1.1.1).2.2.2.2.2.1
  have hdCE := (hBase Ω ME.C.F hME.2.1.1.1).2.2.2.2.2.1
  have hD0 : B.HDiv.deg D = 0 := by
    have : (i X : M.C.Dv) ∈ B.DegreeZeroDivisors Ω M.C.F := (i X).2
    rw [hX] at this
    have h := (deg_mapDomain_of_deg_one M.e hdF hdC D).symm
    rw [h]; exact this
  have hD₁ : B.HDiv.deg D₁ = 0 := hCg k F E E hM.1 hE hE a (AlgHom.id k E) D D₁ D₁ hPu (ph_algHom_id_self D₁) hD0
  have hD'' : B.HDiv.deg D'' = 0 := hCg k F E F' hM.1 hE hM'.1 a b D D₁ D'' hPu hPh hD0
  have hm1 : ME.md D₁ ∈ B.DegreeZeroDivisors Ω ME.C.F := by
    show B.HDiv.deg (Finsupp.mapDomain ME.e D₁) = 0
    rw [deg_mapDomain_of_deg_one ME.e hdE hdCE D₁]; exact hD₁
  have hm2 : M'.md D'' ∈ B.DegreeZeroDivisors Ω M'.C.F := by
    show B.HDiv.deg (Finsupp.mapDomain M'.e D'') = 0
    rw [deg_mapDomain_of_deg_one M'.e hdF' hdC' D'']; exact hD''
  set X₁ : TE.M := iE.symm ⟨ME.md D₁, hm1⟩ with hX₁
  set X' : T'.M := i'.symm ⟨M'.md D'', hm2⟩ with hX'
  have e1 : (iE X₁ : ME.C.Dv) = ME.md D₁ := by rw [hX₁, AddEquiv.apply_symm_apply]
  have e2 : (i' X' : M'.C.Dv) = M'.md D'' := by rw [hX', AddEquiv.apply_symm_apply]
  refine ⟨X', e2, ?_⟩
  have s1 : pua (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl TE X₁ := by
    apply hpua X X₁
    rw [hX, e1]; exact hPua D D₁ hPu
  have s2 : phb (ZarhinThetaJacobians.cl TE X₁) = ZarhinThetaJacobians.cl T' X' := by
    apply hphb X' X₁
    rw [e1, e2]; exact hPhb D₁ D'' hPh
  rw [AddMonoidHom.comp_apply, s1, s2]

end PadicSections.G.DivisorDegreeMapDomain

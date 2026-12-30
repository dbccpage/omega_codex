import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PicardTorsion

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B PadicSections.G.ThetaVarieties

theorem PrincipalDivisorModelDescent.principal_of_model_principal {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hUm : IsUniversalDomain p k k Ω)
    {Fk : Type} [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk) (hM : M.ok) (D : HDiv k Fk)
    (hD : M.md D ∈ Prin Ω M.C.F) : D ∈ Prin k Fk := by
  haveI : IsAlgClosed k := hUm.2.1.isAlgClosed
  haveI : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨hF, hC, hLk⟩ := hM
  obtain ⟨-, hUk, hDk, -, -, hdk1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base k Fk hF
  obtain ⟨-, -, -, -, -, hdΩ1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base Ω M.C.F hC.1.1
  have hDPk := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ k Fk hF
  have hDPΩ := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ Ω M.C.F hC.1.1
  obtain ⟨-, -, -, -, -, -, hL7⟩ := hLk
  have hd : HDiv.deg D = 0 := by
    rw [← ZarhinThetaJacobians.divisor_deg_mapDomain₂ hdk1 hdΩ1 M.e D]; exact hDPΩ _ hD
  exact ZarhinThetaJacobians.principal_of_mapDomain_principal M.j M.e hL7 hUk hDk hdk1 hDPk D hd hD

theorem PrincipalDivisorModelDescent.b2 : B2 := fun _p _k _Ω _ _ _ _hp hUm _Fk _ _ M hM D hD => PrincipalDivisorModelDescent.principal_of_model_principal hUm M hM D hD

end PadicSections.G.Mv

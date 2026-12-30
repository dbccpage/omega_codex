import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.HeckeSystems
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Rep
open Polynomial
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']

namespace Whole
variable (θ : Whole D Λ) (f : Λ →+* Λ') [IsLocalHom f]

end Whole

end ArtinSoluble.L.Rep

namespace ArtinSoluble.L.Model
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic}

theorem euler_branch (b) {w} (n : w ∉ M.setting.pR) {φ : M.setting.GK} (hφ : w.IsFrob M.setting.K φ) : (M.lims hF).forms.Euler (br M.setting b) w
    (((M.Y.H w).map (algebraMap _ _)).comp (.C (M.setting.branch M.Y.𝕋W b φ).1 * .X)) := by
  obtain ⟨-, lev, -, -, H⟩ := M.exists_family.choose_spec
  rw [← H]
  exact (M.lims hF).euler (isFix_branchCharacter _ b) (n ∘ .inl) (fun x hx v m => M.family.euler x hx v fun k =>
    (System.disjoint_prime M.setting.isGoodModulus_basePlaces.stable n).notMem_of_mem_right m (lev.subset k))
    (br_unramifiedOutside M.setting b ∅ w id) hφ fun x _ => Rep.point_branch x b φ

@[simps] def whole (hV : V.Laws) (t b : Bool) : Rep.Whole M.setting M.Y.𝕋W where
  Θ S := M.theta hF V b S.S t
  H w := (M.Y.H w).map (algebraMap _ _)
  b := b
  H_smul w _ g h := by rw [M.H_smul w g h]
  coeff_zero w n := by simpa using (M.euler_branch hF false n (M.setting.isFrob_someFrob _ le_rfl w)).coeff_zero
  norm S T h k w n e φ hφ := by
    rw [Edge.coe_univ, Polynomial.aeval_algebraMap_apply]
    exact (M.hasΘ hF hV b (k.trans h)).norm hV n e hφ (M.hasΘ hF hV b k) (M.euler_branch hF b (fun m => n (k m)) hφ) h t

end ArtinSoluble.L.Model

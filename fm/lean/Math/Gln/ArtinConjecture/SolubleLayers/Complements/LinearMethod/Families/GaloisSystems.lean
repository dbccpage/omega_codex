import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.SelmerDeterminants
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.GaloisSystemExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L
open Fam

namespace Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} (hV : Input M.setting V V₁) (std : V₁.IsStd)

include hV std

theorem galSys (b : Bool) {A : Type} [CommRing A] [CA.IsCNL A] [PComplete J.p A] (j : M.Y.𝕋W →+* A) [IsLocalHom j]
    (a : Iwasawa M.Y.O M.S.W →+* A) [IsLocalHom a] (e : ∀ t, j (algebraMap _ _ t) = a (M.Y.axis t)) (W : MatRep M.setting.GK (ZMod J.p) A)
    (zero : ∀ (g : M.S.GK) i j, M.S.act g j ≠ i → W g i j = 0) (corner : ∀ g : M.S.GK, M.S.act g 0 = 0 → W g 0 0 = a (M.Y.ind g 0 0)) :
    Nonempty (GalSys M.setting W b fun T _ t => Edge.spec _ j (M.theta hF V b T t)) :=
  nonempty_galSys (D := M.setting) hV.laws₁ std (j.comp M.cst) ((Units.map a.toMonoidHom).comp M.psi) _ (fun _ _ h => M.truth hF hV b h j a e) zero
    fun g => (corner ⟨g.1, g.2.1⟩ (by rw [R.Setting.act, mul_zero, add_zero]; exact g.2.2)).trans (congrArg a (M.exists_psi.choose_spec.2 g).symm)

theorem galSys_cut {X : R.Slice M.setting.toR} (C : Cut M.Y X) (b : Bool) :
    Nonempty (GalSys M.setting X.V b fun T _ t => Edge.spec _ ((Ideal.Quotient.mk X.𝔓).comp C.f) (M.theta hF V b T t)) :=
  M.galSys hF hV std b ((Ideal.Quotient.mk X.𝔓).comp C.f) C.a C.a_axis X.V (fun _ _ _ h => (congrArg X.axis₀ (if_neg h.symm)).trans (RingHom.map_zero _)) fun g h => by
    rw [show M.Y.ind g 0 0 = algebraMap M.Y.O _ (M.Y.ψ 0 g) * Iwasawa.of M.Y.O (M.S.ξ 0 g) from if_pos h.symm, RingHom.map_mul,
      C.a_ψ 0 g (M.S.K_le_kF g.2) h, one_mul, C.a_of]
    exact congrArg X.axis₀ (if_pos h.symm)

theorem isGalois_cut {X : R.Slice M.setting.toR} (C : Cut M.Y X) (b : Bool) :
    Fam.IsGalois M.setting X.V b fun T _ t => Edge.spec _ ((Ideal.Quotient.mk X.𝔓).comp C.f) (M.theta hF V b T t) :=
  (M.galSys_cut hF hV std C b).some.isGalois

end Model
end ArtinSoluble.L

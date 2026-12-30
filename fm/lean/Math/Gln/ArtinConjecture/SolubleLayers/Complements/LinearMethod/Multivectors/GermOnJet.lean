import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.PatchedLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.TransportedSheet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.SheetExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L
open Polynomial Multivectors
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) {Λ R A : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete J.p Λ]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl J.p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[J.p]) A]
  [FiniteDimensional (Ultra ℂ_[J.p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[J.p] A] [IsScalarTower ℂ_[J.p] (Ultra ℂ_[J.p]) A]
  [NormedAlgebra (PadicAlgCl J.p) (Ultra ℂ_[J.p])] [IsScalarTower (PadicAlgCl J.p) ℂ_[J.p] (Ultra ℂ_[J.p])] [IsScalarTower (PadicAlgCl J.p) (Ultra ℂ_[J.p]) A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl J.p) R] [NormedAlgebra ℂ_[J.p] R] [IsScalarTower (PadicAlgCl J.p) ℂ_[J.p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[J.p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[J.p] R A]
  [Module.Free R A]

set_option maxHeartbeats 1600000 in
theorem Model.exists_onJet (hF : Main.FamilyTheorems) (𝔰 : Fam.Source M.setting.B) {g : G.fam.TT →+* R} (hg : Germ.IsGerm G.fam g)
    (f : M.Y.𝕋W →+* Λ) [IsLocalHom f] {κ : Λ →+* A} (point : IsPoint κ) (inj : Function.Injective κ)
    (comp : ∀ t, κ (f (algebraMap M.Y.𝕋 _ t)) = algebraMap R A (g (M.e t))) (lin : ∀ w, κ (f (M.cst w)) = algebraMap _ A w.1)
    (α : M.setting.B.PrimesAboveP M.setting.K → Fin M.setting.basic.N → Rˣ)
    (euler : ∀ v : M.setting.B.PrimesAboveP M.setting.K, ∀ w : RamanujanSelberg.Pl G.D.K, ((toAbsoluteGalois J.p v.emb)⁻¹ • M.setting.B.v₀).ideal.under _ = w.asIdeal →
      Germ.EulerAt G.fam g w (∏ i, (1 - C (α v i).1 * X)))
    (generic : ∀ v : M.setting.B.PrimesAboveP M.setting.K, Multivectors.Generic fun i => Par.unr v.K (α v i)) :
    ∃ 𝔏 η, Nonempty (OnJet (Ultra ℂ_[J.p]) (𝔰.values _) 𝔏 (M.lims hF).forms f κ η) ∧
      ∀ v i u, (η v i u).1 = algebraMap R A (Par.unr _ (α v i) u).1 := by
  obtain ⟨i, hi⟩ := Fam.Tr.exists_ultralimitRing_equiv c
  have cst := (M.moved.cst i (Main.LayerFamilies.CompletedScalarExtension.cst G) fun _ m w => (Main.LayerFamilies.CompletedScalarExtension.pt_cst M.fake m _).trans (hi w)).2 M.cst M.exists_cst.choose_spec.2
  have key {T U : Type} [CommRing T] [CommRing U] (e : T ≃+* U) (x : T →+* A) : ∃ y : U →+* A, ∀ t, y (e t) = x t := ⟨x.comp e.symm.toRingHom, by simp⟩
  obtain ⟨y, hy⟩ := key M.eW (κ.comp f)
  have := (Germ.chart G hF).exists_sheet (B := M.setting.B) (L := M.setting.K) hF (Germ.seed_origin G hF) M.base M.fits.K M.fake hg y
    (M.e.surjective.forall.2 fun t => (congrArg y (M.extendedEquiv_algebraMap t)).symm.trans ((hy _).trans (comp t))) hi
    (fun w => (congrArg y (cst w)).symm.trans ((hy _).trans (lin w))) (α := α) fun v => euler v _ rfl
  obtain ⟨_, _, _, _, X, P, ι, q, fin, e, ov, h⟩ := this
  have := M.X.isLocalRing
  exact h.moved 𝔰 M.setting.κ_pos M.moved
    (Main.LayerFamilies.model_polarised hF Fam.Partner.moreF M.toMain M.S.c_mem_F M.S.c_notMem_E (M.S.N_le_K M.S.c_sq) M.S.eps_c)
    (Germ.Partner.lims (B := M.setting.B) (L := M.setting.K) G.fam hF M.base M.fits.K M.fake (Germ.seed_unr G)) (M.lims hF)
    (fun S _ le => M.hasΘ hF (𝔰.laws M.setting.κ_pos) false (M.exists_family.choose_spec.2.1.ge.trans le)) fin ov f point inj
    (fun t => (RingHom.congr_fun e _).trans (hy t)) generic

end ArtinSoluble.L

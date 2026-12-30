import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Fam Fam.Tr
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ}

theorem Lims.toral (hF : Main.FamilyTheorems) (unr : ∀ w, ArtinGalois.Fam.UnrAt w φ) {χ x Fs} (ap : 𝓕.Appr χ x Fs) {π : ℕ → Z.Form} (is : ∀ᶠ m in NatHyperfilter, (π m).IsUnitaryFormOf (Fs m)) :
    ∃ e : ℕ, ∀ v, ∀ᶠ m in NatHyperfilter, ToralAt (π m) v (J.p ^ e) := by
  have hM := Fam.Partner.moreF
  have sp := is.mono fun _ a => (euler_satAt hM a).2.1
  obtain ⟨f, hf, -⟩ := ap.2.1
  obtain ⟨H, Cx, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, -, -, -, d⟩, -⟩ := (hM.fake J D c H Cx 𝓕.can h).2 φ 𝓕
  refine (exp_form hM ap.1.2.1).exists.imp fun e ex v => ?_
  filter_upwards [is, hf, sp, d χ (x.comp (algebraMap 𝓕.A _)) Fs ap.1 ⟨ap.2.1, sp.and ap.2.2⟩] with n is hf sp d
  exact Like.toral ⟨_, is, .of_forall fun _ _ => .rfl⟩ sp (d.2.2 _) (ex n _ _ hf.1 sp fun s _ => (d.2.1 _ s).2 (unr _))

variable {B : Base J.p} {L : LimitField J.p} [B.Over L.toSubgroup] {X : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension} (hF : Main.FamilyTheorems) (fits : B.toZ.Fits)
  (hL : ∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) (hX : X.IsClassicalPointFamily 𝓕)
include hF fits hL hX

theorem lims_unr (unr : ∀ w, ArtinGalois.Fam.UnrAt w φ) (x) (hx : x ∈ X.pts) :
    haveI := X.isLocalRing; ∃ y : Fam.Pt J.p 𝓕.HeckeRingScalarExtension, y.x = x ∧ IsLim B ⟨J.b, J.κ⟩ L (X.π x) X.S₀ y.C := by
  obtain ⟨_, _, _, -, ap, is⟩ := hX.forms x hx
  obtain ⟨e, t⟩ := Lims.toral hF unr ap is
  exact classicalPoint_limitForm hF Fam.Partner.moreF Fam.Partner.arch fits hL hX (fun w _ _ => unr w) hx e fun v _ _ => t v

theorem lims (π : Z.Form) (is : π.IsUnitaryFormOf φ) (unr : ∀ v : QPlace, v.char = J.p → π.Unr v) : ∃ d ∈ nonZeroDivisors 𝓕.HeckeRingScalarExtension, ∀ x ∈ X.pts, x d ≠ 0 → ∀ e : ℕ,
    (∀ v : QPlace, v.char ≠ J.p → Place.ofQ J.p v ∈ X.S₀ → ∀ᶠ m in NatHyperfilter, ToralAt (X.π x m) v (J.p ^ e)) →
    haveI := X.isLocalRing; ∃ y : Fam.Pt J.p 𝓕.HeckeRingScalarExtension, y.x = x ∧ IsLim B ⟨J.b, J.κ⟩ L (X.π x) X.S₀ y.C :=
  ⟨_, Submonoid.one_mem _, fun _ m _ => classicalPoint_limitForm hF Fam.Partner.moreF Fam.Partner.arch fits hL hX (fun w m _ => unrAt_of Fam.Partner.moreF is unr w m) m⟩
end ArtinSoluble.L.PatchedFamilies

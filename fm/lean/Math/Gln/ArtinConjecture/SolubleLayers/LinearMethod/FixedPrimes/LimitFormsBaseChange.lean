import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThetaDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Interpolation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.FiniteExtensions
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 6000000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem IsPadicFamilySystem Cyc)
variable {J : ArtinGalois.Fam.Base} {B : Base J.p}

def IsOn {D : ArtinGalois.Fam.Datum J} {c} {𝔊 : ArtinGalois.Fam.Loci D c} {φ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ) {K : LimitField J.p} {Λ : Type} [CommRing Λ]
    [IsLocalRing Λ] (e : Λ ≃+* 𝓕.HeckeRingScalarExtension) (Y : Forms B ⟨J.b, J.κ⟩ K Λ) : Prop :=
  ∃ X : Z.Family B.toZ K 𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily 𝓕 ∧ (∀ x, x ∈ Y.pts ↔ x.comp e.symm.toRingHom ∈ X.pts ∧
    ∃ y : Fam.Pt J.p Λ, y.x = x ∧ Fam.IsLim B ⟨J.b, J.κ⟩ K (Y.π x) X.S₀ y.C) ∧ ∀ x, Y.π x = X.π (x.comp e.symm.toRingHom)

namespace LimitFormRealisation
variable {A A' T T' W W' U U' : Type} [CommRing A] [CommRing A'] [CommRing T] [CommRing T'] [CommRing W] [CommRing W'] [CommRing U] [CommRing U']
  {a : A ≃+* T} {a' : A' ≃+* T'} {b : A' →+* A}

theorem pow_of {N e} {P : Polynomial A} {P' : Polynomial A'} {Q Q'} (h : P.map a.toRingHom = Q) (h' : P'.map a'.toRingHom = Q')
    (k : ArtinGalois.Fam.PowRoots N e Q (Q'.map ((a.toRingHom.comp b).comp a'.symm.toRingHom))) : ArtinGalois.ReciprocityTheoremAssembly.PowRoots N e P (P'.map b) := fun L _ _ y => by
  subst h h'
  refine (k L (y.comp a.symm.toRingHom)).imp fun _ => .imp (Eq.trans ?_) (Eq.trans ?_) <;> ext <;> simp

theorem onPts {D D' : ArtinGalois.Fam.Datum J} {c} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c} {φ φ'} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ'} {f}
    (h : ArtinGalois.Fam.FixedComponentDescentParts.CarriesClassicalPointsToBaseChange 𝓕' 𝓕 f) : OnPts 𝓕' 𝓕 f :=
  let ⟨d, n, k⟩ := h
  ⟨algebraMap _ _ d, fun e => n (by rw [(IsFractionRing.to_map_eq_zero_iff (K := FractionRing 𝓕.A) (x := d)).1 (congrArg Subtype.val e), map_zero]), k⟩

theorem cube' {D D' : ArtinGalois.Fam.Datum J} {c} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c} {φ φ'} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ'}
    {S S' : R.Setting J.p} {κ m m'} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam S κ m} {Y' : ArtinGalois.ReciprocityTheoremAssembly.Fam S' κ m'} {s s'} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 s Y) (l' : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕' s' Y') {b : Y'.T →+* Y.T} {j : Y'.TW →+* Y.TW}
    (h : ∀ a, j (algebraMap _ _ a) = algebraMap _ _ (b a)) (t) :
    (l.eW.toRingHom.comp j).comp l'.eW.symm.toRingHom (𝓕'.toW t) = 𝓕.toW ((l.eT.toRingHom.comp b).comp l'.eT.symm.toRingHom t) :=
  (congrArg l.eW ((congrArg j (l'.eW.symm_apply_eq.2 ((l'.algW _).trans (congrArg 𝓕'.toW (l'.eT.apply_symm_apply t))).symm)).trans (h _))).trans (l.algW _)
end LimitFormRealisation

variable {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData J} {D₀ : ArtinGalois.Fam.Datum J} {𝓦 : FamilySystem J.p} [Fam.IsIso B] [∀ i, B.Over (𝓦.D i).K.toSubgroup]
  (hF : Main.FamilyTheorems) (fin : ArtinGalois.ReciprocityTheoremAssembly.FIn) (hB : B.toZ.Fits) (R : IsPadicFamilySystem Δ D₀ 𝓦) (hL : 𝓦.Laws) {i' i : 𝓦.I} (h : 𝓦.le i' i) {k : 𝓦.Kf}
  {Y' : Forms B ⟨J.b, J.κ⟩ (𝓦.D i').K (𝓦.Y i' k).TW}
include hF fin hB R hL

theorem real_pow {j β} (bc : 𝓦.isBC h k j β) {w} (hw : w ∉ (𝓦.D i).R) (mv : w.IsMoving) {e}
    (he : w.resDeg (𝓦.D i').K = e * w.resDeg (𝓦.D i).K) : ArtinGalois.ReciprocityTheoremAssembly.PowRoots J.p e ((𝓦.X i k j).H w) (((𝓦.Y i' k).H w).map β.b) := by
  have le : (𝓦.D i').K ≤ (𝓦.D i).K := fun g m => ((R.fits i).K g).2 (IntermediateField.fixingSubgroup_antitone (Main.LayerFamilies.K_le (R.L h)) (((R.fits i').K g).1 m))
  obtain ⟨v, g, hg, rfl⟩ := LimitFormRealisation.exists_seq (𝓦.D i').K w
  have n : Place.ofSeq J.p v ∉ (𝓦.D i).pR := fun m => Or.elim (((𝓦.D i).isGoodModulus_basePlaces.stable.smul_mem_iff (le hg)).2 m) mv.not_mem_pPlaces hw
  rw [Place.isMoving_smul] at mv
  have r := fun m => n (.inr (((R.fits i).R v).2 m))
  have r' := mt (LimitFormRealisation.R_below (R.L h)) r
  have rs := fun (K : LimitField J.p) (h : g ∈ K.toSubgroup) => Place.Aux.resDeg_conj (w := Place.ofSeq J.p v) (K := K.toSubgroup) (L := K.toSubgroup)
    fun x => (mul_mem_cancel_right (inv_mem h)).trans (mul_mem_cancel_left h)
  rw [rs _ hg, rs _ (le hg)] at he
  rw [(𝓦.X i k j).H_smul _ (not_or.2 ⟨n, fun m => mv ((𝓦.X i k j).lev_tame _ m).1⟩) g (le hg),
    (𝓦.Y i' k).H_smul _ (not_or.2 ⟨not_or.2 ⟨mv.not_mem_pPlaces, mt ((R.fits i').R v).1 r'⟩, fun m => mv ((𝓦.Y i' k).lev_tame _ m).1⟩) g hg]
  have H := ((R.isBC h k j β).1 bc).1.1.2 _ _ e (LimitFormRealisation.off_moving _ mv r') (LimitFormRealisation.off_moving _ mv r) (by
    filter_upwards [(Main.LayerFamilies.fieldSeq (R.fits i).K).resDeg v, (Main.LayerFamilies.fieldSeq (R.fits i').K).resDeg v] with m a b
    have d := Main.LayerFamilies.ovDeg (Main.LayerFamilies.K_le (R.L h)) (v m)
    rw [a, b, he] at d
    rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 (Main.LayerFamilies.deg_ne d)).1)] at d)
  exact LimitFormRealisation.pow_of ((R.lk i k j).2.H v _ (fun _ => LimitFormRealisation.lies_iff.2 rfl) (LimitFormRealisation.off_moving _ mv r)) ((R.l₀ i' k).H v _ (fun _ => LimitFormRealisation.lies_iff.2 rfl) (LimitFormRealisation.off_moving _ mv r')) H

end ArtinSoluble.L.Fix

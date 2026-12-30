import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SliceLimitForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.SliceConjugation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies.SliceLimitForms
open Fam Fam.Tr Filter Topology Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base}

variable {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (hF : Main.FamilyTheorems)
include hF

theorem isLim {Λ : Type} [CommRing Λ] {X : Z.Family B.toZ M.S.K Λ} {s Q} (h : G.IsPushedForwardFamily (S := M.S) X s Q) {x} (m : x ∈ X.pts) :
    ∀ᶠ C : Fam.Coef J.p in atTop, (∀ t, x (s t) ∈ C.WW) ∧ IsLim B ⟨J.b, J.κ⟩ M.S.K (X.π x) M.S.pR C := by
  have hM := Fam.Partner.moreF
  have : IsIso B := M.isIso
  have : B.Over M.S.K.toSubgroup := M.setting.isOver M.S.K_le_kF
  have mem : x.comp s ∈ M.X.pts := M.fake.pts.ge ((h.pts x).1 m).2
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := h.forms x m
  obtain ⟨χ', y', Fs', ext', ap', is'⟩ := M.fake.forms _ mem
  obtain rfl : y = y' := RingHom.ext fun t => (ArtinGalois.Fam.cstQ J.p).injective ((ext.1 t).symm.trans (ext'.1 t))
  obtain ⟨π, i, unr⟩ := Tr.exists_seed M hF hM Fam.Partner.descentsToralLevelZero₃
  obtain ⟨C₁, l⟩ : ∃ C, IsLim B ⟨J.b, J.κ⟩ M.S.K (M.X.π (x.comp s)) M.X.S₀ C := by
    refine (classicalPoint_limitForm hF hM Fam.Partner.arch M.base M.fits.K M.fake (fun w m _ => unrAt_of hM i (fun v _ => unr v) w m) mem 0
      fun v np h => (M.level.le h).elim (fun h => ?_) fun h => ?_).elim fun _ h => ⟨_, h.2⟩
    · exact (Filter.Germ.coe_eq.1 ((Place.char_ofSeq (p := J.p) fun _ => v).symm.trans h)).mono fun _ e => (np e).elim
    · exact ((Cheb.isMoving_iff (v := fun _ => v)).1 (M.S.R_deep _ h).1 v.char).mono fun _ n => n.false.elim
  obtain ⟨C₂, -, k⟩ := pt_coef hF hM ap.1 ext
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop C₂] with C a b
  refine ⟨fun t => Fam.Coef.ultralimitRing_mono b (k t), isLim_conj (l.mono M.S.isGoodModulus_basePlaces.toIsLevel M.level.le a) ?_⟩
  filter_upwards [is', is, appr_unique hF hM ap ap' (is.mono fun _ a => (euler_sat hM a).2.1) (is'.mono fun _ a => (euler_sat hM a).2.1)]
    with n a b c using conj_of_sat hM a b c

theorem lims {b} {S : ArtinGalois.Fam.Slice G.axis b} [IsLocalRing S.Λ] (sm : IsSmall (G.A.IW b.c') S.s) {X : Z.Family B.toZ M.S.K S.Λ}
    (h : G.IsPushedForwardFamily (S := M.S) X S.s {x | S.IsFiniteOrderSlicePoint x}) :
    ∃ d ∈ nonZeroDivisors S.Λ, ∀ x ∈ X.pts, x d ≠ 0 → ∃ y : Pt J.p S.Λ, y.x = x ∧ IsLim B ⟨J.b, J.κ⟩ M.S.K (X.π x) M.S.pR y.C := by
  have := (CompletedScalarExtension.pComplete Fam.Partner.moreF b.c').2
  obtain ⟨d, d0, k⟩ := small_mem c sm
  refine ⟨d, mem_nonZeroDivisors_of_ne_zero d0, fun x m n => ?_⟩
  have fo := ((h.pts x).1 m).1
  obtain ⟨C, k, w, t, l⟩ := ((k x n (Z.Family.norm_le m) fo.2).and ((eventually_mem_wittRing b.c').and (isLim M hF h m))).exists
  exact toPt X m (k (fun o => (congrArg (· ∈ C.WW) (fo.1 o)).mpr (w o)) t) _ l

end ArtinSoluble.L.PatchedFamilies.SliceLimitForms

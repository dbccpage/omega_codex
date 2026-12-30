import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitFormsBaseChange
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ToralBaseChange
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Linearisation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Realisation.Forms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Realisation.Limits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Realisation.Approximants
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 6000000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem IsPadicFamilySystem Cyc)
variable {J : ArtinGalois.Fam.Base} {B : Base J.p}

namespace LimitFormRealisation
variable {A A' T T' W W' U U' : Type} [CommRing A] [CommRing A'] [CommRing T] [CommRing T'] [CommRing W] [CommRing W'] [CommRing U] [CommRing U']
  {a : A ≃+* T} {a' : A' ≃+* T'} {b : A' →+* A}

end LimitFormRealisation

variable {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData J} {D₀ : ArtinGalois.Fam.Datum J} {𝓦 : FamilySystem J.p} [Fam.IsIso B] [∀ i, B.Over (𝓦.D i).K.toSubgroup]
  (hF : Main.FamilyTheorems) (fin : ArtinGalois.ReciprocityTheoremAssembly.FIn) (hB : B.toZ.Fits) (R : IsPadicFamilySystem Δ D₀ 𝓦) (hL : 𝓦.Laws) {i' i : 𝓦.I} (h : 𝓦.le i' i) {k : 𝓦.Kf}
  {Y' : Forms B ⟨J.b, J.κ⟩ (𝓦.D i').K (𝓦.Y i' k).TW}
include hF fin hB R hL

theorem LimitFormRealisation.seed_lim {X : Z.Family B.toZ (𝓦.D i).K (R.𝓕 i k).HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily (R.𝓕 i k)) {x} (hx : x ∈ X.pts) : LimitFormRealisation.Lim X x :=
  LimitFormRealisation.lim_all hF fin hB (R.fits i).K hX (fun w _ _ => (fin.familyAxis J _ _ _ _ (R.seed i _ (R.big k))).1.2 w) hx 0
    fun _ n m => (LimitFormRealisation.notMem_level hX (R.fits i).R (fun v => ((R.seed i _ (R.big k)).2.1 v).1) n m).elim

theorem seed_rel {Y : Forms B ⟨J.b, J.κ⟩ (𝓦.D i).K (𝓦.Y i k).TW} (hY : IsOn (R.𝓕 i k) (R.l₀ i k).eW Y)
    (hY' : IsOn (R.𝓕 i' k) (R.l₀ i' k).eW Y') : Y.Rel Y' (𝓦.bc h k).bW fun _ => Z.Form.IsBC := by
  obtain ⟨X, hX, a, b⟩ := hY
  obtain ⟨X', hX', a', b'⟩ := hY'
  exact (LimitFormRealisation.on_of a b).rel (LimitFormRealisation.on_of a' b') rfl (((LimitFormRealisation.gen_pts X).and (LimitFormRealisation.eventually_generic_isBaseChange hX hF hX' (R.L h) (LimitFormRealisation.onPts (R.bc h k).2.2.2) (R.bcW h k).2
    (LimitFormRealisation.cube' (R.l₀ i k) (R.l₀ i' k) (𝓦.bc h k).hW))).mono fun _ m => ⟨LimitFormRealisation.seed_lim hF fin hB R hL hX m.1, LimitFormRealisation.seed_lim hF fin hB R hL hX' m.2.1, m.2⟩)

theorem desc_forms {V : Values B ⟨J.b, J.κ⟩} (hV : V.Laws) (hY' : IsOn (R.𝓕 i' k) (R.l₀ i' k).eW Y') {n} (C : Cyc (𝓦.D i).F (J.p ^ n))
    (cuts : C.Cuts (𝓦.D i').F) (spl : ∀ v ∈ pPlaces J.p, C.Split v) {j β} (bc : 𝓦.isBC h k j β) :
    ∃ Y : Forms B ⟨J.b, J.κ⟩ (𝓦.D i).K (𝓦.X i k j).TW, Carries V Y (LimitHeckePolynomial (𝓦.X i k j)) ((𝓦.D i).pR ∪ (𝓦.X i k j).lev) ∧
      Y.Rel Y' β.bW (fun _ => Z.Form.IsBC) ∧
      (∀ x ∈ Y.pts, ∀ o, x (algebraMap _ _ ((𝓦.X i k j).coefficientToHeckeAlgebra o)) = algebraMap ℂ_[J.p] _ (algebraMap _ ℂ_[J.p] o.1)) ∧
      ∀ z ∈ C.Z, ∀ (η : Ups (J.p ^ n) →* (𝓦.cf k).Oˣ) E, 𝓦.eul i k j z (η.comp (piK C)) E →
        ∀ ν : Fam.Ch (𝓦.D i).K, (∀ g, ν g = algebraMap _ ℂ_[J.p] (η (piK C g)).1.1) → Y.Euler ν z (E.map (algebraMap _ _)) := by
  obtain ⟨X', hX', a', b'⟩ := hY'
  obtain ⟨⟨X, hX⟩, int⟩ := Fam.spectralFunctionsAnalytic_of_familyTheorems B hF hB _ _ _ _ (R.lk i k j).1.𝓕 (𝓦.D i).K (R.fits i).K inferInstance
  have gen := LimitFormRealisation.eventually_generic_isBaseChange hX hF hX' { R.L h with } (LimitFormRealisation.onPts ((R.isBC h k j β).1 bc).2) ((R.isBC h k j β).1 bc).1.2 (LimitFormRealisation.cube' (R.lk i k j).2 (R.l₀ i' k) β.hW)
  obtain ⟨χ, χ1, χ2⟩ := LimitFormRealisation.descend (R.fits i).K (piK C) fun g => C.fixed ⟨g, _⟩
  have ker : ∀ g, piK C g = 1 ↔ toAbsoluteGalois J.p g ∈ DworkFamily.St.Gal (R.D i').K := fun g => (cuts.2 _).symm.trans (((R.fits i').F g).trans (by
    have m := ((R.fits i).K g).1 g.2
    rw [(R.gr _).1.2.1, ArtinGalois.Data.Kf] at m ⊢
    change _ ∈ FrobeniusInertiaGalois₂.Gal _ at m
    change _ ↔ _ ∈ FrobeniusInertiaGalois₂.Gal _
    rw [ArtinSoluble.R.Construct.mem_sup, ArtinSoluble.R.Construct.mem_sup] at m ⊢
    exact ⟨fun h => ⟨⟨m.1.1, h⟩, m.2⟩, fun h => h.1.2⟩))
  have tor : ∀ {π π' : Z.Form} {v}, π.G = (R.D i).K.fixingSubgroup → π'.G = (R.D i').K.fixingSubgroup → π.IsBC π' → π'.Unr v → Fam.ToralAt π v (J.p ^ n) :=
    fun {π π' v} G G' b => Fam.toralOfBC B hB π π' _ (χ.comp (Subgroup.inclusion G.le))
      (G.trans_le ((IntermediateField.fixingSubgroup_antitone (R.D i).hEK).trans hB.E.ge)) b (fun x => by
        obtain ⟨g, a, b⟩ := χ2 (Subgroup.inclusion G.le x)
        rw [G']; exact a.congr_left.trans ((ker g).trans (by rw [b]; rfl))) v
  have lim : ∀ᶠ x in LimitFormRealisation.gen X, LimitFormRealisation.Lim X x := ((LimitFormRealisation.gen_pts X).and gen).mono fun x m => LimitFormRealisation.lim_all hF fin hB (by exact (R.fits i).K) hX (R.lk i k j).1.unr m.1 n fun v hv _ =>
    (((LimitFormRealisation.field_eq hX m.1).and (LimitFormRealisation.field_eq hX' m.2.1)).and (m.2.2.and (X'.unr _ m.2.1 _
      (LimitFormRealisation.notMem_level hX' (R.fits i').R (fun v => ((R.seed i' _ (R.big k)).2.1 v).1) hv)))).mono fun _ h => tor h.1.1 h.1.2 h.2.1 h.2.2
  obtain ⟨Y, o, car⟩ := LimitFormRealisation.exists_on (R.lk i k j).2.eW hV lim (int X hX).1 (LimitFormRealisation.level_le (R.lk i k j).2 hX (R.fits i).K (R.fits i).R)
    (LimitFormRealisation.H_eq (R.lk i k j).2 hX (R.fits i).K (R.fits i).R)
  refine ⟨Y, car, o.rel (LimitFormRealisation.on_of a' b') rfl ((lim.and gen).mono fun _ m => ⟨m.1, LimitFormRealisation.seed_lim hF fin hB R hL hX' m.2.1, m.2⟩),
    o.forall fun _ hy => LimitFormRealisation.const_eq hX (R.lk i k j).2 (R.he i k) (R.hk k) hy, fun z hz η E eul ν hν => o.forall fun y hy => ?_⟩
  have ex := LimitFormRealisation.exists_ofQ (K := (𝓦.D i).K) (k := (R.D i).K) (w := z) (R.fits i).K hz.1.1
  obtain ⟨v, g, hg, ez⟩ := ex
  rw [ez] at hz ⊢
  have pow : ∀ u, η u ^ Nat.card (Ups (J.p ^ n)) = 1 := fun u => by rw [← map_pow, pow_card_eq_one', map_one]
  obtain ⟨f, hf⟩ : ∃ f : (𝓦.cf k).Oˣ →* ℂˣ, ∀ u, (f u : ℂ) = J.iC u.1.1 := ⟨Units.map (J.iC.toRingHom.comp (Subring.subtype _)).toMonoidHom, fun _ => rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f : (𝓦.cf k).Oˣ →* ℂ_[J.p]ˣ, ∀ g, ν g = f (η (piK C g)) :=
    ⟨Units.map ((algebraMap _ ℂ_[J.p]).comp (𝓦.cf k).O.subtype).toMonoidHom, fun g => Units.ext (hν g)⟩
  refine (congrArg (Fam.EulerLim B · ν _ _) (o y).2).mpr (LimitFormRealisation.eulerLim hX (R.lk i k j).2 hB (R.fits i).K hy
    (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (Ups (J.p ^ n)), Nat.card_pos, DFunLike.ext _ _ fun g => by rw [ContinuousMonoidHom.pow_apply, hf', ← map_pow, pow]; exact f'.map_one⟩)
    ((FrobeniusInertiaGalois₂.isOpen_Gal (R.D i').K).mem_nhds (one_mem _)) (fun g m => by rw [hf', (ker g).2 m, map_one, map_one])
    ((R.eul ..).1 eul g hg v _ (f.comp (η.comp χ)) ez (LimitFormRealisation.lies_iff.2 rfl) fun x m => (hf _).symm.trans (congrArg (fun u => (f (η u) : ℂ)) (χ1 x m).symm))
    (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (Ups (J.p ^ n)), Nat.card_pos, MonoidHom.ext fun g => show f (η (χ g)) ^ _ = 1 by rw [← map_pow, pow, map_one]⟩)
    (fun x => (χ2 x).imp fun g e => ⟨show _ = B.ι (f (η (χ x))) by rw [hν, hf, e.1]; exact (hB.ι _).symm, e.2⟩)
    (fun e => hz.1.2 ((Place.char_smul _ _).trans ((Place.char_ofSeq fun _ => v).trans (congrArg Filter.Germ.const e)))) hg)

end ArtinSoluble.L.Fix

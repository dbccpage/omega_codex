import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.WildBalancedCondition
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionComponentRepresentations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.MC.Det (onePow_sub isCont_char ε_loc)
open scoped ArtinAllFields.EF.An ArtinAllFields.EF.MC.Det
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K}
  {t : Bool} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R} {x : MatRep F.G ν R}

theorem cl_loc (v : B.PrimesAboveP F.K) (g) : cl F.G T.set (B.dec v.emb g.1) = T.toCl (B.loc F.K v.emb g) :=
  cl_coe (B.loc F.K v.emb g)

theorem φ_away (r : Retr 𝒯 X T) {v : B.PrimesAboveP F.K} (h : v ≠ u) (g : F.G) (m : (g : 𝔾 p) ∈ (B.place v.emb).D) : r.φ (T.toCl g) = 1 := by
  refine r.away.triv _ ⟨X.isLevel.pPlaces_subset (B.place_mem _), fun k => h ?_⟩ g m
  simpa using ((B.pr_eq_iff_place_mem_prime (L := F.K)).2 k).symm

theorem isAt (r : Retr 𝒯 X T) : 𝒯.an.IsGlobalTwistAt T r.φ where
  here w := by
    rw [cl_loc, r.here]
    exact ((congrArg (fun q : _ →ₜ* 𝒯.G => q (Blk.recip w)) 𝒯.π₀).trans (𝒯.π_recip w)).symm
  away v h g m := by
    rw [show g = ((⟨g, m.2⟩ : F.G) : 𝔾 p) from rfl, cl_coe]
    exact φ_away r h _ (Place.I_le_D _ m.1)

def scal (r : Retr 𝒯 X T) : F.G →* R⟦X⟧ˣ := (onePow R).comp (MC.unitLog₂.comp F.ε / 𝒯.d.comp (r.φ.comp T.toCl).toMonoidHom)

theorem rep_apply (r : Retr 𝒯 X T) (g i k) : r.rep x g i k =
    Iwasawa.of _ (r.φ (T.toCl g)) * algebraMap R⟦X⟧ _ ((scal r g).1 * algebraMap R R⟦X⟧ (x g i k)) := by
  simp [Retr.rep, scal, MatRep.base]

theorem cont_scal (r : Retr 𝒯 X T) : IsCont R⟦X⟧ fun g => (scal (R := R) r g).1 := by
  have a := (isCont_char ((onePow R).comp (MC.unitLog₂.comp ((wildLev F).desc F.ε))) fun _ => onePow_sub _).comp (wildLev F).toCl.continuous
  have b := (isCont_char (((onePow R).comp 𝒯.d)⁻¹) fun g => (show ((((onePow R).comp 𝒯.d)⁻¹ g).1 : R⟦X⟧) - 1 ∈ maximalIdeal _ by rw [MonoidHom.inv_apply, MonoidHom.comp_apply, ← map_inv]; exact onePow_sub _)).comp (r.φ.comp T.toCl).continuous
  refine (a.mul b).congr fun g => ?_
  simp [scal, div_eq_mul_inv, Fld.Lev.desc_toCl _ (wildLev F).has_ε]

theorem isRep (r : Retr 𝒯 X T) (h : Small T x) : (r.rep x).IsRep (𝕀 R 𝒯.G) T.set := by
  refine ⟨PComplete.mem_maximalIdeal p (𝕀 R 𝒯.G), fun i k => ?_, fun g m => ?_⟩
  · have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
    have a : IsCont (𝕀 R 𝒯.G) fun g => Iwasawa.of R⟦X⟧ (r.φ (T.toCl g)) :=
      (isCont_char (Iwasawa.univChar R⟦X⟧ 𝒯.G) MC.Det.of_sub).comp (r.φ.comp T.toCl).continuous
    exact (a.mul (((cont_scal r).mul ((h.isRep.cont i k).localHom PowerSeries.C)).localHom (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)))).congr
      fun g => (rep_apply r g i k).symm
  · have o : T.toCl g = 1 := let ⟨_, hw, hg⟩ := m; (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)
    ext i k
    rw [rep_apply, h.isRep.unr g m, o]
    simp [scal, o, T.has_ε g ((QuotientGroup.eq_one_iff _).1 o), Matrix.one_apply]

theorem cpt_here (r : Retr 𝒯 X T) : cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C) := by
  refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
  refine (rep_apply r _ i k).trans ?_
  have : scal (R := R) r (B.loc F.K u.emb g) = 1 := by
    show onePow R (MC.unitLog₂ (F.ε (B.loc F.K u.emb g)) / 𝒯.d (r.φ (T.toCl (B.loc F.K u.emb g)))) = 1
    rw [ε_loc, r.here, 𝒯.d_π, div_self', map_one]
  rw [show (B.loc F.K u.emb).toMonoidHom g = B.loc F.K u.emb g from rfl, this, r.here]
  simp [locTw, cpt, MatRep.base]

theorem cpt_away (r : Retr 𝒯 X T) {v} (h : v ≠ u) : cpt (r.rep x) v = (atInf x v).base _ := by
  refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
  have o : r.φ (T.toCl (B.loc F.K v.emb g)) = 1 := φ_away r h _ (ArtinAllFields.EF.MC.Annihilation.loc_mem_D v g)
  have : scal (R := R) r (B.loc F.K v.emb g) = onePow R (MC.unitLog₂ (fixingCyclotomicCharacter g)) := by
    show onePow R (MC.unitLog₂ (F.ε (B.loc F.K v.emb g)) / 𝒯.d (r.φ (T.toCl (B.loc F.K v.emb g)))) = _
    rw [ε_loc, o, map_one, div_one]
  refine (rep_apply r _ i k).trans ?_
  rw [show (B.loc F.K v.emb).toMonoidHom g = B.loc F.K v.emb g from rfl, this, o]
  simp [atInf, cpt, MatRep.base]

theorem atEdge_atInf (h : Small S x) (v : B.PrimesAboveP F.K) : AtEdge (𝕆.of R) (atInf x v) := by
  have a : IsCont R⟦X⟧ fun g : v.K.fixingSubgroup => (onePow R (MC.unitLog₂ (fixingCyclotomicCharacter g))).1 :=
    ((isCont_char ((onePow R).comp (MC.unitLog₂.comp ((wildLev F).desc F.ε))) fun _ => onePow_sub _).comp
      ((wildLev F).toCl.continuous.comp (B.loc F.K v.emb).continuous)).congr fun g =>
        congrArg (fun u => (onePow R (MC.unitLog₂ u)).1) ((Fld.Lev.desc_toCl _ (wildLev F).has_ε _).trans (ε_loc v g))
  have e (g i k) : atInf x v g i k = (onePow R (MC.unitLog₂ (fixingCyclotomicCharacter g))).1 * PowerSeries.C (cpt x v g i k) := by
    simp [atInf, MatRep.base]
  have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
  refine MC.Det.atEdge_of (q := PowerSeries.map (residue R)) (PComplete.mem_maximalIdeal p (𝕆 R)) (PowerSeries.map_surjective _ residue_surjective)
    (fun _ => 𝕆.isUnit_of) v (fun i k => (a.mul (((h.isRep.cont.pull (B.loc F.K v.emb).continuous) i k).localHom PowerSeries.C)).congr fun g => (e g i k).symm)
    (χ := ((Units.coeHom _).comp ((onePow R).comp (MC.unitLog₂.comp fixingCyclotomicCharacter)))) a (fun _ => rfl) fun g i k => ?_
  rw [e, map_mul, PowerSeries.map_C]
  simp [cpt, MC.Det.residue_one h]

theorem isPos_away (h : Small S x) (v : B.PrimesAboveP F.K) :
    AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v) := by
  have e := atEdge_atInf h v
  have hp : p ≠ 2 := by have := B.seven_le; omega
  exact ⟨e, Classical.epsilon_spec (e.exists_pos (Half v × ν) t _ hp
    (by rw [Fintype.card_prod, Fintype.card_fin, ← mul_assoc, MC.Det.two_half]))⟩

end ArtinAllFieldsProofs.RetractionComponentRepresentations

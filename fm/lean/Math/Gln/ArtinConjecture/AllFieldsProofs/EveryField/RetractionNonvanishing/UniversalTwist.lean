import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Forms
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.RetractionZeroLocus.Univ
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K}
  {𝒯 : Torus u.K} {t : Bool} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν]
  {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

def yRep (r₀ : Retr 𝒯 X T) (x : MatRep F.G ν R) : MatRep F.G ν (PowerSeries R) :=
  (x.base (PowerSeries R)).twist ((onePow R).comp (unitLog₂.comp F.ε / 𝒯.d.comp (r₀.φ.comp T.toCl).toMonoidHom))

def univ (r₀ : Retr 𝒯 X T) (x : MatRep F.G ν R) : MatRep F.G ν (𝕀 R T.LevelClassGroup) := ArtinSoluble.System.univRep (yRep r₀ x) T.set

theorem rep_eq (x : MatRep F.G ν R) (r₀ r : Retr 𝒯 X T) (hd : ∀ g, 𝒯.d (r.φ (T.toCl g)) = 𝒯.d (r₀.φ (T.toCl g))) :
    r.rep x = (univ r₀ x).map (Det.pu (PowerSeries R) r.φ) := by
  have hχ : (unitLog₂.comp F.ε / 𝒯.d.comp (r.φ.comp T.toCl).toMonoidHom) =
      (unitLog₂.comp F.ε / 𝒯.d.comp (r₀.φ.comp T.toCl).toMonoidHom) := MonoidHom.ext fun g => by
    simp only [MonoidHom.div_apply, MonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.coe_toMonoidHom]
    exact congrArg (unitLog₂ (F.ε g) / ·) (hd g)
  ext g i k
  simp only [Retr.rep, univ, yRep, ArtinSoluble.System.univRep, hχ]
  simp [Det.pu, Iwasawa.push_of]


omit [Fact p.Prime] [PComplete p R] in
instance isCNL_powerSeries_bundled : IsCNL (PowerSeries R) := {}

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem isRep_yRep {x : MatRep F.G ν R} (r₀ : Retr 𝒯 X T) (h : (r₀.rep x).IsRep (𝕀 R 𝒯.G) T.set) :
    (yRep r₀ x).IsRep (PowerSeries R) T.set := by
  let χ : T.LevelClassGroup →* (𝕀 R 𝒯.G)ˣ := (Iwasawa.univChar (PowerSeries R) 𝒯.G).comp r₀.φ.toMonoidHom
  have hc : IsCont (𝕀 R 𝒯.G) fun g => ((χ⁻¹ g : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) := by
    refine isCont_char_iff.2 fun n => ?_
    obtain ⟨U, hU⟩ := ((Iwasawa.adicCont_univChar 𝒯.G (maximalIdeal (PowerSeries R))
      (PComplete.mem_maximalIdeal p _)).comp r₀.φ).inv n
    rw [Iwasawa.maximalIdeal_eq]
    exact Filter.mem_of_superset U.mem_nhds_one hU
  have : IsLocalHom (Iwasawa.aug (PowerSeries R) 𝒯.G).toRingHom := ⟨fun a h => (Iwasawa.isUnit_iff a).2 h⟩
  have h2 := (h.twist_cl hc).localHom (Iwasawa.aug (PowerSeries R) 𝒯.G).toRingHom
  have e : r₀.rep x = ((yRep r₀ x).base (𝕀 R 𝒯.G)).twist
      ((Iwasawa.univChar (PowerSeries R) 𝒯.G).comp (r₀.φ.comp T.toCl).toMonoidHom) := rfl
  convert h2 using 1
  refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
  rw [e]
  show yRep r₀ x g i k = Iwasawa.aug _ _ (((χ⁻¹ (T.toCl g) : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) *
    (((Iwasawa.univChar (PowerSeries R) 𝒯.G (r₀.φ (T.toCl g))) : 𝕀 R 𝒯.G) *
      algebraMap (PowerSeries R) (𝕀 R 𝒯.G) (yRep r₀ x g i k)))
  rw [← mul_assoc, ← Units.val_mul]
  simp [χ]
omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem isRep_univ {x : MatRep F.G ν R} (r₀ : Retr 𝒯 X T) (h : (r₀.rep x).IsRep (𝕀 R 𝒯.G) T.set) :
    (univ r₀ x).IsRep (𝕀 R T.LevelClassGroup) T.set :=
  ArtinSoluble.System.isRep_univRep (isRep_yRep r₀ h) T.isLevel

variable (t j) in
def conds {A : Type} [CommRing A] (x : MatRep F.G ν R) (f : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (c : Half u × ν → Form u.K.fixingSubgroup ν A) : Conds B F ν A :=
  Function.update ((Companions₂.away t j x).map (f.comp (algebraMap _ _))) u c

variable (t j) in
theorem xi_univ {x : MatRep F.G ν R} {A : Type} [CommRing A] (f : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (c : Half u × ν → Form u.K.fixingSubgroup ν A) (r₀ : Retr 𝒯 X T) (hrep : (r₀.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (ne : (tames T).Nonempty) :
    ∃ (s : Finset (Idx B F ν → F.G × ν)) (a : (Idx B F ν → F.G × ν) → A) (l : (Idx B F ν → F.G × ν) → 𝕀 R T.LevelClassGroup),
      ∀ r : Retr 𝒯 X T, (∀ g, 𝒯.d (r.φ (T.toCl g)) = 𝒯.d (r₀.φ (T.toCl g))) →
        IsCycles ((f.comp (inc R _)).comp (Det.pu (PowerSeries R) r.φ)) (univ r₀ x) (conds t j x f c) →
        ∃ w : (𝕀 R 𝒯.G)ˣ, r.xi t j x f c = f (inc R _ w) * ∑ g ∈ s, a g * f (inc R _ (Det.pu (PowerSeries R) r.φ (l g))) := by
  refine ⟨Fintype.piFinset fun i => ((conds t j x f c).glue i).support, fun g => ∏ i, (conds t j x f c).glue i (g i),
    Classical.epsilon (IsGal (univ r₀ x) T), fun r hd hcyc => ?_⟩
  obtain ⟨w, H⟩ := MC.xi_map (B := B) (isRep_univ r₀ hrep) ne (Det.pu (PowerSeries R) r.φ)
  refine ⟨w, ?_⟩
  have e1 : r.xi t j x f c = MC.xi (f.comp (inc R _)) (r.rep x) T (conds t j x f c) := rfl
  rw [e1, rep_eq x r₀ r hd, H A (f.comp (inc R _)) _ hcyc]
  rfl

omit [Fact (7 ≤ p)] [B.Over F.G] [PComplete p R] in
theorem inc_C : (inc R 𝒯.G).comp (Iwasawa.mapCoeff 𝒯.G (PowerSeries.C (R := R))) =
    Iwasawa.mapCoeff 𝒯.G (algebraMap R (𝕆 R)) :=
  RingHom.ext fun y => by rw [RingHom.comp_apply, inc, Iwasawa.mapCoeff_mapCoeff]; rfl

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem inc_algebraMap {A : Type} [CommRing A] (f : Iwasawa (𝕆 R) 𝒯.G →+* A) :
    (f.comp (inc R _)).comp (algebraMap (PowerSeries R) (𝕀 R 𝒯.G)) =
      (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G))).comp (𝕆.of R) :=
  RingHom.ext fun z => by
    show f (Iwasawa.mapCoeff _ (𝕆.of R) (algebraMap (PowerSeries R) (Iwasawa (PowerSeries R) 𝒯.G) z)) =
      f (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (𝕆.of R z))
    rw [Iwasawa.mapCoeff_algebraMap]

variable (t j) in
theorem isCycles {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A}
    {c : Half u × ν → Form u.K.fixingSubgroup ν A} (r₀ r : Retr 𝒯 X T)
    (hd : ∀ g, 𝒯.d (r.φ (T.toCl g)) = 𝒯.d (r₀.φ (T.toCl g)))
    (hhere : cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : ∀ v : B.PrimesAboveP F.K, IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (hc : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c) :
    IsCycles ((f.comp (inc R _)).comp (Det.pu (PowerSeries R) r.φ)) (univ r₀ x) (conds t j x f c) := by
  have key : IsCycles (f.comp (inc R _)) (r.rep x) (conds t j x f c) := by
    intro v i y
    by_cases hv : v = u
    · subst hv
      simp only [conds, Function.update_self]
      rw [hhere]
      have hF : ((f.comp (inc R _)).comp (Iwasawa.mapCoeff _ (PowerSeries.C (R := R)))) = atU f := by
        rw [RingHom.comp_assoc, inc_C]
      have : ∀ g, (((locTw 𝒯.π (cpt x v)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R)))) g).map (f.comp (inc R _)) =
          ((locTw 𝒯.π (cpt x v)) g).map (atU f) := fun g => by
        rw [MatRep.map_apply, Matrix.map_map, ← hF]; rfl
      simp only [this]
      exact hc.cycle i y
    · simp only [conds, Function.update_of_ne hv]
      rw [haway hv]
      have : ∀ g, (((atInf x v).base (𝕀 R 𝒯.G)) g).map (f.comp (inc R _)) =
          ((atInf x v) g).map ((f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G))).comp (𝕆.of R)) := fun g => by
        rw [MatRep.map_apply, Matrix.map_map, ← inc_algebraMap]; rfl
      simp only [this]
      exact (Det.cond_map (hpos v).toIsCond (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)))).cycle i y
  rw [rep_eq x r₀ r hd] at key
  exact key

variable (t j) in
theorem xi_expand {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A}
    {c : Half u × ν → Form u.K.fixingSubgroup ν A}
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) (r₀ : TameUnramifiedRetraction 𝒯 X S T) :
    ∃ (s : Finset (Idx B F ν → F.G × ν)) (a : (Idx B F ν → F.G × ν) → A) (l : (Idx B F ν → F.G × ν) → 𝕀 R T.LevelClassGroup),
      ∀ r : TameUnramifiedRetraction 𝒯 X S T, ∃ w : (𝕀 R 𝒯.G)ˣ,
        r.1.xi t j x f c = f (inc R _ w) * ∑ g ∈ s, a g * f (inc R _ (Det.pu (PowerSeries R) r.1.φ (l g))) := by
  have hT : Small T x := h.toSmall.mono dp.le
  obtain ⟨s, a, l, H⟩ := xi_univ t j f c r₀.1 (hisRep r₀.1 hT) hT.tame
  refine ⟨s, a, l, fun r => ?_⟩
  have hd : ∀ g, 𝒯.d (r.1.φ (T.toCl g)) = 𝒯.d (r₀.1.φ (T.toCl g)) := fun g => (r.2.2 g).trans (r₀.2.2 g).symm
  exact H r.1 hd (isCycles t j r₀.1 r.1 hd (hhere r.1) (haway r.1) (fun v => (hpos h.toSmall v).2) k.cond)

variable (t j) in
theorem xi_expand_d {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A}
    {c : Half u × ν → Form u.K.fixingSubgroup ν A}
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) (r₀ : CyclotomicRetraction 𝒯 X S T) :
    ∃ (s : Finset (Idx B F ν → F.G × ν)) (a : (Idx B F ν → F.G × ν) → A) (l : (Idx B F ν → F.G × ν) → 𝕀 R T.LevelClassGroup),
      ∀ r : CyclotomicRetraction 𝒯 X S T, ∃ w : (𝕀 R 𝒯.G)ˣ,
        r.1.xi t j x f c = f (inc R _ w) * ∑ g ∈ s, a g * f (inc R _ (Det.pu (PowerSeries R) r.1.φ (l g))) := by
  have hT : Small T x := h.toSmall.mono dp.le
  obtain ⟨s, a, l, H⟩ := xi_univ t j f c r₀.1 (hisRep r₀.1 hT) hT.tame
  refine ⟨s, a, l, fun r => ?_⟩
  have hd : ∀ g, 𝒯.d (r.1.φ (T.toCl g)) = 𝒯.d (r₀.1.φ (T.toCl g)) := fun g => (r.2 g).trans (r₀.2 g).symm
  exact H r.1 hd (isCycles t j r₀.1 r.1 hd (hhere r.1) (haway r.1) (fun v => (hpos h.toSmall v).2) k.cond)

end ArtinAllFieldsProofs.RetractionZeroLocus.Univ

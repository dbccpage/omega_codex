import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DerivationCorrespondence.Coordinates
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.DerivationTangentSolutions
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA TrivSqZeroExt IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}
  {B : Type} [CommRing B] [Algebra O B]

def DerivationElement.dn (g h : El n B) : El n (DualNumber B) := ⟨g.y.map inl + h.y.map inr, fun j => inl (g.e j) + inr (h.e j)⟩

def Sol.dn (P D : Sol F n B) : Sol F n (DualNumber B) where
  w := inl P.w + inr D.w
  δ v g i := inl (P.δ v g i) + inr (D.δ v g i)
  t j := inl (P.t j) + inr (D.t j)
  c v g := DerivationElement.dn (P.c v g) (D.c v g)
  x g := DerivationElement.dn (P.x g) (D.x g)
  η v i := inl (P.η v i) + inr (D.η v i)
  j v := DerivationElement.dn (P.j v) (D.j v)

structure FixesLoc (D : Sol F n B) : Prop where
  w : D.w = 0
  δ : ∀ v g i, D.δ v g i = 0
  t : ∀ j, D.t j = 0
  c : ∀ v g, D.c v g = ⟨0, 0⟩

structure IsTanSol (S : F.Lev) (P D : Sol F n B) : Prop where
  fixes : FixesLoc D
  sol : IsSol S (Sol.dn P D)

theorem tan_iff : ∀ [IsCNL B] (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f], sols O n S ≤ RingHom.ker f →
  ∀ d : 𝒰 O F n →ₗ[O] B, (∀ a b, d (a * b) = f a * d b + f b * d a) →
    (d ∈ Tan f (sols O n S ∪ Set.range (toLoc O F n)) ↔ IsTanSol S ((uS O F n).map f) ((uS O F n).map d)) := by
  intro _ f _ hle d hder
  have := isLocalHom_algebraMap_of_ser f
  have := isCNL_dualNumber₂ (B := B)
  have := isLocalHom_algebraMap_dual (O := O) (B := B)
  have d1 : d 1 = 0 := by have h := hder 1 1; simpa using h
  let φ := dualHom f d hder
  have hφ : IsLocalHom φ := ⟨fun a h => by simpa [φ, dualHom_apply] using isUnit_dual_iff.1 h⟩
  have dn : (uS O F n).map φ = Sol.dn ((uS O F n).map f) ((uS O F n).map d) := by
    ext <;> simp [φ, dualHom_apply, Sol.dn, DerivationElement.dn, El.map]
  have sl := sols_le_ker (S := S) φ
  rw [dn] at sl
  have co (a : LCo F n) : toLoc O F n (Ser.X O a) = (uS O F n).toLoc.co a := by
    have h := loc_co_map (toLoc O F n).toRingHom (uL O F n) a
    rw [show (uL O F n).co a = Ser.X O a from loc_co_of _ a] at h
    exact h.symm.trans (congrArg (fun P : Loc F n _ => P.co a) (map_toLoc (O := O)))
  constructor
  · intro hd
    refine ⟨?_, sl.1 fun a ha => ?_⟩
    · have k (r) : d (toLoc O F n r) = 0 := hd.2 _ (.inr ⟨r, rfl⟩)
      have e : (uS O F n).toLoc.map d = ((uL O F n).map fun r => d (toLoc O F n r)) := by
        rw [← map_toLoc (O := O)]; rfl
      have z : (uS O F n).toLoc.map d = (uL O F n).map fun _ => 0 := by rw [e]; simp only [k]
      exact ⟨congrArg (fun P : Loc F n B => P.w) z, fun v g i => congrArg (fun P : Loc F n B => P.δ v g i) z,
        fun j => congrArg (fun P : Loc F n B => P.t j) z,
        fun v g => (congrArg (fun P : Loc F n B => P.c v g) z).trans (by ext <;> simp [El.map])⟩
    · ext
      · simpa [φ, dualHom_apply] using hle ha
      · simpa [φ, dualHom_apply] using hd.2 a (.inl ha)
  · rintro ⟨fx, sol⟩
    refine ⟨hder, ?_⟩
    rintro a (ha | ⟨r, rfl⟩)
    · have := congrArg snd (sl.2 sol ha)
      simpa [φ, dualHom_apply] using this
    · have : IsLocalHom (toLoc O F n) := Ser.isLocalHom_ser _
      have : IsLocalHom (f.comp (toLoc O F n)) := ⟨fun a h =>
        IsLocalHom.map_nonunit (f := toLoc O F n) a <| IsLocalHom.map_nonunit (f := f) _ h⟩
      have m : d ∘ₗ (toLoc O F n).toLinearMap ∈ Tan (f.comp (toLoc O F n)) ∅ :=
        ⟨fun a b => by simp [hder], fun _ h => h.elim⟩
      have z : (uS O F n).toLoc.map d = (uS O F n).toLoc.map fun _ => 0 := by
        ext
        · exact fx.w
        · exact fx.δ _ _ _
        · exact fx.t _
        · exact congrArg (fun g : El n B => g.y _ _) (fx.c _ _)
        · exact congrArg (fun g : El n B => g.e _) (fx.c _ _)
      exact Ideal.mem_bot.1 <| Ser.tan_mem _ m (I := ⊥) (fun a => Ideal.mem_bot.2 <| by
        simpa [co] using loc_congr d.toAddMonoidHom 0 (by simpa using d1) _ z a) r

theorem exists_tan : ∀ [IsCNL B] (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f], sols O n S ≤ RingHom.ker f →
  ∀ D : Sol F n B, IsTanSol S ((uS O F n).map f) D →
    ∃ d ∈ Tan f (sols O n S ∪ Set.range (toLoc O F n)), (uS O F n).map d = D := by
  intro _ f _ hle D hD
  have := isLocalHom_algebraMap_of_ser f
  have := isCNL_dualNumber₂ (B := B)
  have := isLocalHom_algebraMap_dual (O := O) (B := B)
  let P := (uS O F n).map f
  let Q := Sol.dn P D
  have eP : Q.map (fstHom O B B) = P := by ext <;> simp [Q, Sol.dn, DerivationElement.dn, El.map]
  have eD : Q.map snd = D := by ext <;> simp [Q, Sol.dn, DerivationElement.dn, El.map]
  have eX (a : SCo F n) : (uS O F n).co a = Ser.X O a := sol_co_of _ a
  have coP (a) : P.co a = f (Ser.X O a) := eX a ▸ sol_co_map f.toRingHom (uS O F n) a
  have coQ (a) : (Q.co a).fst = P.co a := by
    rw [← eP]; exact (sol_co_map (fstHom O B B).toRingHom Q a).symm
  have m (a) : Q.co a ∈ maximalIdeal (DualNumber B) := fun h => by
    have h := isUnit_dual_iff.1 h
    rw [coQ, coP] at h
    exact Ser.X_mem a (IsLocalHom.map_nonunit (f := f) _ h)
  let φ := Q.hom O
  have hQ : (uS O F n).map φ = Q := Sol.map_hom m
  have hX (a) : φ (Ser.X O a) = Q.co a := by
    rw [← eX, ← hQ]; exact (sol_co_map φ.toRingHom (uS O F n) a).symm
  have hφ : IsLocalHom φ := (Ser.isLocalHom_iff φ).2 fun a => hX a ▸ m a
  have hf : ((fstHom O B B).comp φ) = f := (Ser.hom_ext f _ fun a => by
    simp [hX, coQ, coP]).symm
  have hfa (a) : (φ a).fst = f a := DFunLike.congr_fun hf a
  let d : 𝒰 O F n →ₗ[O] B := ((TrivSqZeroExt.sndHom B B).restrictScalars O) ∘ₗ φ.toLinearMap
  have hd : (uS O F n).map d = D := by rw [← eD, ← hQ]; rfl
  have hder : ∀ a b, d (a * b) = f a * d b + f b * d a := fun a b => by
    simp [d, ← hfa, mul_comm]
  exact ⟨d, (tan_iff f hle d hder).2 (hd.symm ▸ hD), hd⟩

theorem tan_ext : ∀ [IsCNL B] (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] (s s' : Set (𝒰 O F n)) (d d' : 𝒰 O F n →ₗ[O] B),
  d ∈ Tan f s → d' ∈ Tan f s' → (uS O F n).map d = (uS O F n).map d' → d = d' := by
  intro _ f _ s s' d d' hd hd' h
  have := isLocalHom_algebraMap_of_ser f
  have d1 : d 1 = 0 := by have h := hd.1 1 1; simpa using h
  have d1' : d' 1 = 0 := by have h := hd'.1 1 1; simpa using h
  refine Ser.tan_ext _ hd hd' fun a => ?_
  rw [← show (uS O F n).co a = Ser.X O a from sol_co_of _ a]
  exact sol_congr d.toAddMonoidHom d'.toAddMonoidHom (d1.trans d1'.symm) _ h a

theorem isCNL_quotient_of_isPrime_of_sols_le : ∀ 𝔭 : Ideal (𝒰 O F n), 𝔭.IsPrime → sols O n S ≤ 𝔭 → IsCNL (𝒰 O F n ⧸ 𝔭) := by
  intro 𝔭 h𝔭 hle
  have : Nontrivial (𝒰 O F n ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h𝔭.ne_top
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

end ArtinAllFieldsProofs.DerivationTangentSolutions

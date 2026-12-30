import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.FiniteComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Find.GradedPieceDevissage
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory CochainComplex Sh Function
variable {L : Type} [Field L] {ι : Type*} [Monoid ι] {𝒵 : Set ι} {θ : ι → L}

theorem occ_or_occ_of_exact (ch : IsChr 𝒵 θ) {A B C : Type} [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B] [AddCommGroup C] [Module L C] {f : A →ₗ[L] B} {g : B →ₗ[L] C}
    (ex : Exact f g) {a : ι → A →ₗ[L] A} {b : ι → B →ₗ[L] B} {c : ι → C →ₗ[L] C} (hf : ∀ T x, f (a T x) = b T (f x)) (hg : ∀ T x, g (b T x) = c T (g x))
    (mul : ∀ T T' x, b (T * T') x = b T (b T' x)) : OccursAsMatrixCoefficient 𝒵 θ b → OccursAsMatrixCoefficient 𝒵 θ a ∨ OccursAsMatrixCoefficient 𝒵 θ c := by
  rintro ⟨v, ℓ, h⟩
  let s := Finsupp.linearCombination L fun T : 𝒵 => b T v
  by_cases! z : ∀ e, g (s e) = 0 → ℓ (s e) = 0
  · obtain ⟨φ, k⟩ := factor (g ∘ₗ s).surjective_rangeRestrict (ℓ ∘ₗ s) fun e h => z e congr($h.1)
    obtain ⟨φ, rfl⟩ := φ.exists_extend
    exact .inr ⟨g v, φ, fun T m => by simpa [s, hg, h T m] using k (.single ⟨T, m⟩ 1)⟩
  obtain ⟨e, z, n⟩ := z
  obtain ⟨x, k⟩ := (ex _).1 z
  refine .inl ⟨x, (ℓ (s e))⁻¹ • ℓ ∘ₗ f, fun T m => ?_⟩
  have : ℓ (b T (s e)) = θ T * ℓ (s e) := LinearMap.congr_fun (f := ℓ ∘ₗ b T ∘ₗ s) (g := θ T • ℓ ∘ₗ s)
    (by ext U; simp [s, ← mul, h _ (ch.mul T m U U.2).1, h U U.2, (ch.mul T m U U.2).2]) e
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hf, k, this, smul_eq_mul]; field_simp

variable {Y Y' Y'' : ArtinAllFields.OperatorCalculus.Cx L} {a : ι → (Y ⟶ Y)} {b : ι → (Y' ⟶ Y')}

variable (𝒵 θ a) in
structure Has : Prop where
  out : ∃ d, OccursAsMatrixCoefficient 𝒵 θ fun T => hmap (a T) d

theorem hm {f g : Y ⟶ Y'} (h : ArtinAllFields.OperatorCalculus.Htpy f g) (d) : hmap f d = hmap g d := congrArg ModuleCat.Hom.hom (h.some.homologyMap_eq d)

theorem hmap_hmap_comm_of_htpy {f : Y ⟶ Y'} {a b} (h : ArtinAllFields.OperatorCalculus.Htpy (a ≫ f) (f ≫ b)) (d x) : hmap f d (hmap a d x) = hmap b d (hmap f d x) := by rw [← homologyMap_comp_apply₂, hm h, homologyMap_comp_apply₂]

theorem Has.eqv : Has 𝒵 θ a → RankInduction₂.InductionComplexes.Eqv a b → Has 𝒵 θ b := fun ⟨d, v, ℓ, h⟩ ⟨e, k, _⟩ =>
  ⟨d, hmap e.hom d v, ℓ ∘ₗ hmap e.inv d, fun T m => by
    rw [LinearMap.comp_apply, ← hmap_hmap_comm_of_htpy (k T), ← homologyMap_comp_apply₂, hm ⟨e.homotopyHomInvId⟩, homologyMap_id_eq_one]; exact h T m⟩

theorem not_has (ch : IsChr 𝒵 θ) {f : Y ⟶ Y'} (he : IsHomotopyEquivalence f) {c : ι → (mappingCone f ⟶ mappingCone f)} : ¬ Has 𝒵 θ c := by
  rintro ⟨d, v, ℓ, h⟩
  obtain ⟨e, rfl⟩ := he
  have z := hm ((HomotopyCategory.isZero_quotient_obj_iff (mappingCone e.hom)).1 (Pretriangulated.Triangle.isZero₃_of_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished e.hom) (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom)) d
  obtain rfl : v = 0 := by simpa [hmap] using LinearMap.congr_fun z v
  simpa [ch.one.2] using h 1 ch.one.1

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)]

def cone {π π' : Sh.Tower N K R} (f : ∀ i, π i ⟶ π' i) : Sh.Tower N K R := fun i => mappingCone (f i)

variable (p) in
structure Thick (T : Set (ArtinAllFields.Cx.Pl K)) (P : Sh.Tower N K R → Prop) : Prop where
  isog : ∀ {π π' : Sh.Tower N K R}, IsTower T π → IsTower T π' → ∀ (f : ∀ i, π i ⟶ π' i) (c : ℕ), (∀ i, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) (f i)) → (P π → P π') ∧ ¬ P (cone f)
  tri : ∀ {π π' : Sh.Tower N K R} (f : ∀ i, π i ⟶ π' i), P π' → P π ∨ P (cone f)

theorem thick_of (ch : IsChr 𝒵 θ) {T} (F G : Sh.Tower N K R ⥤ Sh.Tower N K R) (H : Sh.Tower N K R ⥤ ArtinAllFields.OperatorCalculus.Cx L) (o : ι → CategoryTheory.End H) (mul : ∀ T T', o (T * T') = o T * o T')
    (hF : ∀ (π π' : Sh.Tower N K R) (f : π ⟶ π'), Nonempty (F.obj (cone f) ≅ cone (F.map f))) (hG : ∀ (π π' : Sh.Tower N K R) (f : π ⟶ π'), Nonempty (G.obj (cone f) ≅ cone (G.map f)))
    (hH : ∀ (π π' : Sh.Tower N K R) (f : π ⟶ π'), ∃ e : H.obj (fun i => mappingCone (f i)) ≅ mappingCone (H.map f), Carries e.hom (fun T => (o T).app _) fun T => mappingCone.map _ _ _ _ ((o T).naturality f))
    (he : ∀ π π' : Sh.Tower N K R, IsTower T π → IsTower T π' → ∀ (f : π ⟶ π') (c : ℕ), (∀ i, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) (f i)) → IsHomotopyEquivalence ((F ⋙ G ⋙ H).map f)) :
    Thick p T fun π => Has 𝒵 θ fun T => (Functor.whiskerLeft (F ⋙ G) (o T)).app π := by
  have k {π π' : Sh.Tower N K R} (f : π ⟶ π') : (Has 𝒵 θ fun T => (o T).app (G.obj (F.obj (cone f)))) ↔ Has 𝒵 θ fun T => mappingCone.map _ _ _ _ ((o T).naturality (G.map (F.map f))) := by
    obtain ⟨e, c⟩ := hH _ _ (G.map (F.map f))
    have a := RankInduction₂.InductionComplexes.Eqv.iso (H.mapIso (G.mapIso (hF _ _ f).some ≪≫ (hG _ _ _).some)) fun T => ((o T).naturality _).symm
    have b := RankInduction₂.InductionComplexes.Eqv.iso e c
    exact ⟨fun h => (h.eqv a).eqv b, fun h => (h.eqv b.symm).eqv a.symm⟩
  refine ⟨fun s t f c q => ⟨fun h => h.eqv (.of (he _ _ s t f c q) fun T => ((o T).naturality _).symm), fun h => not_has ch (he _ _ s t f c q) ((k f).1 h)⟩, fun f ⟨d, h⟩ => ?_⟩
  obtain ⟨u, v, sq, ex⟩ := RankInduction₂.InductionComplexes.tri_cone (H.map (G.map (F.map f))) fun T => (o T).naturality _
  obtain ⟨_, -, ex, -⟩ := ex d
  exact (occ_or_occ_of_exact ch (f := hmap u d) (g := hmap v d) ex (fun T => hmap_hmap_comm_of_htpy (sq T).1 d) (fun T => hmap_hmap_comm_of_htpy (sq T).2 d) (fun T T' x => by simp only [mul, ← homologyMap_comp_apply₂]; rfl) h).imp
    (⟨d, ·⟩) fun h => (k f).2 ⟨d, h⟩

attribute [local irreducible] patch patchOp Num.sharp in
theorem thick [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} [∀ j, Algebra ℤ_[p] (R j)] {V : An.Places p D.K} {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* L}
    (ok : y.Ok) (ae : FactorsThroughGerm x) (un : IsUnit (p : L)) (le : V.set ⊆ ArtinAllFields.Cx.wild p _) {𝒵} {θ : D.Ops N S R → L} (ch : IsChr 𝒵 θ) :
    Thick p V.set fun π => Has 𝒵 θ fun T => (op V y x T).app π := by
  refine thick_of ch (D.blkWild y (blk N V)) (D.sharp y) (D.cx S x ⊥) (D.op x ⊥) (fun _ _ => patchOp_mul ..)
    (fun _ _ f => ⟨Pi.isoMk fun i => mappingCone.mapHomologicalComplexIso (f i) (Sh.par D.X (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ y i) (blk N V))⟩) (fun _ _ => RankInduction₂.InductionComplexes.sharp_cone D y)
    (fun _ _ f => (patch_cone D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) ⊥ f).imp fun _ h => h.2) fun _ _ s t f c q => ?_
  obtain ⟨k, -, i⟩ := D.blockComplex_isogeny (B := blk N V) ok ae (.inl rfl) le s t (f := f) (u := p ^ c) (.of_forall q)
  exact i.isHomotopyEquivalence_of_isog_of_isUnit (by rw [map_pow, map_natCast]; exact (un.pow _).pow _)

end ArtinAllFields.EF.An.Find.GradedPieceDevissage

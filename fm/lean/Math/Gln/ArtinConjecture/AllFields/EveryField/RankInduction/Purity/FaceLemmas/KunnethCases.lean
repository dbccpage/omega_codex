import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
variable {L V : Type} [AddCommGroup V] [Module k V] [Nontrivial V]

variable (f) in
def OnFaceBlocks (e e' b : ℕ) (t : Test) (s : Bool) (T : L → 𝔱.𝔫.Ops (n + 1) S (Sh.TruncatedStageRing ν.Λ)) (ρ : L → Module.End k V) : Prop :=
  (t = .ord → SubKer (𝔱.𝔫.ordinaryRestriction (f.comp (Sh.lim _)) ν.y.st (𝔱.𝔫.faces e e' S {s}) (𝔱.𝔫.faces e e' S ∅)) (fun l => 𝔱.𝔫.patchedOperatorEnd _ _ (T l) _) ρ) ∧
  (t ≠ .ord → ∃ h : b + D.N ≤ n + 1, SubKer (Y := (𝔱.𝔫.bcx (f.comp (Sh.lim _)) (𝔱.𝔫.faces e e' S {s}) ν.y.st (block 𝔱 h)).obj (ν.test b t))
    (Y' := (𝔱.𝔫.bcx (f.comp (Sh.lim _)) (𝔱.𝔫.faces e e' S ∅) ν.y.st (block 𝔱 h)).obj (ν.test b t))
    ((Sh.patchRes _ _ _ _ (𝔱.𝔫.faces_mono (Set.empty_subset {s}))).app (ν.test b t)) (fun l => (𝔱.𝔫.blockPatchedOperator _ _ (T l) _ _).app _) ρ)

private theorem numbered_map₂ {A B : Type} [CommRing A] [CommRing B] {y : Sh.Datum n A S} (h : y.Numbered) (φ : A →+* B) : (y.map φ).Numbered :=
  ⟨fun v => funext fun i => by simp [Sh.Datum.map, h.s, Sh.esym], fun v i => by simp [Sh.Datum.map, h.τ, Sh.Datum.poly, Polynomial.eval_finsetSum]⟩

section
open ArtinAllFields.OperatorCalculus (tens)
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct R →+* A) (f : A →+* k) (y : Sh.Datum n (Sh.StageRingProduct R) S)

private theorem exists_patchFunctor_baseChange_iso : ∃ e : ∀ Y, (tens f).cx.obj ((Sh.patchingFunctor x).obj Y) ≅ (Sh.patchingFunctor (f.comp x)).obj Y,
    ∀ {Y Z} (φ : Y ⟶ Z), (tens f).cx.map ((Sh.patchingFunctor x).map φ) ≫ (e Z).hom = (e Y).hom ≫ (Sh.patchingFunctor (f.comp x)).map φ :=
  (Sh.nonempty_patF_comp_tens_iso x f).elim fun e => ⟨e.app, fun φ => e.hom.naturality φ⟩

private theorem exists_ordinaryComplex_baseChange_iso : ∃ e : ∀ 𝒜, (tens f).cx.obj (𝔫.patchedFlagComplex x 𝒜 y) ≅ 𝔫.patchedFlagComplex (f.comp x) 𝒜 y,
    (∀ 𝒜, Sh.Carries (e 𝒜).hom (fun T => (tens f).cx.map (𝔫.patchedOperatorEnd x 𝒜 T y)) fun T => 𝔫.patchedOperatorEnd (f.comp x) 𝒜 T y) ∧
    ∀ 𝒜 𝒜', (tens f).cx.map (𝔫.ordinaryRestriction x y 𝒜 𝒜') ≫ (e 𝒜').hom = (e 𝒜).hom ≫ 𝔫.ordinaryRestriction (f.comp x) y 𝒜 𝒜' := by
  obtain ⟨e, h⟩ := exists_patchFunctor_baseChange_iso x f
  unfold Sh.Num.ordinaryRestriction Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex
  exact ⟨fun _ => e _, fun _ _ => h _, fun _ _ => h _⟩

private theorem exists_iso_baseChange_patchRes (B : Sh.Blk n a 𝔫.K) (π) : ∃ e : ∀ 𝒜, (tens f).cx.obj ((𝔫.bcx x 𝒜 y B).obj π) ≅ (𝔫.bcx (f.comp x) 𝒜 y B).obj π,
    (∀ 𝒜, Sh.Carries (e 𝒜).hom (fun T => (tens f).cx.map ((𝔫.blockPatchedOperator x 𝒜 T y B).app π)) fun T => (𝔫.blockPatchedOperator (f.comp x) 𝒜 T y B).app π) ∧
    ∀ 𝒜 𝒜' (le : 𝒜' ≤ 𝒜), (tens f).cx.map ((Sh.patchRes 𝔫.X (𝔫.lev S) x (fun i => Sh.parRel 𝔫.X (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i) B) le).app π) ≫ (e 𝒜').hom =
      (e 𝒜).hom ≫ (Sh.patchRes 𝔫.X (𝔫.lev S) (f.comp x) (fun i => Sh.parRel 𝔫.X (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i) B) le).app π := by
  obtain ⟨e⟩ := Sh.nonempty_patF_comp_tens_iso x f
  obtain ⟨e, h⟩ : ∃ e : ∀ F : Sh.Tower a 𝔫.K R ⥤ _, (tens f).cx.obj ((F ⋙ Sh.patchingFunctor x).obj π) ≅ (F ⋙ Sh.patchingFunctor (f.comp x)).obj π, ∀ {F G} (φ : F ⟶ G),
      (tens f).cx.map ((Functor.whiskerRight φ (Sh.patchingFunctor x)).app π) ≫ (e G).hom = (e F).hom ≫ (Functor.whiskerRight φ (Sh.patchingFunctor (f.comp x))).app π :=
    ⟨fun F => e.app (F.obj π), fun φ => e.hom.naturality (φ.app π)⟩
  unfold Sh.patchRes Sh.Num.blockPatchedOperator Sh.patchOp Sh.Num.bcx Sh.patch
  exact ⟨fun _ => e _, fun _ _ => h _, fun _ _ _ => h _⟩

variable [ArtinSoluble.CA.IsCNL A] {x f} {y : Sh.Datum (a + 1 + (a' + 1)) (Sh.StageRingProduct R) S} {y₁ : Sh.Datum (a + 1) (Sh.StageRingProduct R) S} {y₂ : Sh.Datum (a' + 1) (Sh.StageRingProduct R) S}
  (lim : Pat.IsLim Pat.StageUltrafilter₃ x) (ok : y.Ok) (ok₁ : y₁.Ok) (ok₂ : y₂.Ok) (sum : y.IsSum y₁ y₂) (un : p * f (x y.disc) ≠ 0) (s : Bool)
  (T : L → 𝔫.Ops (a + 1 + (a' + 1)) S R) (ρ : L → Module.End k V)
include lim ok ok₁ ok₂ sum un

private theorem in_ord (H : SubKer (𝔫.ordinaryRestriction (f.comp x) y (𝔫.faces (a + 1) (a' + 1) S {s}) (𝔫.faces (a + 1) (a' + 1) S ∅)) (fun l => 𝔫.patchedOperatorEnd (f.comp x) (𝔫.faces (a + 1) (a' + 1) S {s}) (T l) y) ρ) :
    FibreComplexes.InProd (f.comp x) s (𝔫.ordinaryCentralChars y₁) (𝔫.ordinaryCentralChars y₂) (𝔫.patchedOperatorEnd (f.comp x) ⊥ · y₁) (𝔫.patchedOperatorEnd (f.comp x) ⊥ · y₂) T ρ := by
  obtain ⟨ε, fa⟩ := 𝔫.face_ord lim ok ok₁ ok₂ sum s
  obtain ⟨e, c, sq⟩ := exists_ordinaryComplex_baseChange_iso 𝔫 x f y
  obtain ⟨e₁, c₁, -⟩ := exists_ordinaryComplex_baseChange_iso 𝔫 x f y₁
  obtain ⟨e₂, c₂, -⟩ := exists_ordinaryComplex_baseChange_iso 𝔫 x f y₂
  have sq := sq (𝔫.faces (a + 1) (a' + 1) S {s}) (𝔫.faces (a + 1) (a' + 1) S ∅)
  have c (l) := c (𝔫.faces (a + 1) (a' + 1) S {s}) (T l)
  exact (FibreComplexes.inProd (T := T) fa un H (e _) (e _) (e₁ ⊥) (e₂ ⊥) sq c (c₁ ⊥) (c₂ ⊥) :)

private theorem in_blk (B : Sh.Blk (a + 1 + (a' + 1)) n 𝔫.K) (le : B.V ⊆ ArtinAllFields.Cx.wild p _) {π : Sh.Tower n 𝔫.K R} (tw : Sh.IsTower B.V π) (sl : Sh.IsSlope p B.V (p ^ c) π)
    (H : SubKer (Y := (𝔫.bcx (f.comp x) (𝔫.faces (a + 1) (a' + 1) S {s}) y B).obj π) (Y' := (𝔫.bcx (f.comp x) (𝔫.faces (a + 1) (a' + 1) S ∅) y B).obj π)
      ((Sh.patchRes _ _ _ _ (𝔫.faces_mono (Set.empty_subset {s}))).app π) (fun l => (𝔫.blockPatchedOperator _ _ (T l) _ _).app _) ρ) :
    (∀ B' : Sh.Blk (a + 1) n 𝔫.K, B'.V = B.V → (∀ v, B.o v = B'.o v) →
      FibreComplexes.InProd (f.comp x) s (𝔫.blockCentralChars y₁ B' π) (𝔫.ordinaryCentralChars y₂) (fun X => (𝔫.blockPatchedOperator (f.comp x) ⊥ X y₁ B').app π) (𝔫.patchedOperatorEnd (f.comp x) ⊥ · y₂) T ρ) ∧
    ∀ B' : Sh.Blk (a' + 1) n 𝔫.K, B'.V = B.V → (∀ v, B.o v = a + 1 + B'.o v) →
      FibreComplexes.InProd (f.comp x) s (𝔫.ordinaryCentralChars y₁) (𝔫.blockCentralChars y₂ B' π) (𝔫.patchedOperatorEnd (f.comp x) ⊥ · y₁) (fun X => (𝔫.blockPatchedOperator (f.comp x) ⊥ X y₂ B').app π) T ρ := by
  obtain ⟨e, c, sq⟩ := exists_iso_baseChange_patchRes 𝔫 x f y B π
  have sq := sq (𝔫.faces (a + 1) (a' + 1) S {s}) (𝔫.faces (a + 1) (a' + 1) S ∅) (𝔫.faces_mono (Set.empty_subset {s}))
  have c (l) := c (𝔫.faces (a + 1) (a' + 1) S {s}) (T l)
  refine ⟨fun B' v o => ?_, fun B' v o => ?_⟩
  · obtain ⟨ε, fa⟩ := 𝔫.face_left lim ok ok₁ ok₂ sum s (B := B) le tw sl (B' := B') (by rw [v]) fun v _ => o v
    obtain ⟨e₁, c₁, -⟩ := exists_iso_baseChange_patchRes 𝔫 x f y₁ B' π
    obtain ⟨e₂, c₂, -⟩ := exists_ordinaryComplex_baseChange_iso 𝔫 x f y₂
    exact (FibreComplexes.inProd (T := T) fa un H (e _) (e _) (e₁ ⊥) (e₂ ⊥) sq c (c₁ ⊥) (c₂ ⊥) :)
  · obtain ⟨ε, fa⟩ := 𝔫.face_right lim ok ok₁ ok₂ sum s (B := B) le tw sl (B' := B') (by rw [v]) fun v _ => o v
    obtain ⟨e₁, c₁, -⟩ := exists_ordinaryComplex_baseChange_iso 𝔫 x f y₁
    obtain ⟨e₂, c₂, -⟩ := exists_iso_baseChange_patchRes 𝔫 x f y₂ B' π
    exact (FibreComplexes.inProd (T := T) fa un H (e _) (e _) (e₁ ⊥) (e₂ ⊥) sq c (c₁ ⊥) (c₂ ⊥) :)
end

theorem OnFaceBlocks.inProd (dp : S.IsDeep) {ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)} {f : OO ν.Λ →+* k} (ω : NumberedSubdatum ν 0 a w) (ω' : NumberedSubdatum ν (a + 1) a' (!w)) {t s T} {ρ : L → Module.End k V}
    (H : OnFaceBlocks f (a + 1) (a' + 1) ((bif w then 0 else a + 1) + b) t s T ρ) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (fit : t = .ord ∨ b + 2 * D.b ≤ bif w then a else a') :
    ∃ Y op 𝒵 Y' op' 𝒵', ω.IsFac f b (bif w then t else .ord) Y op 𝒵 ∧ ω'.IsFac f b (bif w then .ord else t) Y' op' 𝒵' ∧
      FibreComplexes.InProd (f.comp (Sh.lim _)) s 𝒵 𝒵' op op' T ρ := by
  have : ArtinSoluble.CA.IsCNL (OO ν.Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) from {}
  have lim : Pat.IsLim (Λ := OO ν.Λ) Pat.StageUltrafilter₃ (Sh.lim ν.Λ) := Sh.isLim_lim _
  have sum : Sh.Datum.IsSum (n := a + 1) (n' := a' + 1) ν.y.st ω.y.st ω'.y.st := by
    refine ⟨funext (Fin.addCases (m := a + 1) (n := a' + 1) (fun i => ?_) fun i => ?_), numbered_map₂ ν.nb _, ω.nb, ω'.nb⟩
    · rw [Fin.append_left]
      exact congrArg (MonoidHom.comp _) ((ω.δ i).trans (congrArg ν.y.δ (Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (zero_add _))))).symm
    · rw [Fin.append_right]
      exact congrArg (MonoidHom.comp _) ((ω'.δ i).trans (congrArg ν.y.δ (a₂ := Fin.natAdd (a + 1) i) (Fin.ext (Nat.mod_eq_of_lt (Fin.natAdd (a + 1) i).2)))).symm
  obtain rfl | ne := eq_or_ne t .ord
  · have I := in_ord (A := OO ν.Λ) (f := f) 𝔱.𝔫 lim (ν.ok dp).1 ω.ok ω'.ok sum un s T ρ
    have I := I (H.1 rfl)
    rw [Bool.cond_self]
    exact ⟨_, _, _, _, _, _, .ord, .ord, I⟩
  obtain ⟨h, H⟩ := H.2 ne
  have fit := Nat.succ_le_succ (fit.resolve_left ne)
  obtain ⟨tw, -, c, sl⟩ := ν.isTest (b := (bif w then 0 else a + 1) + b) dp t
  have I := in_blk (A := OO ν.Λ) (f := f) 𝔱.𝔫 lim (ν.ok dp).1 ω.ok ω'.ok sum un s T ρ (block 𝔱 h) 𝔱.V.set_le tw sl
  obtain ⟨I, J⟩ := I H
  cases w
  · replace fit : b + D.N ≤ a' + 1 := fit
    have I := J (block 𝔱 fit) rfl fun _ => rfl
    exact ⟨_, _, _, _, _, _, .ord, .blk ne rfl fit, I⟩
  · replace fit : b + D.N ≤ a + 1 := fit
    have I := I (block 𝔱 fit) rfl fun _ => zero_add _
    exact ⟨_, _, _, _, _, _, .blk ne rfl fit, .ord, I⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas

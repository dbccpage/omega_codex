import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
open Ch ArtinAllFields.SphereSpectrum
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {I : Type} [SmallCategory I]

@[reducible] def shiftDG (k : ℕ) (M : Type) [AddCommGroup M] [DifferentialGrading M] : DifferentialGrading M := ⟨d, fun n => DifferentialGrading.X (n - k)⟩

lemma isDifferentialGraded_shiftDG (k : ℕ) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) : @IsDifferentialGraded R M _ _ _ (shiftDG k M) := by
  obtain ⟨a, b⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top h.piece).1 h.internal
  refine @IsDifferentialGraded.mk R M _ _ _ (shiftDG k M) h.d_smul (fun r _ _ m => h.smul_mem r m) h.dd (fun {n x} m => ?_) ?_ fun n hn => h.neg _ (by omega)
  · have := h.d_mem (n := n - k) m
    rwa [sub_right_comm] at this
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (h.piece ∘ Equiv.subRight (k : ℤ))).2
      ⟨a.comp (Equiv.injective _), (Equiv.iSup_comp (Equiv.subRight (k : ℤ))).trans b⟩

def shObj (k : ℕ) (X : Cx p I) : Cx p I :=
  @Cx.mk p I _ X.M X.grp X.mod (fun i => shiftDG k (X.M i)) (fun i => isDifferentialGraded_shiftDG k (X.isDG i)) X.map
    (fun φ => @IsHom.mk _ _ _ (shiftDG k _) _ (shiftDG k _) _ _ (fun n x m => by
      have := (X.isHom φ).deg (n := n - k) m
      rw [add_zero] at this ⊢
      exact this) (X.isHom φ).comm) X.map_id X.map_comp

section
variable {X Y : Cx p I} (k : ℕ) (e e' : ℤ) {f : ∀ i, X.M i → Y.M i}

lemma mem_cast {M : Type} [AddCommGroup M] [DifferentialGrading M] {x : M} {m n : ℤ} (h : x ∈ DifferentialGrading.X m) (e : m = n) : x ∈ DifferentialGrading.X n := e ▸ h

lemma isNat_shift_right (s : e' = e + k) : IsNat (𝟭 I) X (shObj k Y) e' f ↔ IsNat (𝟭 I) X Y e f :=
  ⟨fun h => ⟨h.add, fun i n _ m => mem_cast (M := Y.M i) (m := n + e' - k) (h.deg i m) (by omega), h.nat⟩,
    fun h => ⟨h.add, fun i n _ m => mem_cast (M := Y.M i) (n := n + e' - k) (h.deg i m) (by omega), h.nat⟩⟩

lemma isNat_shift_left (s : e = e' + k) : IsNat (𝟭 I) (shObj k X) Y e' f ↔ IsNat (𝟭 I) X Y e f :=
  ⟨fun h => ⟨h.add, fun i n _ m => mem_cast (M := Y.M i)
      (h.deg i (n := n + k) (mem_cast (M := X.M i) (n := n + k - k) m (by omega))) (by omega), h.nat⟩,
    fun h => ⟨h.add, fun i n _ m => mem_cast (M := Y.M i) (h.deg i (n := n - k) m) (by omega), h.nat⟩⟩

lemma isMap_shift_right (s : e' = e + k := by omega) : IsMap (𝟭 I) X (shObj k Y) e' f ↔ IsMap (𝟭 I) X Y e f :=
  ⟨fun h => ⟨(isNat_shift_right k e e' s).1 h.1, h.2⟩, fun h => ⟨(isNat_shift_right k e e' s).2 h.1, h.2⟩⟩

lemma isMap_shift_left (s : e = e' + k := by omega) : IsMap (𝟭 I) (shObj k X) Y e' f ↔ IsMap (𝟭 I) X Y e f :=
  ⟨fun h => ⟨(isNat_shift_left k e e' s).1 h.1, h.2⟩, fun h => ⟨(isNat_shift_left k e e' s).2 h.1, h.2⟩⟩

lemma null_shift_right (s : e' = e + k := by omega) : Null (𝟭 I) X (shObj k Y) e' f ↔ Null (𝟭 I) X Y e f :=
  exists_congr fun _ => and_congr (isNat_shift_right k _ _ (by omega)) Iff.rfl

lemma null_shift_left (s : e = e' + k := by omega) : Null (𝟭 I) (shObj k X) Y e' f ↔ Null (𝟭 I) X Y e f :=
  exists_congr fun _ => and_congr (isNat_shift_left k _ _ (by omega)) Iff.rfl
end

def sh (k : ℕ) : Cx p I ⥤ Cx p I where
  obj := shObj k
  map f := ⟨f.fn, (isMap_shift_left k k 0).2 ((isMap_shift_right k 0 k).2 f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def toSh (k : ℕ) (X : Cx p I) (i : I) (x : X.M i) : (shObj k X).M i := x
lemma isMap_toSh (k : ℕ) (X : Cx p I) : IsMap (𝟭 I) X (shObj k X) k (toSh k X) := (isMap_shift_right k 0 k).2 (IsDiagramQuasiIso.id X).1
lemma quasiIso_toShift (k : ℕ) (X : Cx p I) (i : I) : IsQuasiIsomorphism (toSh k X i) := ⟨((IsDiagramQuasiIso.id X).2 i).1, ((IsDiagramQuasiIso.id X).2 i).2⟩

def shX (k : ℕ) (X : Cx p I) (n : ℤ) : ((cochain p I).obj (shObj k X)).X n ≅ ((cochain p I).obj X).X (n + k) :=
  NatIso.ofComponents (fun i => (LinearEquiv.ofEq ((X.isDG i).piece (-n - k)) ((X.isDG i).piece (-(n + k)))
    (by rw [neg_add'])).toModuleIso) fun _ => rfl

lemma shiftXIso_hom_comp_d (k : ℕ) (X : Cx p I) (n : ℤ) : (shX k X n).hom ≫ ((cochain p I).obj X).d (n + k) (n + 1 + k) =
    ((cochain p I).obj (shObj k X)).d n (n + 1) ≫ (shX k X (n + 1)).hom :=
  SphericalLifts.nat_ext fun i x => Subtype.ext ((SphericalLifts.gradedDifferential_val (X.isDG i) (a := n + k) (b := n + 1 + k) (by omega) _).trans
    (SphericalLifts.gradedDifferential_val ((shObj k X).isDG i) (a := n) rfl x).symm)

set_option backward.defeqAttrib.useBackward true in
lemma nonempty_shiftIso {C A : Type*} [Category* C] [Category* A] [Preadditive A] (F G : C ⥤ CochainComplex A ℤ) (k : ℤ)
    (e : ∀ X n, (F.obj X).X n ≅ (G.obj X).X (n + k))
    (hd : ∀ X n, (e X n).hom ≫ (G.obj X).d (n + k) (n + 1 + k) = (F.obj X).d n (n + 1) ≫ (e X (n + 1)).hom)
    (hf : ∀ {X Y} (f : X ⟶ Y) n, (F.map f).f n ≫ (e Y n).hom = (e X n).hom ≫ (G.map f).f (n + k)) :
    Nonempty (F ≅ G ⋙ shiftFunctor _ k) := by
  refine ⟨NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents (fun n => (n * k).negOnePow • e X n) ?_) fun f => ?_⟩
  · rintro n _ rfl
    simp [hd, mul_add, Int.negOnePow_add, smul_smul, mul_comm]
  · ext n
    simp [hf]

variable (p I) in
lemma exists_shIso (k : ℕ) : ∃ e : ∀ X, (cxD p I).obj ((sh k).obj X) ≅ ((cxD p I).obj X)⟦(k : ℤ)⟧,
    ∀ {X Y} (f : X ⟶ Y), (cxD p I).map ((sh k).map f) ≫ (e Y).hom = (e X).hom ≫ ((cxD p I).map f)⟦(k : ℤ)⟧' := by
  obtain ⟨e⟩ := nonempty_shiftIso (sh k ⋙ cochain p I) (cochain p I) k (shX k) (shiftXIso_hom_comp_d k) fun _ _ => SphericalLifts.nat_ext fun _ _ => rfl
  have u : sh k ⋙ cxD p I ≅ cxD p I ⋙ shiftFunctor _ (k : ℤ) :=
    Functor.isoWhiskerRight e DerivedCategory.Q ≪≫ Functor.isoWhiskerLeft (cochain p I) (DerivedCategory.Q.commShiftIso (k : ℤ))
  exact ⟨u.app, fun f => u.hom.naturality f⟩

end ArtinAllFields.GammaSpaceModel.AdamsTower

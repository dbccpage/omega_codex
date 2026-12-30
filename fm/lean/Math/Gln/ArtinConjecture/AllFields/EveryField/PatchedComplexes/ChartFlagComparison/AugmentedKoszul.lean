import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
noncomputable section
namespace ArtinAllFields.EF.Sh.ChartFlagComparison
open CategoryTheory Limits CochainComplex
variable {R ι : Type} [CommRing R] {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {u : R}

section
variable [Linear R 𝒞] [Linear R 𝒟] {X Y Z : 𝒞} {f : X ⟶ Y}

variable (u f) in
def IsIsoUpToScalar : Prop := ∃ g, f ≫ g = u • 𝟙 _ ∧ g ≫ f = u • 𝟙 _

theorem IsIsoUpToScalar.inj (h : IsIsoUpToScalar u f) (z : Z ⟶ X) (e : z ≫ f = 0) : u • z = 0 := h.elim fun g h => by simpa [h.1] using e =≫ g
theorem IsIsoUpToScalar.surj (h : IsIsoUpToScalar u f) (z : Z ⟶ Y) : ∃ w, w ≫ f = u • z := h.elim fun g h => ⟨z ≫ g, by simp [h.2]⟩
theorem IsIsoUpToScalar.map (h : IsIsoUpToScalar u f) (F : 𝒞 ⥤ 𝒟) [F.Linear R] : IsIsoUpToScalar u (F.map f) := h.elim fun g h => ⟨F.map g, by simp [← F.map_comp, h.1, h.2]⟩

open Pretriangulated in
theorem five [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor 𝒞 n).Additive] [(CategoryTheory.shiftFunctor 𝒞 (1 : ℤ)).Linear R] [Pretriangulated 𝒞]
    {T T' : Triangle 𝒞} (φ : T ⟶ T') (h : T ∈ distTriang 𝒞) (h' : T' ∈ distTriang 𝒞) (a : IsIsoUpToScalar u φ.hom₁) (b : IsIsoUpToScalar u φ.hom₂) : IsIsoUpToScalar (u ^ 6) φ.hom₃ := by
  obtain ⟨s, hs⟩ : ∃ s, s ≫ φ.hom₃ = u ^ 3 • 𝟙 _ := by
    obtain ⟨x, hx⟩ := (a.map (CategoryTheory.shiftFunctor 𝒞 (1 : ℤ))).surj T'.mor₃
    obtain ⟨w, hw⟩ := T.coyoneda_exact₁ h (u • x) <| by
      rw [Linear.smul_comp]
      refine (b.map (CategoryTheory.shiftFunctor 𝒞 (1 : ℤ))).inj _ ?_
      rw [Category.assoc, ← Functor.map_comp, φ.comm₁, Functor.map_comp, ← Category.assoc, hx, Linear.smul_comp, comp_distTriang_mor_zero₃₁ _ h', smul_zero]
    obtain ⟨y', hy'⟩ := T'.coyoneda_exact₃ h' (u • u • 𝟙 _ - w ≫ φ.hom₃) <| by
      rw [Preadditive.sub_comp, Category.assoc, ← φ.comm₃, ← Category.assoc, ← hw]; simp [hx]
    obtain ⟨y, hy⟩ := b.surj y'
    refine ⟨u • w + y ≫ T.mor₂, ?_⟩
    rw [Preadditive.add_comp, Category.assoc, φ.comm₂, ← Category.assoc, hy, Linear.smul_comp, Linear.smul_comp, ← hy']; module
  have inj (z : T.obj₃ ⟶ T.obj₃) (e : z ≫ φ.hom₃ = 0) : u • u • u • z = 0 := by
    obtain ⟨y, hy⟩ := T.coyoneda_exact₃ h (u • z) <| by
      rw [Linear.smul_comp]
      exact (a.map (CategoryTheory.shiftFunctor 𝒞 (1 : ℤ))).inj _ (by rw [Category.assoc, φ.comm₃, ← Category.assoc, e, zero_comp])
    obtain ⟨x', hx'⟩ := T'.coyoneda_exact₂ h' (y ≫ φ.hom₂) (by rw [Category.assoc, ← φ.comm₂, ← Category.assoc, ← hy]; simp [e])
    obtain ⟨x, hx⟩ := a.surj x'
    simpa [hy, comp_distTriang_mor_zero₁₂ _ h] using b.inj (u • y - x ≫ T.mor₁) (by simp [hx', reassoc_of% hx]) =≫ T.mor₂
  refine ⟨u ^ 3 • s, ?_, by rw [Linear.smul_comp, hs]; module⟩
  rw [Linear.comp_smul]
  linear_combination (norm := module) inj (φ.hom₃ ≫ s - u ^ 3 • 𝟙 _) (by simp [hs])
end

section
variable {X Y X' Y' : ArtinAllFields.OperatorCalculus.Cx R} {f : X ⟶ Y} {f' : X' ⟶ Y'}
open HomotopyCategory

theorem isog_iff : Isog u f ↔ IsIsoUpToScalar u ((quotient _ _).map f) := by
  have k {X : ArtinAllFields.OperatorCalculus.Cx R} (a b : X ⟶ X) : ArtinAllFields.OperatorCalculus.Htpy a b ↔ (quotient _ _).map a = (quotient _ _).map b :=
    ⟨fun h => eq_of_homotopy _ _ h.some, fun h => ⟨homotopyOfEq _ _ h⟩⟩
  rw [IsIsoUpToScalar, (quotient _ _).map_surjective.exists]
  simp [Isog, k]

theorem isog_comp {v} {g : Y ⟶ Y'} (h : Isog u f) (k : Isog v g) : Isog (u * v) (f ≫ g) := by
  obtain ⟨a, h, h'⟩ := isog_iff.1 h
  obtain ⟨b, k, k'⟩ := isog_iff.1 k
  exact isog_iff.2 ⟨b ≫ a, by simp [h, k', reassoc_of% h', reassoc_of% k, smul_smul, mul_comm]⟩

theorem isog_iso (e : X ≅ Y) : Isog (1 : R) e.hom := ⟨e.inv, ⟨.ofEq (by simp)⟩, ⟨.ofEq (by simp)⟩⟩

theorem isog_right (h : Isog u f) (e : Y ≅ Y') : Isog u (f ≫ e.hom) := by simpa using isog_comp h (isog_iso e)

theorem isog_left (e : X' ≅ X) {g} (h : e.hom ≫ f = g) : Isog u g ↔ Isog u f :=
  ⟨fun k => by simpa [← h] using isog_comp (isog_iso e.symm) k, fun k => by simpa [h] using isog_comp (isog_iso e) k⟩

theorem isog_congr (a : X ≅ X') (b : Y ≅ Y') (e : a.hom ≫ f' = f ≫ b.hom) (h : Isog u f') : Isog u f := by
  simpa using isog_right ((isog_left a e).2 h) b.symm

theorem isog_cone {a b} (e : f ≫ b = a ≫ f') (ha : Isog u a) (hb : Isog u b) : Isog (u ^ 6) (mappingCone.map f f' a b e) :=
  isog_iff.2 (five ((quotient _ _).mapTriangle.map (mappingCone.triangleMap f f' a b e)) (mappingCone_triangleh_distinguished f)
    (mappingCone_triangleh_distinguished f') (isog_iff.1 ha) (isog_iff.1 hb))

theorem isog_kos [Fintype ι] {Z Z' : Kos ι (ModuleCat.{0} R)} (f : Z ⟶ Z') (h : Isog u f.1) : Isog (u ^ 6 ^ Fintype.card ι) (kos.map f) := by
  have (l : List ι) : Isog (u ^ 6 ^ l.length) ((Kos.cones l).map f).1 := by
    induction l with
    | nil => rw [List.length_nil, pow_zero, pow_one]; exact h
    | cons k l ih => rw [List.length_cons, pow_succ, pow_mul]; exact isog_cone (((Kos.cones l).map f).2 k) ih ih
  rw [← Finset.card_univ, ← Finset.length_toList]
  exact this _
end

abbrev Aug (Z : Kos ι 𝒞) (W : CochainComplex 𝒞 ℤ) := {g : Z.C ⟶ W // ∀ a, Z.U a ≫ g = 0}

variable {X Y W X' Y' W' : CochainComplex 𝒞 ℤ} {Z Z' : Kos ι 𝒞} (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive]

variable (Z) in
abbrev totKoszul : Kos ι (ModuleCat.{0} R) := ⟨(tot Φ).obj Z.C, fun a => (tot Φ).map (Z.U a), fun a b => by simp only [← Functor.map_comp, Z.comm a b]⟩

abbrev totAugmentation (g : Aug Z W) : Aug (totKoszul Z Φ) ((tot Φ).obj W) := ⟨(tot Φ).map g.1, fun a => by simp only [← Functor.map_comp, g.2, Functor.map_zero]⟩

def kosIso (e : Z.C ≅ Z'.C) (h : ∀ a, Z.U a ≫ e.hom = e.hom ≫ Z'.U a) : Z ≅ Z' :=
  ⟨⟨e.hom, h⟩, ⟨e.inv, fun a => (CommSq.mk (h a)).vert_inv.w⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

def isoC (e : Z ≅ Z') : Z.C ≅ Z'.C := ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩

variable (X W) in
def Low : Prop := ∀ i j, i < j → ∀ h : X.X j ⟶ W.X i, h = 0

variable [HasBinaryBiproducts 𝒞]

section
variable {f : X ⟶ Y} {g : Y ⟶ W} {f' : X' ⟶ Y'} {g' : Y' ⟶ W'} (h : f ≫ g = 0)

def dsc : mappingCone f ⟶ W := mappingCone.desc f 0 g (by simp [h])

theorem mappingCone_map_comp_dsc (h' : f' ≫ g' = 0) {a b c} (e : f ≫ b = a ≫ f') (k : b ≫ g' = g ≫ c) : mappingCone.map f f' a b e ≫ dsc h' = dsc h ≫ c := by
  ext i
  simpa [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map, dsc] using congr($(k).f i)

theorem tot_iso_comp_dsc (h' : (tot Φ).map f ≫ (tot Φ).map g = 0) : ((AsCone.std f).tot Φ).iso.hom ≫ dsc h' = (tot Φ).map (dsc h) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ((AsCone.std f).tot Φ).ext_X ?_ ?_
  · rw [HomologicalComplex.comp_f, reassoc_of% ((AsCone.std f).tot Φ).iso_hom.2 i _ rfl]
    refine tot_ext fun a b e => ?_
    simp [AsCone.std, AsCone.tot, dsc, totOf_mat_assoc e (show a - 1 + b = i by omega)]
    rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp]; simp
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← Category.assoc, AsCone.inr_iso]
    congr 1
    simp [AsCone.std, AsCone.tot, dsc, ← Functor.map_comp]

theorem Low.ext (l : Low X W) {a b : mappingCone f ⟶ W} (e : mappingCone.inr f ≫ a = mappingCone.inr f ≫ b) : a = b :=
  HomologicalComplex.hom_ext _ _ fun i => (AsCone.std f).ext_X ((l _ _ (by omega) _).trans (l _ _ (by omega) _).symm) congr($(e).f i)

theorem Low.zero (l : Low X W) (a : mappingCone f ⟶ W) : f ≫ mappingCone.inr f ≫ a = 0 := by
  change f ≫ (AsCone.std f).inr ≫ a = 0
  ext j
  have z (i j) (h : i < j) := l i j h ((AsCone.std f).inl j i ≫ a.f i)
  simp only [HomologicalComplex.comp_f, reassoc_of% (AsCone.std f).d (j - 1) j _ (by omega) rfl, Preadditive.add_comp, Category.assoc, ← a.comm,
    z j (j + 1) (by omega), reassoc_of% z (j - 1) j (by omega)]
  simp

theorem inr_map {a b} (e : f ≫ b = a ≫ f') : CommSq b (mappingCone.inr f) (mappingCone.inr f') (mappingCone.map f f' a b e) := ⟨by simp [mappingCone.map]⟩
end

def Aug.cone (g : Aug Z W) (k) : Aug ((Kos.cone k).obj Z) W :=
  ⟨dsc (g.2 k), fun a => (mappingCone_map_comp_dsc (g.2 k) (g.2 k) (c := 0) (Z.comm k a) (by simp [g.2])).trans comp_zero⟩

def Aug.cones (g : Aug Z W) : ∀ l, Aug ((Kos.cones l).obj Z) W
  | [] => g
  | k :: l => (cones g l).cone k

theorem Aug.nat (g : Aug Z W) (g' : Aug Z' W') (a : Z ⟶ Z') (b : W ⟶ W') (e : a.1 ≫ g'.1 = g.1 ≫ b) :
    ∀ l, ((Kos.cones l).map a).1 ≫ (g'.cones l).1 = (g.cones l).1 ≫ b
  | [] => e
  | k :: l => mappingCone_map_comp_dsc ((g.cones l).2 k) ((g'.cones l).2 k) (((Kos.cones l).map a).2 k) (nat g g' a b e l)

theorem Aug.isog_congr {Z Z' : Kos ι (ModuleCat.{0} R)} {W W'} (g : Aug Z W) {g' : Aug Z' W'} {l} (h : Isog u (g'.cones l).1) (a : Z.C ≅ Z'.C) (b : W ≅ W')
    (c : ∀ k, Z.U k ≫ a.hom = a.hom ≫ Z'.U k) (e : g.1 ≫ b.hom = a.hom ≫ g'.1) : Isog u (g.cones l).1 :=
  ChartFlagComparison.isog_congr (isoC ((Kos.cones l).mapIso (kosIso a c))) b (g.nat g' ⟨a.hom, c⟩ _ e.symm l) h

theorem Aug.isog_tot (g : Aug Z W) (l) : Isog u ((tot Φ).map (g.cones l).1) ↔ Isog u ((totAugmentation Φ g).cones l).1 := by
  suffices ∃ e : totKoszul ((Kos.cones l).obj Z) Φ ≅ (Kos.cones l).obj (totKoszul Z Φ), e.hom.1 ≫ ((totAugmentation Φ g).cones l).1 = (tot Φ).map (g.cones l).1 from
    this.elim fun e h => isog_left (isoC e) h
  induction l with
  | nil => exact ⟨.refl _, Category.id_comp _⟩
  | cons k l ih =>
    obtain ⟨e, h⟩ := ih
    have (Z : Kos ι 𝒞) (g : Aug Z W) : ∃ e : totKoszul ((Kos.cone k).obj Z) Φ ≅ (Kos.cone k).obj (totKoszul Z Φ), e.hom.1 ≫ ((totAugmentation Φ g).cone k).1 = (tot Φ).map (g.cone k).1 :=
      ⟨kosIso ((AsCone.std (Z.U k)).tot Φ).iso fun a => ((AsCone.std_hom (Z.comm k a)).tot Φ).iso ((totKoszul Z Φ).comm k a), tot_iso_comp_dsc Φ (g.2 k) ((totAugmentation Φ g).2 k)⟩
    obtain ⟨s, hs⟩ := this _ (g.cones l)
    have n := ((totAugmentation Φ (g.cones l)).nat _ e.hom (𝟙 _) (h.trans (Category.comp_id _).symm) [k]).trans (Category.comp_id _)
    exact ⟨s ≪≫ (Kos.cone k).mapIso e, (Category.assoc _ _ _).trans ((s.hom.1 ≫= n).trans hs)⟩

theorem Low.cones (h : Low Z.C W) : ∀ l, Low ((Kos.cones l).obj Z).C W
  | [] => h
  | k :: l => fun _ _ lt _ => (AsCone.std (((Kos.cones l).obj Z).U k)).ext_X ((cones h l _ _ (by omega) _).trans comp_zero.symm) ((cones h l _ _ lt _).trans comp_zero.symm)

theorem incl_comm (a) : ∀ l, CommSq (Z.U a) (Z.incl l) (Z.incl l) (((Kos.cones l).obj Z).U a)
  | [] => ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  | k :: l => (incl_comm a l).vert_comp (inr_map (((Kos.cones l).obj Z).comm k a))

theorem Low.exists_aug (h : Low Z.C W) {l} (all : ∀ a, a ∈ l) (f) : ∃ g : Aug Z W, (g.cones l).1 = f := by
  have z (a l) (m : a ∈ l) (f : _ ⟶ W) : Z.U a ≫ Z.incl l ≫ f = 0 := by
    induction m with
    | head l => exact (Z.U a ≫= Category.assoc _ _ _).trans (((incl_comm a l).w_assoc _).trans ((Z.incl l ≫= (h.cones l).zero f).trans comp_zero))
    | tail _ _ ih => exact (Z.U a ≫= Category.assoc _ _ _).trans (ih _)
  have e (g : Aug Z W) (l f) (e : g.1 = Z.incl l ≫ f) : (g.cones l).1 = f := by
    induction l with
    | nil => exact e.trans (Category.id_comp _)
    | cons k l ih => exact (h.cones l).ext (a := dsc ((g.cones l).2 k)) ((mappingCone.inr_desc ..).trans (ih _ (e.trans (Category.assoc _ _ _))))
  exact ⟨⟨_, fun a => z a l (all a) f⟩, e _ _ _ rfl⟩

theorem within_cones (h : Within 0 Z.C) : ∀ l : List ι, Within l.length ((Kos.cones l).obj Z).C
  | [] => h
  | _ :: l => fun i (lt : l.length + 1 < _) => (mappingCone.isZero_X_iff _ i).2 ⟨within_cones h l _ (by omega), within_cones h l _ (by omega)⟩

end ArtinAllFields.EF.Sh.ChartFlagComparison

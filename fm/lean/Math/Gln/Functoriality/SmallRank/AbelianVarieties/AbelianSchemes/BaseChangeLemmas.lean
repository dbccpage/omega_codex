import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
namespace AbS
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

@[simp] theorem Hom.coe_nsmul (n : ℕ) (φ : Hom X Y) :
    ((n • φ : Hom X Y) : Y.Pt X.f) = n • (φ : Y.Pt X.f) := AddSubgroup.coe_nsmul _ _ _
@[simp] theorem Hom.coe_zsmul (n : ℤ) (φ : Hom X Y) :
    ((n • φ : Hom X Y) : Y.Pt X.f) = n • (φ : Y.Pt X.f) := AddSubgroup.coe_zsmul _ _ _
@[simp] theorem Hom.app_zero {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (0 : Hom X Y) t x = 0 :=
  map_zero (Pt.res Y x.1 x.2)
@[simp] theorem Hom.app_add {T : SmallScheme₄} (φ ψ : Hom X Y) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (φ + ψ) t x = Hom.app φ t x + Hom.app ψ t x := Hom.add_app φ ψ t x
@[simp] theorem Hom.app_neg {T : SmallScheme₄} (φ : Hom X Y) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (-φ) t x = -Hom.app φ t x := map_neg (Pt.res Y x.1 x.2) φ.1
@[simp] theorem Hom.app_sub {T : SmallScheme₄} (φ ψ : Hom X Y) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (φ - ψ) t x = Hom.app φ t x - Hom.app ψ t x := map_sub (Pt.res Y x.1 x.2) φ.1 ψ.1
@[simp] theorem Hom.app_nsmul {T : SmallScheme₄} (n : ℕ) (φ : Hom X Y) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • φ) t x = n • Hom.app φ t x := by
  show Pt.res Y x.1 x.2 ((n • φ : Hom X Y) : Y.Pt X.f) = _
  rw [Hom.coe_nsmul, map_nsmul]; rfl
@[simp] theorem Hom.app_zsmul {T : SmallScheme₄} (n : ℤ) (φ : Hom X Y) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • φ) t x = n • Hom.app φ t x := by
  show Pt.res Y x.1 x.2 ((n • φ : Hom X Y) : Y.Pt X.f) = _
  rw [Hom.coe_zsmul, map_zsmul]; rfl
@[simp] theorem Hom.app_id {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)
@[simp] theorem Hom.app_nsmul_id {T : SmallScheme₄} (n : ℕ) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • Hom.id X) t x = n • x := by rw [Hom.app_nsmul, Hom.app_id]
@[simp] theorem Hom.app_zsmul_id {T : SmallScheme₄} (n : ℤ) (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • Hom.id X) t x = n • x := by rw [Hom.app_zsmul, Hom.app_id]
theorem Hom.app_idPoint (φ : Hom X Y) : Hom.app φ X.f ⟨𝟙 X.A, Category.id_comp _⟩ = φ.1 :=
  Subtype.ext (Category.id_comp _)
@[simp] theorem Hom.m_zero : Hom.m (0 : Hom X Y) = (Y.L.one X.f).1 := rfl
@[simp] theorem Hom.m_id : Hom.m (Hom.id X) = 𝟙 X.A := rfl
@[simp] theorem Hom.m_nsmul_id (n : ℕ) : Hom.m (n • Hom.id X) = X.L.schemeNsmul n := by
  show ((n • Hom.id X : Hom X X) : X.Pt X.f).1 = _
  rw [Hom.coe_nsmul]; rfl
theorem Hom.ext_iff' {φ ψ : Hom X Y} : φ = ψ ↔ Hom.m φ = Hom.m ψ :=
  ⟨fun h => h ▸ rfl, Hom.ext'⟩
@[simp] theorem Hom.comp_id (φ : Hom X Y) : Hom.comp φ (Hom.id X) = φ := Hom.ext' (Category.id_comp _)
@[simp] theorem Hom.id_comp (φ : Hom X Y) : Hom.comp (Hom.id Y) φ = φ := Hom.ext' (Category.comp_id _)
theorem Hom.comp_assoc (χ : Hom Y Z) (ψ : Hom X Y) {W : AbS R g} (φ : Hom W X) :
    Hom.comp (Hom.comp χ ψ) φ = Hom.comp χ (Hom.comp ψ φ) := Hom.ext' (Category.assoc _ _ _).symm
@[simp] theorem Hom.comp_add (χ : Hom Y Z) (φ ψ : Hom X Y) :
    Hom.comp χ (φ + ψ) = Hom.comp χ φ + Hom.comp χ ψ := Subtype.ext (map_add (Hom.app χ X.f) φ.1 ψ.1)
@[simp] theorem Hom.add_comp (χ ξ : Hom Y Z) (φ : Hom X Y) :
    Hom.comp (χ + ξ) φ = Hom.comp χ φ + Hom.comp ξ φ := Subtype.ext (Hom.add_app χ ξ X.f φ.1)
@[simp] theorem Hom.comp_zero (χ : Hom Y Z) : Hom.comp χ (0 : Hom X Y) = 0 :=
  Subtype.ext (map_zero (Hom.app χ X.f))
@[simp] theorem Hom.zero_comp (φ : Hom X Y) : Hom.comp (0 : Hom Y Z) φ = 0 :=
  Subtype.ext (Hom.app_zero X.f φ.1)
@[simp] theorem Hom.comp_nsmul (χ : Hom Y Z) (n : ℕ) (φ : Hom X Y) :
    Hom.comp χ (n • φ) = n • Hom.comp χ φ := by
  apply Subtype.ext; show Hom.app χ X.f ((n • φ : Hom X Y) : Y.Pt X.f) = ((n • Hom.comp χ φ : Hom X Z) : Z.Pt X.f)
  rw [Hom.coe_nsmul, Hom.coe_nsmul, map_nsmul]; rfl
@[simp] theorem Hom.nsmul_comp (n : ℕ) (χ : Hom Y Z) (φ : Hom X Y) :
    Hom.comp (n • χ) φ = n • Hom.comp χ φ := by
  apply Subtype.ext; show Hom.app (n • χ) X.f φ.1 = ((n • Hom.comp χ φ : Hom X Z) : Z.Pt X.f)
  rw [Hom.coe_nsmul, Hom.app_nsmul]; rfl
theorem Hom.comp_nsmul_id (χ : Hom X Z) (n : ℕ) : Hom.comp χ (n • Hom.id X) = n • χ := by simp
theorem Hom.nsmul_id_comp (n : ℕ) (φ : Hom X Y) : Hom.comp (n • Hom.id Y) φ = n • φ := by simp

theorem mul_congr_val (X : AbS R g) {T : SmallScheme₄} {t t' : T ⟶ Sp R} (h : t = t') (x y : X.Pt t) (x' y' : X.Pt t')
    (hx : x.1 = x'.1) (hy : y.1 = y'.1) : (X.L.mul t x y).1 = (X.L.mul t' x' y').1 := by
  subst h; rw [Subtype.ext hx, Subtype.ext hy]
theorem specMap_id₁₀ : spm (RingHom.id R) = 𝟙 (Sp R) := by simp [spm]
theorem specMap_comp₂₈ {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R →+* R') (ψ : R' →+* R'') :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by simp [spm, ← Spec.map_comp]

namespace IsBC
variable {R' R'' : Type} [CommRing R'] [CommRing R''] {φ : R →+* R'} {ψ : R' →+* R''}
theorem id (X : AbS R g) : IsBC (RingHom.id R) X X (𝟙 X.A) where
  pb := by
    rw [specMap_id₁₀]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  add := fun t' x y => by
    simp only [Category.comp_id]
    exact mul_congr_val X (by rw [specMap_id₁₀, Category.comp_id]) _ _ _ _ (Category.comp_id _).symm
      (Category.comp_id _).symm
theorem comp {X : AbS R g} {X' : AbS R' g} {X'' : AbS R'' g} {g1 : X'.A ⟶ X.A} {g2 : X''.A ⟶ X'.A}
    (h1 : IsBC φ X X' g1) (h2 : IsBC ψ X' X'' g2) : IsBC (ψ.comp φ) X X'' (g2 ≫ g1) where
  pb := by rw [specMap_comp₂₈]; exact h2.pb.paste_horiz h1.pb
  add := fun t x y => by
    rw [← Category.assoc, h2.add t x y]
    exact (h1.add (t ≫ spm ψ) ⟨_, _⟩ ⟨_, _⟩).trans (mul_congr_val X (by rw [specMap_comp₂₈, Category.assoc])
      _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _))
theorem cancel {X : AbS R g} {X' : AbS R' g} {X'' : AbS R'' g} {g1 : X'.A ⟶ X.A} {g2 : X''.A ⟶ X'.A}
    (h1 : IsBC φ X X' g1) (h12 : IsBC (ψ.comp φ) X X'' (g2 ≫ g1)) (w : g2 ≫ X'.f = X''.f ≫ spm ψ) :
    IsBC ψ X' X'' g2 where
  pb := IsPullback.of_right (by rw [← specMap_comp₂₈]; exact h12.pb) w h1.pb
  add := fun t x y => by
    apply h1.pb.hom_ext
    · refine (Category.assoc _ _ _).trans ((h12.add t x y).trans ?_)
      exact (mul_congr_val X (by rw [specMap_comp₂₈, Category.assoc]) _ _ _ _ (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm).trans (h1.add (t ≫ spm ψ) ⟨_, _⟩ ⟨_, _⟩).symm
    · have e : ((x + y).1 ≫ g2) ≫ X'.f = t ≫ spm ψ := by
        rw [Category.assoc, w, ← Category.assoc, (x + y).2]
      exact e.trans (X'.L.mul (t ≫ spm ψ) ⟨x.1 ≫ g2, _⟩ ⟨y.1 ≫ g2, _⟩).2.symm
end IsBC
end AbS
end UnitaryShimuraModels

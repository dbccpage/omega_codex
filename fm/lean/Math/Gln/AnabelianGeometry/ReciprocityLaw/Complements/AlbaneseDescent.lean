import Gln.AnabelianGeometry.ReciprocityLaw.Complements.DescentMaps
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.JacobianStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AbelianCuspForms (AbelianVariety)

namespace GaloisDescent
variable {K L : Type} [Field K] [Field L] {C Z : Over (Spec (.of K))} {C' Z' : Over (Spec (.of L))}
  {p : C'.left ⟶ C.left} {A : AbelianVariety K} {J : AbelianVariety L} {δ : C' ⊗ C' ⟶ J.X}
  {φ : C ⊗ C ⟶ A.X} {b : Spec (.of L) ⟶ Spec (.of K)}

theorem Intertwines.liesOverMap {q : Z'.left ⟶ Z.left} {f' f} (h : Intertwines p q f' f) :
    LiesOverMap p q f' f := fun T t' t _ _ _ _ hx hy =>
  ((h.commutes (T' := .mk t') (T := .mk t) (t := 𝟙 T) (hx.symm.trans (Category.id_comp _).symm)
    (hy.symm.trans (Category.id_comp _).symm)).eq.trans (Category.id_comp _)).symm

variable (b p δ φ) in
structure IsInduced (h : J.X.left ⟶ A.X.left) : Prop where
  semilinear : h ≫ A.X.hom = J.X.hom ≫ b
  mul : Intertwines h h μ[J.X] μ[A.X]
  map : Intertwines p h δ φ

theorem IsInduced.trans {M : Type} [Field M] {D : Over (Spec (.of M))} {B : AbelianVariety M}
    {ψ : D ⊗ D ⟶ B.X} {b' p' h h'} (H : IsInduced p δ φ b h) (H' : IsInduced p' φ ψ b' h') :
    IsInduced (p ≫ p') δ ψ (b ≫ b') (h ≫ h') :=
  ⟨by rw [Category.assoc, H'.semilinear, reassoc_of% H.semilinear], H.mul.trans H'.mul,
    H.map.trans H'.map⟩

theorem IsInduced.of_hom {B : AbelianVariety K} {ψ : C ⊗ C ⟶ B.X} {g : A.X ⟶ B.X}
    (h : IsMonHom g ∧ φ ≫ g = ψ) : IsInduced (𝟙 _) φ ψ (𝟙 _) g.left :=
  ⟨(Over.w g).trans (Category.comp_id _).symm, .of_eq h.1.mul_hom, .of_comp h.2⟩

theorem existsUnique_isInduced (hδ : IsAlbanese J δ) (hp : p ≫ C.hom = C'.hom ≫ b)
    (hφ : lift (𝟙 _) (𝟙 _) ≫ φ = 1) : ∃! h, IsInduced p δ φ b h := by
  obtain ⟨B, q, hq, hμ⟩ : ∃ (B : AbelianVariety L) (q : B.X.left ⟶ A.X.left),
      IsPullback q B.X.hom A.X.hom b ∧ Intertwines q q μ[B.X] μ[A.X] := by
    obtain ⟨X, _, q, hq, hμ⟩ := exists_baseChange_group b A.X
    have : IsProper X.hom := MorphismProperty.of_isPullback hq A.isProper
    have : GeometricallyIntegral X.hom := MorphismProperty.of_isPullback hq A.geomIntegral
    exact ⟨⟨X⟩, q, hq, hμ⟩
  obtain ⟨r, hr⟩ := exists_isProductMap hp
  obtain ⟨ψ, hψ⟩ := Commutes.exists_left hq (hr.first.comp_hom hp) φ
  have H : IsInduced p ψ φ b q := ⟨hq.w, hμ, r, hr, hψ⟩
  obtain ⟨g, hg, unique⟩ := hδ.2 B ψ
    ((H.map.commutes .id .id).unique_left hq (hφ ▸ hμ.commutes_one hq.w hp))
  refine ⟨g.left ≫ q, by simpa using (IsInduced.of_hom hg).trans H, fun h hh => ?_⟩
  obtain ⟨g', hg'⟩ := Commutes.exists_left hq hh.semilinear (𝟙 _)
  obtain rfl : g'.left ≫ q = h := hg'.eq.trans (Category.comp_id _)
  rw [unique g' ⟨isMonHom_of_mul (hμ.cancel_right hq hh.mul), ?_⟩]
  simpa using H.map.cancel_right hq (a := 𝟙 C') (g := g') (f₀ := δ) (by simpa using hh.map)

end GaloisDescent

open GaloisDescent in
theorem albaneseDescent_of (effective : EffectiveDescent) : AlbaneseDescent := by
  intro K L _ _ _ _ _ _ C C' p J' δ' hp hδ'
  choose c hc using exists_isConjugation hp
  choose u hu unique using fun s => existsUnique_isInduced hδ' (hc s).semilinear hδ'.1
  have c_one : c 1 = 𝟙 _ := hp.hom_ext (by rw [(hc 1).invariant, Category.id_comp])
    (by rw [(hc 1).semilinear, galoisMap_one, Category.id_comp, Category.comp_id])
  have c_mul (s t) : c (s * t) = c s ≫ c t := hp.hom_ext (by simp [(hc _).invariant])
    (by rw [Category.assoc, (hc t).semilinear, reassoc_of% (hc s).semilinear, (hc _).semilinear,
      galoisMap_mul])
  obtain ⟨Z, q, hq, huq⟩ := effective K L J' u
    (unique 1 _ (by rw [c_one, galoisMap_one]; exact ⟨by simp, .refl, .refl⟩)).symm
    (fun s t => (unique _ _ (by rw [c_mul, galoisMap_mul]; exact (hu s).trans (hu t))).symm)
    fun s => (hu s).semilinear
  have conj (s) : IsConjugation q s (u s) := ⟨huq s, (hu s).semilinear⟩
  obtain ⟨_, hμ⟩ := exists_grpObj hq fun s => ⟨_, conj s, (hu s).mul⟩
  obtain ⟨δ, hδ⟩ := exists_intertwines hp hq.w fun s => ⟨_, _, hc s, huq s, (hu s).map⟩
  have := isProper hq
  have := geometricallyIntegral hq
  have := effectiveEpi hp
  have := effectiveEpi hq
  have H : IsInduced (A := ⟨Z⟩) p δ' δ (baseMap K L) q := ⟨hq.w, hμ, hδ⟩
  refine ⟨⟨Z⟩, δ, q, ⟨(hδ.commutes .id .id).unique_right (hδ'.1 ▸ hμ.commutes_one hq.w hp.w),
    fun A φ hφ => ?_⟩, hq, hμ.liesOverMap, hδ.liesOverMap⟩
  obtain ⟨h, hh, unique⟩ := existsUnique_isInduced hδ' hp.w hφ
  obtain ⟨g, rfl⟩ := exists_descent hq hh.semilinear fun s => ⟨_, conj s, unique _ (by
    simpa only [(hc s).invariant, galoisMap_baseMap] using (hu s).trans hh)⟩
  refine ⟨g, ⟨isMonHom_of_mul (hμ.cancel_left (fun r hr => ?_) hh.mul), ?_⟩, fun g' hg' =>
    Over.OverMorphism.ext ((cancel_epi q).1 (unique _ (by simpa using H.trans (.of_hom hg'))))⟩
  · have := effectiveEpi (hr.isPullback hq)
    infer_instance
  · simpa using hδ.cancel_left (a := 𝟙 C) (g := g) (f₀ := φ)
      (fun r hr => have := effectiveEpi (hr.isPullback hp); inferInstance) (by simpa using hh.map)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements

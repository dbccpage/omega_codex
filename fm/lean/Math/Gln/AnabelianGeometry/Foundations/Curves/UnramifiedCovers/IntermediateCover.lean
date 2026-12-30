import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedSubcover

open B V K UnramifiedGaloisCover

theorem comap_val_le {A L : Type} [Field A] [Field L] (f : A →+* L) (W : ValuationSubring L)
    (a b : A) :
    (W.comap f).valuation a ≤ (W.comap f).valuation b ↔ W.valuation (f a) ≤ W.valuation (f b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    exact ⟨⟨f u, hu⟩, by simp⟩
  · rintro ⟨⟨u, hu⟩, h⟩
    by_cases hb : b = 0
    · subst hb
      have h0 : f a = 0 := by simpa using h.symm
      exact ⟨0, by simp [(map_eq_zero f).1 h0]⟩
    · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
      refine ⟨⟨a / b, ?_⟩, by simp [hb]⟩
      rw [ValuationSubring.mem_comap, map_div₀]
      have hu' : u = f a / f b := by rw [← h]; field_simp
      rw [← hu']
      exact hu

theorem comap_val_lt_one {A L : Type} [Field A] [Field L] (f : A →+* L) (W : ValuationSubring L)
    (a : A) : (W.comap f).valuation a < 1 ↔ W.valuation (f a) < 1 := by
  have h := comap_val_le f W 1 a
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] (c : UnramifiedGaloisCover₂ k F F') (E : IntermediateField F F')

theorem over_eq (P' : HPlace k F') : P'.1.comap (algebraMap F F') = (c.res P').1 :=
  (c.hres P').1

def resTop (P' : HPlace k F') : HPlace k E :=
  ⟨P'.1.comap (algebraMap E F'), fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k E F']
      exact P'.2.1 a,
    fun h => (c.res P').2.2 (by
      rw [← over_eq c P', IsScalarTower.algebraMap_eq F E F', ← ValuationSubring.comap_comap, h]
      ext x
      simp)⟩

def resBot (Q : HPlace k E) : HPlace k F :=
  ⟨Q.1.comap (algebraMap F E), fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k F E]
      exact Q.2.1 a,
    fun h => by
      obtain ⟨P', hP'⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := F') Q
      apply (c.res P').2.2
      rw [← over_eq c P', IsScalarTower.algebraMap_eq F E F', ← ValuationSubring.comap_comap, hP',
        h]⟩

theorem res_comp (P' : HPlace k F') : c.res P' = resBot c E (resTop c E P') := Subtype.ext (by
  show (c.res P').1 = (P'.1.comap (algebraMap E F')).comap (algebraMap F E)
  rw [← over_eq c P', ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq])

theorem resBot_of (Q : HPlace k E) (P' : HPlace k F') (h : P'.1.comap (algebraMap E F') = Q.1) :
    resBot c E Q = c.res P' := by
  have hq : resTop c E P' = Q := Subtype.ext h
  rw [res_comp c E P', hq]


theorem resTop_push (τ : F' ≃ₐ[F] F') (τE : E ≃ₐ[F] E) (h : ∀ x : E, τ (x : F') = (τE x : F'))
    (V : HPlace k F') :
    resTop c E (HPlace.push (ConstantPreservingAut₄ τ) V) = HPlace.push (ConstantPreservingAut₄ τE) (resTop c E V) := by
  have key : ∀ x : E, τ.symm (x : F') = ((τE.symm x : E) : F') := fun x => by
    apply τ.injective
    rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x
  show τ.symm (algebraMap E F' x) ∈ V.1 ↔ algebraMap E F' (τE.symm x) ∈ V.1
  rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, key]

theorem res_push (τ : F' ≃ₐ[F] F') (V : HPlace k F') :
    c.res (HPlace.push (ConstantPreservingAut₄ τ) V) = c.res V := Subtype.ext (by
  rw [← over_eq, ← over_eq]
  ext x
  show τ.symm (algebraMap F F' x) ∈ V.1 ↔ algebraMap F F' x ∈ V.1
  rw [AlgEquiv.commutes])

theorem resBot_push (σ : E ≃ₐ[F] E) (Q : HPlace k E) :
    resBot c E (HPlace.push (ConstantPreservingAut₄ σ) Q) = resBot c E Q := Subtype.ext (by
  ext x
  show σ.symm (algebraMap F E x) ∈ Q.1 ↔ algebraMap F E x ∈ Q.1
  rw [AlgEquiv.commutes])

theorem resTop_push_eq (η : F' ≃ₐ[E] F') (V : HPlace k F') :
    resTop c E (HPlace.push (ConstantPreservingAut₄ η) V) = resTop c E V := Subtype.ext (by
  ext x
  show η.symm (algebraMap E F' x) ∈ V.1 ↔ algebraMap E F' x ∈ V.1
  rw [AlgEquiv.commutes])

theorem ram_bot (hF' : IsFunField k F') (Q : HPlace k E) : LiesOverWithRamificationIndex Q (resBot c E Q) 1 := by
  refine ⟨rfl, fun t s ht hs => ?_⟩
  obtain ⟨P', hP'⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := F') Q
  have hb := resBot_of c E Q P' hP'
  obtain ⟨t', ht'⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF' P'
  have e1 := (c.hres P').2 t t' (hb ▸ ht) ht'
  obtain rfl : Q = resTop c E P' := Subtype.ext hP'.symm
  rw [pow_one] at e1 ⊢
  have htl : (resTop c E P').1.valuation (algebraMap F E t) < 1 := by
    have h1 := ht.1
    change (((resTop c E P').1).comap (algebraMap F E)).valuation t < 1 at h1
    exact (comap_val_lt_one (algebraMap F E) _ t).1 h1
  apply le_antisymm
  · exact hs.2 _ htl
  · refine (comap_val_le (algebraMap E F') P'.1 s (algebraMap F E t)).2 ?_
    rw [← IsScalarTower.algebraMap_apply F E F', e1]
    exact ht'.2 _ ((comap_val_lt_one (algebraMap E F') P'.1 s).1 hs.1)

theorem ram_top (hF : IsFunField k F) (P' : HPlace k F') : LiesOverWithRamificationIndex P' (resTop c E P') 1 := by
  refine ⟨rfl, fun s t' hs ht' => ?_⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF (c.res P')
  have e1 := (c.hres P').2 t t' ht ht'
  rw [pow_one] at e1 ⊢
  apply le_antisymm
  · exact ht'.2 _ ((comap_val_lt_one (algebraMap E F') P'.1 s).1 hs.1)
  · rw [← e1, IsScalarTower.algebraMap_apply F E F' t]
    rw [res_comp c E P'] at ht
    have h1 := ht.1
    change (((resTop c E P').1).comap (algebraMap F E)).valuation t < 1 at h1
    exact (comap_val_le (algebraMap E F') P'.1 (algebraMap F E t) s).1
      (hs.2 _ ((comap_val_lt_one (algebraMap F E) _ t).1 h1))

section Covers

variable [FiniteDimensional F F'] [IsGalois F F'] [hE : IsGalois F E]

theorem resBot_fibre_eq_galois_orbit (P : HPlace k F) : ∃ W : HPlace k E, resBot c E W = P ∧
    ∀ Q : HPlace k E, resBot c E Q = P ↔ ∃ σ : E ≃ₐ[F] E, Q = HPlace.push (ConstantPreservingAut₄ σ) W := by
  obtain ⟨W', hW', hall⟩ := c.exists_place_above₆ P
  refine ⟨resTop c E W', by rw [← res_comp, hW'], fun Q => ⟨fun hQ => ?_, ?_⟩⟩
  · obtain ⟨P', hP'⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := F') Q
    have h1 : c.res P' = P := by rw [← resBot_of c E Q P' hP', hQ]
    obtain ⟨τ, hτ⟩ := (hall P').1 h1
    refine ⟨τ.restrictNormal E, ?_⟩
    rw [← resTop_push c E τ _ (fun x => (AlgEquiv.restrictNormal_commutes τ E x).symm), ← hτ]
    exact Subtype.ext hP'.symm
  · rintro ⟨σ, rfl⟩
    rw [resBot_push, ← res_comp, hW']

include c in
theorem algEquiv_eq_of_hPlace_push_eq (W : HPlace k E) (σ σ' : E ≃ₐ[F] E)
    (h : HPlace.push (ConstantPreservingAut₄ σ) W = HPlace.push (ConstantPreservingAut₄ σ') W) : σ = σ' := by
  obtain ⟨P'', hP''⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := F') W
  have hW : resTop c E P'' = W := Subtype.ext hP''
  have hτ : ∀ x : E, σ.liftNormal F' (x : F') = (σ x : F') := fun x =>
    AlgEquiv.liftNormal_commutes σ F' x
  have hτ' : ∀ x : E, σ'.liftNormal F' (x : F') = (σ' x : F') := fun x =>
    AlgEquiv.liftNormal_commutes σ' F' x
  have e0 : resTop c E (HPlace.push (ConstantPreservingAut₄ (σ'.liftNormal F')) P'') =
      resTop c E (HPlace.push (ConstantPreservingAut₄ (σ.liftNormal F')) P'') := by
    rw [resTop_push c E _ σ' hτ', resTop_push c E _ σ hτ, hW, h]
  have e := congrArg Subtype.val e0
  haveI : IsGalois E F' := IsGalois.tower_top_of_isGalois F E F'
  obtain ⟨η, hη⟩ := galois_transitive_on_valuations_holds E F' (HPlace.push (ConstantPreservingAut₄ (σ.liftNormal F')) P'').1
    (HPlace.push (ConstantPreservingAut₄ (σ'.liftNormal F')) P'').1 e.symm
  have h2 : HPlace.push (ConstantPreservingAut₄ ((σ.liftNormal F').trans (η.restrictScalars F))) P'' =
      HPlace.push (ConstantPreservingAut₄ (σ'.liftNormal F')) P'' := by
    apply Subtype.ext
    rw [hη]
    ext x
    show ((σ.liftNormal F').trans (η.restrictScalars F)).symm x ∈ P''.1 ↔
      (σ.liftNormal F').symm (η.symm x) ∈ P''.1
    rfl
  have h3 := c.hfree P'' _ _ h2
  ext x
  show (σ x : F') = (σ' x : F')
  rw [← hτ, ← hτ', ← h3, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, hτ]
  exact (η.commutes (σ x)).symm

omit hE in
theorem resTop_fibre_eq_galois_orbit (Q : HPlace k E) : ∃ W : HPlace k F', resTop c E W = Q ∧
    ∀ P' : HPlace k F', resTop c E P' = Q ↔
      ∃ η : F' ≃ₐ[E] F', P' = HPlace.push (ConstantPreservingAut₄ η) W := by
  obtain ⟨W', hW'⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := F') Q
  haveI : IsGalois E F' := IsGalois.tower_top_of_isGalois F E F'
  refine ⟨W', Subtype.ext hW', fun P' => ⟨fun h => ?_, ?_⟩⟩
  · have e : P'.1.comap (algebraMap E F') = W'.1.comap (algebraMap E F') := by
      rw [hW']; exact congrArg Subtype.val h
    obtain ⟨η, hη⟩ := galois_transitive_on_valuations_holds E F' W'.1 P'.1 e.symm
    exact ⟨η, Subtype.ext hη⟩
  · rintro ⟨η, rfl⟩
    rw [resTop_push_eq]
    exact Subtype.ext hW'

omit hE in
include c in
theorem push_free_top (V : HPlace k F') (η η' : F' ≃ₐ[E] F')
    (h : HPlace.push (ConstantPreservingAut₄ η) V = HPlace.push (ConstantPreservingAut₄ η') V) : η = η' := by
  have h' : HPlace.push (ConstantPreservingAut₄ (η.restrictScalars F)) V =
      HPlace.push (ConstantPreservingAut₄ (η'.restrictScalars F)) V := Subtype.ext (congrArg Subtype.val h)
  exact AlgEquiv.restrictScalars_injective F (c.hfree V _ _ h')

end Covers

def cBot [FiniteDimensional F F'] [IsGalois F F'] [hE : IsGalois F E] (hF' : IsFunField k F') :
    UnramifiedGaloisCover₂ k F E where
  hfin := inferInstance
  hgal := hE
  res := resBot c E
  hres := ram_bot c E hF'
  exists_place_above₆ := resBot_fibre_eq_galois_orbit c E
  hfree := algEquiv_eq_of_hPlace_push_eq c E

def cTop [FiniteDimensional F F'] [IsGalois F F'] (hF : IsFunField k F) : UnramifiedGaloisCover₂ k E F' where
  hfin := inferInstance
  hgal := IsGalois.tower_top_of_isGalois F E F'
  res := resTop c E
  hres := ram_top c E hF
  exists_place_above₆ := resTop_fibre_eq_galois_orbit c E
  hfree := push_free_top c E

theorem push_pull (τ : F' ≃ₐ[F] F') (D : HDiv k F) :
    HDiv.push (ConstantPreservingAut₄ τ) (c.pull D) = c.pull D := by
  ext V
  rw [← HPlace.push_inv (ConstantPreservingAut₄ τ) V, HDiv.push_apply, UnramifiedGaloisCover₂.pull_apply, UnramifiedGaloisCover₂.pull_apply,
    res_push]

theorem push_pullTop [FiniteDimensional F F'] [IsGalois F F'] (hF : IsFunField k F)
    (τ : F' ≃ₐ[F] F') (τE : E ≃ₐ[F] E) (h : ∀ x : E, τ (x : F') = (τE x : F')) (D : HDiv k E) :
    HDiv.push (ConstantPreservingAut₄ τ) ((cTop c E hF).pull D) =
      (cTop c E hF).pull (HDiv.push (ConstantPreservingAut₄ τE) D) := by
  ext V
  rw [← HPlace.push_inv (ConstantPreservingAut₄ τ) V, HDiv.push_apply, UnramifiedGaloisCover₂.pull_apply, UnramifiedGaloisCover₂.pull_apply]
  show D (resTop c E _) = HDiv.push (ConstantPreservingAut₄ τE) D (resTop c E _)
  rw [resTop_push c E τ τE h, HDiv.push_apply]

end UnramifiedSubcover

open UnramifiedSubcover in
theorem UnramifiedCoverNorm.sub_holds : UnramifiedCoverNorm.IntermediateCoverUnramified := by
  intro k F F' _ _ _ _ _ _ _ _ hF hF' c E hE
  haveI := c.hfin
  haveI := c.hgal
  exact ⟨isFunField_of_finiteDimensional₅ hF, cBot c E hF', cTop c E hF, fun P' => res_comp c E P',
    fun τ D => push_pull c τ D, fun τ τE h D => push_pullTop c E hF τ τE h D⟩

end G
end PadicSections

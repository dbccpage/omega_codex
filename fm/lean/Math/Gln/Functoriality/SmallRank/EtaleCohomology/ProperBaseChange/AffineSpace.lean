import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z S : SmallScheme₂}

theorem fn_comp_g1 (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp [fn]; rfl

theorem fn_id_g1 (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]

theorem qs_spec_commRing (R : CommRingCat.{0}) : IsQuasiCompactSeparated (Spec R) := ⟨inferInstance, inferInstance⟩

theorem qs_of_isAffine [IsAffine X] : IsQuasiCompactSeparated X := ⟨inferInstance, inferInstance⟩

theorem qs_of_quasiCompact_of_isSeparated (f : X ⟶ Y) [QuasiCompact f] [IsSeparated f] [IsQuasiCompactSeparated Y] : IsQuasiCompactSeparated X := by
  refine ⟨QuasiCompact.compactSpace_of_compactSpace f, ⟨?_⟩⟩
  rw [← terminal.comp_from f]
  infer_instance

theorem inv_pull_g1 {n : ℕ} (h : Inv n Y) (f : X ⟶ Y) : Inv n X := by
  have := h.map f.appTop.hom
  simpa [Inv] using this

theorem IsAff.ext_g1 {A T : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {a b : T ⟶ A}
    (h1 : a ≫ f = b ≫ f) (h2 : ∀ i, fn a (t i) = fn b (t i)) : a = b :=
  (h T (b ≫ f) fun i => fn b (t i)).unique ⟨h1, h2⟩ ⟨rfl, fun _ => rfl⟩

theorem IsAff.ofIso_g1 {A A' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (e : A ≅ A')
    {f' : A' ⟶ S} (hf : e.hom ≫ f' = f) {t' : ι → Γ(A', ⊤)} (ht : ∀ i, fn e.hom (t' i) = t i) :
    IsAff f' t' := by
  intro T g s
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T g s
  refine ⟨a ≫ e.hom, ⟨by rw [Category.assoc, hf, ha1], fun i => by rw [fn_comp_g1, ht, ha2]⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  have : b ≫ e.inv = a := hu _ ⟨by rw [Category.assoc, ← hf, e.inv_hom_id_assoc, hb1], fun i => by
      have := fn_comp_g1 (b ≫ e.inv) e.hom (t' i)
      rw [Category.assoc, e.inv_hom_id, Category.comp_id] at this
      rw [← ht, ← this, hb2]⟩
  rw [← this, Category.assoc, e.inv_hom_id, Category.comp_id]

theorem IsAff.uniq_g1 {A A' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} {f' : A' ⟶ S}
    {t' : ι → Γ(A', ⊤)} (h : IsAff f t) (h' : IsAff f' t') :
    ∃ e : A ≅ A', e.hom ≫ f' = f ∧ ∀ i, fn e.hom (t' i) = t i := by
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := h' A f t
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := h A' f' t'
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ1, hφ2⟩
  · refine h.ext_g1 (by rw [Category.assoc, hψ1, hφ1, Category.id_comp]) fun i => ?_
    rw [fn_comp_g1, hψ2, hφ2, fn_id_g1]
  · refine h'.ext_g1 (by rw [Category.assoc, hφ1, hψ1, Category.id_comp]) fun i => ?_
    rw [fn_comp_g1, hφ2, hψ2, fn_id_g1]

theorem isAff_affineSpace_g1 (S : SmallScheme₂) (ι : Type) : IsAff (𝔸(ι; S) ↘ S) (AffineSpace.coord S) := by
  intro T g s
  refine ⟨AffineSpace.homOfVector g s, ⟨AffineSpace.homOfVector_over g s,
    fun i => AffineSpace.homOfVector_appTop_coord g s i⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  exact AffineSpace.hom_ext (by rw [hb1, AffineSpace.homOfVector_over])
    (fun i => by rw [AffineSpace.homOfVector_appTop_coord]; exact hb2 i)

theorem exists_isAff' (S : SmallScheme₂) (ι : Type) : ∃ (A : SmallScheme₂) (f : A ⟶ S) (t : ι → Γ(A, ⊤)), IsAff f t :=
  ⟨_, _, _, isAff_affineSpace_g1 S ι⟩

theorem IsAff.bc' {A A' S' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {f' : A' ⟶ S'}
    {g' : A' ⟶ A} {g : S' ⟶ S} (sq : IsPullback g' f' f g) : IsAff f' fun i => fn g' (t i) := by
  intro T k s
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T (k ≫ g) s
  refine ⟨sq.lift a k ha1, ⟨sq.lift_snd _ _ _, fun i => by rw [← fn_comp_g1, sq.lift_fst, ha2]⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  apply sq.hom_ext
  · rw [sq.lift_fst]
    exact hu _ ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hb1], fun i => by rw [fn_comp_g1, hb2]⟩
  · rw [sq.lift_snd, hb1]

theorem IsAff.surj' {A : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) : Surjective f := by
  obtain ⟨a, ⟨ha, -⟩, -⟩ := h S (𝟙 S) fun _ => 0
  have : Surjective (a ≫ f) := by rw [ha]; infer_instance
  exact Surjective.of_comp a f

theorem IsAff.succ' {A B : SmallScheme₂} {d : ℕ} {f : A ⟶ S} {t : Fin d → Γ(A, ⊤)} (h : IsAff f t) {g : B ⟶ A}
    {s : Γ(B, ⊤)} (h' : IsAffineLineOver g s) :
    IsAff (g ≫ f) (Fin.cons s fun i => fn g (t i) : Fin (d + 1) → _) := by
  intro T k σ
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T k (fun i => σ i.succ)
  obtain ⟨b, ⟨hb1, hb2⟩, hv⟩ := h' T a (fun _ => σ 0)
  refine ⟨b, ⟨by rw [← Category.assoc, hb1, ha1], fun i => ?_⟩, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb2 ()
    · simp only [Fin.cons_succ]
      rw [← fn_comp_g1, hb1, ha2]
  · intro c ⟨hc1, hc2⟩
    have : c ≫ g = a := hu _ ⟨by rw [Category.assoc, hc1], fun j => by
      rw [fn_comp_g1]; simpa using hc2 j.succ⟩
    exact hv _ ⟨this, fun _ => by simpa using hc2 0⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z S : SmallScheme₂}

theorem isAff_spec' (R : Type) [CommRing R] (ι : Type) : IsAff (specMapOfRingHom₂ (algebraMap R (MvPolynomial ι R)))
    fun i => (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i) := by
  refine (isAff_affineSpace_g1 (Sp R) ι).ofIso_g1 (AffineSpace.SpecIso ι (CommRingCat.of R)) ?_ ?_
  · rw [← cancel_epi (AffineSpace.SpecIso ι (CommRingCat.of R)).inv, Iso.inv_hom_id_assoc,
      AffineSpace.SpecIso_inv_over]
    rfl
  · intro i
    have h1 := AffineSpace.SpecIso_inv_appTop_coord (n := ι) (CommRingCat.of R) i
    have h2 := fn_comp_g1 (AffineSpace.SpecIso ι (CommRingCat.of R)).hom
      (AffineSpace.SpecIso ι (CommRingCat.of R)).inv (AffineSpace.coord (Sp R) i)
    rw [Iso.hom_inv_id, fn_id_g1] at h2
    rw [h2]
    exact congrArg _ h1.symm

theorem isA1_spec' (R : Type) [CommRing R] : IsAffineLineOver (specMapOfRingHom₂ (algebraMap R (Polynomial R)))
    ((Scheme.ΓSpecIso (.of (Polynomial R))).inv Polynomial.X) := by
  let ψ : Polynomial R ≃+* MvPolynomial Unit R := (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingEquiv
  refine (isAff_spec' R Unit).ofIso_g1 (Scheme.Spec.mapIso ψ.toCommRingCatIso.op) ?_ ?_
  · change specMapOfRingHom₂ ψ.toRingHom ≫ specMapOfRingHom₂ _ = specMapOfRingHom₂ _
    rw [← Spec.map_comp]
    congr 1
    ext r
    simp [ψ]
  · intro i
    have key := congrArg (fun φ => φ.hom Polynomial.X)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom))
    have hX : ψ Polynomial.X = MvPolynomial.X i := by
      simp only [ψ, AlgEquiv.coe_ringEquiv]
      rw [AlgEquiv.symm_apply_eq]
      simp
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at key
    refine key.symm.trans ?_
    exact congrArg _ hX

theorem IsAff.isAffineHom' {A : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) :
    IsAffineHom f := by
  obtain ⟨e, he, -⟩ := h.uniq_g1 (isAff_affineSpace_g1 S ι)
  rw [← he]
  infer_instance

def polyPres_g1 (R : Type) [CommRing R] (d : ℕ) :
    Algebra.SubmersivePresentation R (MvPolynomial (Fin d) R) (Fin d) PEmpty.{1} where
  __ := Algebra.Generators.mvPolynomial R (Fin d)
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    simp only [Set.range_eq_empty, Ideal.span_empty]
    exact Algebra.Generators.ker_mvPolynomial.symm
  map := PEmpty.elim
  map_inj a _ _ := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
    exact isUnit_one

theorem poly_g1 (R : Type) [CommRing R] (d : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension d R (MvPolynomial (Fin d) R) :=
  (polyPres_g1 R d).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

theorem smooth_spec_g1 (R : Type) [CommRing R] (d : ℕ) :
    SmoothOfRelativeDimension d (specMapOfRingHom₂ (algebraMap R (MvPolynomial (Fin d) R))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact poly_g1 R d

theorem IsAff.smooth' {A : SmallScheme₂} {d : ℕ} {f : A ⟶ S} {t : Fin d → Γ(A, ⊤)} (h : IsAff f t) :
    SmoothOfRelativeDimension d f := by
  let g : S ⟶ Sp ℤ := S.toSpecΓ ≫ specMapOfRingHom₂ (Int.castRingHom Γ(S, ⊤))
  let q := specMapOfRingHom₂ (algebraMap ℤ (MvPolynomial (Fin d) ℤ))
  have hP := (isAff_spec' ℤ (Fin d)).bc' (IsPullback.of_hasPullback q g)
  have hsm : SmoothOfRelativeDimension d (pullback.snd q g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
      (IsPullback.of_hasPullback q g) (smooth_spec_g1 ℤ d)
  obtain ⟨e, he, -⟩ := h.uniq_g1 hP
  rw [← he]
  have := smoothOfRelativeDimension_comp (n := 0) (m := d) e.hom (pullback.snd q g)
  rwa [zero_add] at this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z S : SmallScheme₂}

theorem IsAff.comp_iso_g1 {A S' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (j : S ⟶ S')
    [IsIso j] : IsAff (f ≫ j) t := by
  intro T g s
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T (g ≫ inv j) s
  refine ⟨a, ⟨by rw [← Category.assoc, ha1, Category.assoc, IsIso.inv_hom_id, Category.comp_id], ha2⟩, ?_⟩
  intro b ⟨hb1, hb2⟩
  exact hu b ⟨by rw [← hb1, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id], hb2⟩

theorem exists_chart' {d : ℕ} (f : X ⟶ S) [SmoothOfRelativeDimension d f] {A : SmallScheme₂} {a : A ⟶ S}
    {t : Fin d → Γ(A, ⊤)} (h : IsAff a t) (x : X) : ∃ (U : X.Opens) (e : U.toScheme ⟶ A), x ∈ U ∧
      IsAffineOpen U ∧ Etale e ∧ e ≫ a = U.ι ≫ f := by
  obtain ⟨V, hV, U, hU, hx, hle, hss⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  obtain ⟨g, hgC, hg⟩ := hss.exists_etale_mvPolynomial
  have hA := (h.bc' (isPullback_morphismRestrict a V).flip).comp_iso_g1 hV.isoSpec.hom
  obtain ⟨E, hE, -⟩ := (isAff_spec' Γ(S, V) (Fin d)).uniq_g1 hA
  have : Etale (Spec.map (CommRingCat.ofHom g)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
    exact hg
  refine ⟨U, hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫ E.hom ≫ (a ⁻¹ᵁ V).ι, hx, hU,
    inferInstance, ?_⟩
  have h1 : E.hom ≫ (a ⁻¹ᵁ V).ι ≫ a = specMapOfRingHom₂ (algebraMap Γ(S, V) (MvPolynomial (Fin d) Γ(S, V))) ≫
      hV.fromSpec := by
    rw [← morphismRestrict_ι, ← IsAffineOpen.isoSpec_inv_ι, ← Category.assoc, ← hE]
    simp
  have h2 : Spec.map (CommRingCat.ofHom g) ≫ specMapOfRingHom₂ (algebraMap Γ(S, V) (MvPolynomial (Fin d) Γ(S, V))) =
      Spec.map (f.appLE V U hle) := by
    rw [← Spec.map_comp]
    congr 1
    ext1
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, MvPolynomial.algebraMap_eq, hgC]
  simp only [Category.assoc]
  rw [h1, ← Category.assoc (Spec.map _), h2, IsAffineOpen.SpecMap_appLE_fromSpec, ← Category.assoc,
    IsAffineOpen.isoSpec_hom_fromSpec]
  exact hU

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
instance (R : CommRingCat.{0}) : IsQuasiCompactSeparated (Spec R) := qs_spec_commRing R
theorem IsQuasiCompactSeparated.of_isAffine [IsAffine X] : IsQuasiCompactSeparated X := qs_of_isAffine
theorem IsQuasiCompactSeparated.of_hom (f : X ⟶ Y) [QuasiCompact f] [IsSeparated f] [IsQuasiCompactSeparated Y] : IsQuasiCompactSeparated X := qs_of_quasiCompact_of_isSeparated f
theorem Inv.pull {n : ℕ} (h : Inv n Y) (f : X ⟶ Y) : Inv n X := inv_pull_g1 h f
theorem exists_isAff (S : SmallScheme₂) (ι : Type) : ∃ (A : SmallScheme₂) (f : A ⟶ S) (t : ι → Γ(A, ⊤)), IsAff f t := exists_isAff' S ι
theorem IsAff.bc {A A' S' : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {f' : A' ⟶ S'} {g' : A' ⟶ A}
    {g : S' ⟶ S} (sq : IsPullback g' f' f g) : IsAff f' fun i => fn g' (t i) := h.bc' sq
theorem isAff_spec (R : Type) [CommRing R] (ι : Type) : IsAff (specMapOfRingHom₂ (algebraMap R (MvPolynomial ι R)))
    fun i => (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i) := isAff_spec' R ι
theorem isA1_spec (R : Type) [CommRing R] : IsAffineLineOver (specMapOfRingHom₂ (algebraMap R (Polynomial R)))
    ((Scheme.ΓSpecIso (.of (Polynomial R))).inv Polynomial.X) := isA1_spec' R
theorem IsAff.isAffineHom {A : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) : IsAffineHom f := h.isAffineHom'
theorem IsAff.smooth {A : SmallScheme₂} {d : ℕ} {f : A ⟶ S} {t : Fin d → Γ(A, ⊤)} (h : IsAff f t) :
    SmoothOfRelativeDimension d f := h.smooth'
theorem IsAff.surjective {A : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) : Surjective f := h.surj'
theorem IsAff.succ {A B : SmallScheme₂} {d : ℕ} {f : A ⟶ S} {t : Fin d → Γ(A, ⊤)} (h : IsAff f t) {g : B ⟶ A} {s : Γ(B, ⊤)}
    (h' : IsAffineLineOver g s) : IsAff (g ≫ f) (Fin.cons s fun i => fn g (t i) : Fin (d + 1) → _) := h.succ' h'
theorem exists_chart {d : ℕ} (f : X ⟶ S) [SmoothOfRelativeDimension d f] {A : SmallScheme₂} {a : A ⟶ S} {t : Fin d → Γ(A, ⊤)}
    (h : IsAff a t) (x : X) : ∃ (U : X.Opens) (e : U.toScheme ⟶ A), x ∈ U ∧ IsAffineOpen U ∧ Etale e ∧
      e ≫ a = U.ι ≫ f := exists_chart' f h x
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem universalPushforwardBaseChange_comp {p : X ⟶ Y} {q : Y ⟶ S} [QuasiCompact q] [IsSeparated q] (h₁ : UniversalPushforwardBaseChange Λ p) (h₂ : UniversalPushforwardBaseChange Λ q) :
    UniversalPushforwardBaseChange Λ (p ≫ q) := by
  intro X₁ S₁ S' _ _ p₁ a b hab g
  let r : X₁ ⟶ pullback q b := pullback.lift (a ≫ p) p₁ (by rw [Category.assoc]; exact hab.w)
  have e_r : r ≫ pullback.snd q b = p₁ := pullback.lift_snd _ _ _
  have hq₁ : IsPullback (pullback.fst q b) (pullback.snd q b) q b := IsPullback.of_hasPullback q b
  have hr : IsPullback a r p (pullback.fst q b) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm hq₁
    rw [e_r]; exact hab
  haveI : IsQuasiCompactSeparated (pullback q b) := IsQuasiCompactSeparated.of_hom (pullback.snd q b)
  intro X' p' g' n K L K' L' φ' φ ψ χ hbc hK hφ
  let gY := pullback.fst (pullback.snd q b) g
  let q' := pullback.snd (pullback.snd q b) g
  haveI : IsQuasiCompactSeparated (pullback (pullback.snd q b) g) := IsQuasiCompactSeparated.of_hom q'
  have e_pg : p' ≫ g = g' ≫ p₁ := hbc.sq.w.symm
  let r' : X' ⟶ pullback (pullback.snd q b) g := pullback.lift (g' ≫ r) p' (by rw [Category.assoc, e_r, e_pg])
  have e_rq : r' ≫ q' = p' := pullback.lift_snd _ _ _
  have e_rg : r' ≫ gY = g' ≫ r := pullback.lift_fst _ _ _
  have e_qg : q' ≫ g = gY ≫ pullback.snd q b := pullback.condition.symm
  have e_rs : (g' ≫ r) ≫ pullback.snd q b = g' ≫ p₁ := by rw [Category.assoc, e_r]
  have hY : IsPullback gY q' (pullback.snd q b) g := IsPullback.of_hasPullback _ _
  have hr' : IsPullback g' r' r gY := by
    refine IsPullback.of_bot ?_ e_rg.symm hY
    rw [e_rq, e_r]; exact hbc.sq
  obtain ⟨c, hc⟩ := hK
  obtain ⟨M, φ₁, hM, hφ₁⟩ := DerivedArrowOver.exists_push r K c
  obtain ⟨ψ₀, hψ₀⟩ := (hφ₁.bij (pullback.snd q b) p₁ e_r n n (by omega) L).2 φ
  simp only at hψ₀
  have pψ₀ : ψ₀.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (by rw [hψ₀]; exact hφ) hφ₁
  obtain ⟨φ₁', b₁⟩ := exists_isBC hr' φ₁ ψ (DerivedArrowOver.cartesianArrow gY M) hbc.c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨ψ₀', b₂⟩ := exists_isBC hY ψ₀ (DerivedArrowOver.cartesianArrow gY M) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.c₂
  have pφ₁' : φ₁'.IsPush := h₁ r a (pullback.fst q b) hr gY φ₁' φ₁ _ _ b₁ ⟨c, hc⟩ hφ₁
  have pψ₀' : ψ₀'.IsPush := h₂ (pullback.snd q b) (pullback.fst q b) b hq₁ g ψ₀' ψ₀ _ _ b₂ ⟨c, hM⟩ pψ₀
  have w₁ := b₁.w
  have w₂ := b₂.w
  have w₀ := hbc.w
  have key : φ₁'.comp ψ₀' p' n e_rq = φ' := by
    apply (hbc.c₂.bij p' (g' ≫ p₁) e_pg n n (by omega) K').1
    simp only
    rw [DerivedArrowOver.comp_assoc φ₁' ψ₀' χ (ef := p') (fg := gY ≫ pullback.snd q b) (efg := g' ≫ p₁) (a := n) (b := n)
      (c := n) e_rq e_qg e_pg (by omega) (by omega) (by omega), w₂,
      ← DerivedArrowOver.comp_assoc φ₁' (DerivedArrowOver.cartesianArrow gY M) ψ₀ (ef := g' ≫ r) (fg := gY ≫ pullback.snd q b) (efg := g' ≫ p₁)
      (a := 0) (b := n) (c := n) e_rg rfl e_rs (by omega) (by omega) (by omega), w₁,
      DerivedArrowOver.comp_assoc ψ φ₁ ψ₀ (ef := g' ≫ r) (fg := p₁) (efg := g' ≫ p₁) (a := 0) (b := n) (c := n)
      rfl e_r e_rs (by omega) (by omega) (by omega), hψ₀, w₀]
  rw [← key]
  exact pφ₁'.comp pψ₀' _ _

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {S : SmallScheme₂}

theorem fn_comp_g2 {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl

theorem isProper_of_isPullback_g2 {X Y Z W : SmallScheme₂} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsProper f] : IsProper snd :=
  MorphismProperty.of_isPullback (P := @IsProper) h ‹_›

def P1.projLineBaseChange (Q : P1 S) {S' P' : SmallScheme₂} {p' : P' ⟶ S'} {g' : P' ⟶ Q.P} {g : S' ⟶ S} (sq : IsPullback g' p' Q.p g) :
    P1 S' where
  P := P'
  p := p'
  A := pullback Q.j g'
  j := pullback.snd _ _
  t := fn (pullback.fst _ _) Q.t
  A' := pullback Q.j' g'
  j' := pullback.snd _ _
  t' := fn (pullback.fst _ _) Q.t'
  pr := isProper_of_isPullback_g2 sq
  a1 := Q.a1.bc ((IsPullback.of_hasPullback Q.j g').paste_vert sq)
  a1' := Q.a1'.bc ((IsPullback.of_hasPullback Q.j' g').paste_vert sq)
  cov x := by
    simp only [Scheme.Pullback.range_snd, Set.mem_preimage]
    exact Q.cov (g' x)
  ov x := by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply, Q.ov, ← SetLike.mem_coe, ← SetLike.mem_coe, ← Scheme.preimage_basicOpen_top]
    rfl
  ov' x := by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply, Q.ov', ← SetLike.mem_coe, ← SetLike.mem_coe, ← Scheme.preimage_basicOpen_top]
    rfl
  inv T a a' h := by
    rw [← fn_comp_g2, ← fn_comp_g2]
    apply Q.inv
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc, h,
      Category.assoc]

theorem P1.bc' (Q : P1 S) {S' P' : SmallScheme₂} {p' : P' ⟶ S'} {g' : P' ⟶ Q.P} {g : S' ⟶ S} (sq : IsPullback g' p' Q.p g) :
    ∃ (Q' : P1 S') (e : Q'.P = P') (a : Q'.A ⟶ Q.A) (a' : Q'.A' ⟶ Q.A'), eqToHom e ≫ p' = Q'.p ∧
      IsPullback a Q'.j Q.j (eqToHom e ≫ g') ∧ IsPullback a' Q'.j' Q.j' (eqToHom e ≫ g') ∧
      fn a Q.t = Q'.t ∧ fn a' Q.t' = Q'.t' :=
  ⟨Q.projLineBaseChange sq, rfl, pullback.fst _ _, pullback.fst _ _, Category.id_comp p',
    by show IsPullback (pullback.fst Q.j g') (pullback.snd Q.j g') Q.j (eqToHom (rfl : P' = P') ≫ g')
       rw [eqToHom_refl, Category.id_comp]; exact IsPullback.of_hasPullback Q.j g',
    by show IsPullback (pullback.fst Q.j' g') (pullback.snd Q.j' g') Q.j' (eqToHom (rfl : P' = P') ≫ g')
       rw [eqToHom_refl, Category.id_comp]; exact IsPullback.of_hasPullback Q.j' g', rfl, rfl⟩

theorem P1.exists_inf' (Q : P1 S) : ∃ i : S ⟶ Q.P, i ≫ Q.p = 𝟙 S ∧ IsClosedImmersion i ∧
    Set.range i = (Set.range Q.j)ᶜ := by
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := Q.a1' S (𝟙 S) (fun _ => 0)
  have hs2' : fn s Q.t' = 0 := hs2 ()
  refine ⟨s ≫ Q.j', by simpa using hs1, ?_, ?_⟩
  · have : IsClosedImmersion ((s ≫ Q.j') ≫ Q.p) := by rw [Category.assoc, hs1]; infer_instance
    exact IsClosedImmersion.of_comp _ Q.p
  ext y
  constructor
  · rintro ⟨x, rfl⟩ hx
    rw [Scheme.Hom.comp_apply] at hx
    have h1 := (Q.ov' (s x)).1 hx
    have h2 : x ∈ s ⁻¹ᵁ Q.A'.basicOpen Q.t' := h1
    rw [Scheme.preimage_basicOpen_top] at h2
    change x ∈ S.basicOpen (fn s Q.t') at h2
    rw [hs2', Scheme.basicOpen_zero] at h2
    exact h2
  · intro hy
    rcases Q.cov y with h | ⟨z, rfl⟩
    · exact absurd h hy
    have hz : z ∉ Q.A'.basicOpen Q.t' := fun h => hy ((Q.ov' z).2 h)
    set w := Q.A'.fromSpecResidueField z
    have hw : fn w Q.t' = 0 := by
      rw [← basicOpen_eq_bot_iff]
      change _ = ⊥
      rw [← Scheme.preimage_basicOpen_top]
      ext u
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, w,
        Scheme.fromSpecResidueField_apply]
      simpa using hz
    obtain ⟨b, -, hb⟩ := Q.a1' _ (w ≫ Q.j' ≫ Q.p) (fun _ => 0)
    have e1 := hb w ⟨rfl, fun _ => hw⟩
    have e2 := hb ((w ≫ Q.j' ≫ Q.p) ≫ s) ⟨by rw [Category.assoc, hs1, Category.comp_id],
      fun _ => by rw [fn_comp_g2, hs2']; exact map_zero _⟩
    obtain ⟨pt, hpt⟩ : z ∈ Set.range w := by simp [w, Scheme.range_fromSpecResidueField]
    refine ⟨(w ≫ Q.j' ≫ Q.p) pt, ?_⟩
    show Q.j' (((w ≫ Q.j' ≫ Q.p) ≫ s) pt) = Q.j' z
    rw [e2, ← e1, hpt]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem fn_specMap_g2 {R S : CommRingCat} (f : R ⟶ S) (x : R) :
    fn (Spec.map f) ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  rw [fn, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem IsAff.of_iso_g2 {A A' S : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (u : A' ⟶ A)
    [IsIso u] : IsAff (u ≫ f) (fun i => fn u (t i)) := by
  intro T g s
  obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := h T g s
  refine ⟨a ≫ inv u, ⟨by simp [ha1], fun i => ?_⟩, fun b ⟨hb1, hb2⟩ => ?_⟩
  · rw [← fn_comp_g2, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ha2]
  · have := hu (b ≫ u) ⟨by rw [Category.assoc, hb1], fun i => by rw [fn_comp_g2]; exact hb2 i⟩
    rw [← this, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem projLine_exists_algEquiv_away (R : Type) [CommRing R] (i k : Fin 2) (hik : i ≠ k) :
    ∃ e : Polynomial R ≃ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X i),
      e Polynomial.X = ProjSpace.ratio R 1 i k := by
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R 1 i
    (fun l => if l = i then (1 : Polynomial R) else Polynomial.X) (by simp)
  let φ := Polynomial.aeval (R := R) (ProjSpace.ratio R 1 i k)
  have h1 : ψ.comp φ = AlgHom.id R _ := by
    apply Polynomial.algHom_ext
    simp [φ, hψ, Ne.symm hik]
  have h2 : φ.comp ψ = AlgHom.id R _ := by
    apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R 1 i)
    rintro _ ⟨l, rfl⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, hψ, AlgHom.coe_id, id_eq]
    by_cases hl : l = i
    · subst hl; simp [ProjSpace.ratio_self]
    · have : l = k := by revert hik hl; fin_cases i <;> fin_cases k <;> fin_cases l <;> simp
      subst this; simp [hl, φ]
  exact ⟨AlgEquiv.ofAlgHom φ ψ h2 h1, by simp [φ]⟩

theorem projLine_chart_isA1 (R : Type) [CommRing R] (i k : Fin 2) (hik : i ≠ k) :
    IsAffineLineOver (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos ≫ ProjSpace.π R 1)
      ((Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 i k)) := by
  obtain ⟨e, he⟩ := projLine_exists_algEquiv_away R i k hik
  let u := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have h1 : Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos ≫ ProjSpace.π R 1 =
      u ≫ specMapOfRingHom₂ (algebraMap R (Polynomial R)) := by
    rw [ProjSpace.awayι_comp_π, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simpa using (e.commutes r).symm
  have h2 : (Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 i k) =
      fn u ((Scheme.ΓSpecIso (.of (Polynomial R))).inv Polynomial.X) := by
    rw [fn_specMap_g2, ← he]; rfl
  rw [h1, IsAffineLineOver, h2]
  exact (isA1_spec R).of_iso_g2 u



theorem projLine_ratio_mul (R : Type) [CommRing R] :
    awayMap (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (ProjSpace.X_mem_one R 1 1)
        (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) R)) rfl (ProjSpace.ratio R 1 0 1) *
      awayMap (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (ProjSpace.X_mem_one R 1 0)
        (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) R)) (mul_comm _ _)
        (ProjSpace.ratio R 1 1 0) = 1 := by
  rw [ProjSpace.ratio, ProjSpace.ratio, awayMap_mk, awayMap_mk]
  apply val_injective
  rw [val_mul, Away.val_mk, Away.val_mk, val_one, Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

theorem projLine_chart_cover (R : Type) [CommRing R] (x : Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R)) :
    x ∈ Set.range (Proj.awayι _ (MvPolynomial.X 0) (ProjSpace.X_mem_one R 1 0) one_pos) ∨
      x ∈ Set.range (Proj.awayι _ (MvPolynomial.X 1) (ProjSpace.X_mem_one R 1 1) one_pos) := by
  have := (ProjSpace.affineOpenCover R 1).openCover.covers x
  obtain ⟨k, hk⟩ : ∃ k : Fin (1 + 1), x ∈ Set.range (Proj.awayι _ (MvPolynomial.X k) (ProjSpace.X_mem_one R 1 k) one_pos) :=
    ⟨_, this⟩
  fin_cases k
  exacts [Or.inl hk, Or.inr hk]

theorem projLine_mem_chart_iff_mem_basicOpen (R : Type) [CommRing R] (i k : Fin 2)
    (x : Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X i)))) :
    Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos x ∈
      Set.range (Proj.awayι _ (MvPolynomial.X k) (ProjSpace.X_mem_one R 1 k) one_pos) ↔
      x ∈ (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 i k)) := by
  have e1 : Set.range (Proj.awayι _ (MvPolynomial.X k) (ProjSpace.X_mem_one R 1 k) one_pos) =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X k) : Set _) := by
    rw [← Proj.opensRange_awayι _ _ (ProjSpace.X_mem_one R 1 k) one_pos]; rfl
  have e2 : Away.isLocalizationElem (ProjSpace.X_mem_one R 1 i) (ProjSpace.X_mem_one R 1 k) =
      ProjSpace.ratio R 1 i k := by
    apply val_injective; simp [ProjSpace.ratio, Away.val_mk]
  rw [e1, basicOpen_eq_of_affine]
  change x ∈ (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R 1 i) one_pos ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X k)) ↔ _
  rw [Proj.awayι_preimage_basicOpen _ (ProjSpace.X_mem_one R 1 i) one_pos (ProjSpace.X_mem_one R 1 k) one_pos, e2]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {W X Y Z S : SmallScheme₂}

theorem spec_field_point_eq_closedPoint {Ω : Type} [Field Ω] (a : Sp Ω) : a = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _

theorem factor_of_pt_c3 {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Y) (v : X ⟶ Y) [IsOpenImmersion v]
    (hx : x (IsLocalRing.closedPoint Ω) ∈ Set.range v) : ∃ m : Sp Ω ⟶ X, m ≫ v = x := by
  refine ⟨IsOpenImmersion.lift v x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨a, rfl⟩; rw [spec_field_point_eq_closedPoint a]; exact hx

theorem isOpenImmersion_of_section_c3 (p : Y ⟶ S) [Etale p] (s : S ⟶ Y) (hs : s ≫ p = 𝟙 S) :
    IsOpenImmersion s := by
  have : Etale (s ≫ p) := by rw [hs]; infer_instance
  have : Etale s := Etale.of_comp s p
  have : IsSplitMono s := ⟨⟨⟨p, hs⟩⟩⟩
  exact IsOpenImmersion.of_flat_of_mono s

theorem isClosedImmersion_of_section_c3 (p : Y ⟶ S) [IsSeparated p] (s : S ⟶ Y) (hs : s ≫ p = 𝟙 S) :
    IsClosedImmersion s := by
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s p

theorem section_eq_c3 {Ω : Type} [Field Ω] (p : Y ⟶ Sp Ω) (s s' : Sp Ω ⟶ Y) [IsOpenImmersion s']
    (hs : s ≫ p = 𝟙 _) (hs' : s' ≫ p = 𝟙 _)
    (hx : s (IsLocalRing.closedPoint Ω) ∈ Set.range s') : s = s' := by
  obtain ⟨m, hm⟩ := factor_of_pt_c3 s s' hx
  have : m = 𝟙 _ := by simpa [hs, hs'] using congrArg (· ≫ p) hm
  rw [← hm, this, Category.id_comp]

theorem finite_sections_c3 {Ω : Type} [Field Ω] (p : Y ⟶ Sp Ω) [Etale p] [QuasiCompact p] [LocallyOfFiniteType p] :
    Finite {s : Sp Ω ⟶ Y // s ≫ p = 𝟙 _} := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := {}
  have ho : ∀ s : {s : Sp Ω ⟶ Y // s ≫ p = 𝟙 _}, IsOpenImmersion s.1 :=
    fun s => isOpenImmersion_of_section_c3 p s.1 s.2
  let A : Set Y := ⋃ s : {s : Sp Ω ⟶ Y // s ≫ p = 𝟙 _}, Set.range s.1
  have hA : IsCompact A := TopologicalSpace.NoetherianSpace.isCompact A
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun s : {s : Sp Ω ⟶ Y // s ≫ p = 𝟙 _} => Set.range s.1)
    (fun s => (ho s).base_open.isOpen_range) subset_rfl
  refine Set.finite_univ_iff.mp ((t.finite_toSet).subset fun s _ => ?_)
  have : s.1 (IsLocalRing.closedPoint Ω) ∈ A := Set.mem_iUnion.mpr ⟨s, ⟨_, rfl⟩⟩
  obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (ht this)
  have := ho i
  have : s = i := Subtype.ext (section_eq_c3 p s.1 i.1 s.2 i.2 hmem)
  exact this ▸ hi

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projLine_chart_ratio_mul_eq_one (R : Type) [CommRing R] (T : SmallScheme₂)
    (a : T ⟶ Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X 0))))
    (a' : T ⟶ Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X 1))))
    (h : a ≫ Proj.awayι _ (MvPolynomial.X 0) (ProjSpace.X_mem_one R 1 0) one_pos =
      a' ≫ Proj.awayι _ (MvPolynomial.X 1) (ProjSpace.X_mem_one R 1 1) one_pos) :
    fn a ((Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 0 1)) *
      fn a' ((Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 1 0)) = 1 := by
  let Φ := Proj.pullbackAwayιIso (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (ProjSpace.X_mem_one R 1 0)
    one_pos (ProjSpace.X_mem_one R 1 1) one_pos
    (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) R)) rfl
  obtain ⟨b, hb⟩ : ∃ b, b = pullback.lift a a' h ≫ Φ.hom := ⟨_, rfl⟩
  have ha : a = b ≫ Spec.map (CommRingCat.ofHom (awayMap (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R)
      (ProjSpace.X_mem_one R 1 1) (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) R)) rfl)) := by
    rw [hb]; simp [Φ]; exact (pullback.lift_fst _ _ _).symm
  have ha' : a' = b ≫ Spec.map (CommRingCat.ofHom (awayMap (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R)
      (ProjSpace.X_mem_one R 1 0) (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) R))
      (mul_comm _ _))) := by
    rw [hb]; simp [Φ]; exact (pullback.lift_snd _ _ _).symm
  rw [ha, ha', fn_comp_g2 b, fn_comp_g2 b, fn_specMap_g2, fn_specMap_g2, ← map_mul, ← map_mul]
  erw [projLine_ratio_mul R, map_one, map_one]

def P1R (R : Type) [CommRing R] : P1 (Sp R) where
  P := Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R)
  p := ProjSpace.π R 1
  A := Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X 0)))
  j := Proj.awayι _ (MvPolynomial.X 0) (ProjSpace.X_mem_one R 1 0) one_pos
  t := (Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 0 1)
  A' := Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) R) (MvPolynomial.X 1)))
  j' := Proj.awayι _ (MvPolynomial.X 1) (ProjSpace.X_mem_one R 1 1) one_pos
  t' := (Scheme.ΓSpecIso _).inv (ProjSpace.ratio R 1 1 0)
  a1 := projLine_chart_isA1 R 0 1 (by decide)
  a1' := projLine_chart_isA1 R 1 0 (by decide)
  cov := projLine_chart_cover R
  ov := projLine_mem_chart_iff_mem_basicOpen R 0 1
  ov' := projLine_mem_chart_iff_mem_basicOpen R 1 0
  inv := projLine_chart_ratio_mul_eq_one R

theorem P1.nonempty' (S : SmallScheme₂) : Nonempty (P1 S) := by
  obtain ⟨Q', -⟩ := (P1R ℤ).bc' (IsPullback.of_hasPullback (P1R ℤ).p (specZIsTerminal.from S))
  exact ⟨Q'⟩



theorem IsProj.isProper' {X : SmallScheme₂} {R : Type} [CommRing R] {f : X ⟶ Sp R} (hf : IsProj f) : IsProper f := by
  obtain ⟨M, i, hi, rfl⟩ := hf
  infer_instance

theorem IsProj.bc' {X : SmallScheme₂} {R R' : Type} [CommRing R] [CommRing R'] {f : X ⟶ Sp R} (hf : IsProj f) (φ : R →+* R')
    {X' : SmallScheme₂} {f' : X' ⟶ Sp R'} {g' : X' ⟶ X} (sq : IsPullback g' f' f (specMapOfRingHom₂ φ)) : IsProj f' := by
  obtain ⟨M, i, hi, hif⟩ := hf
  letI := φ.toAlgebra
  have sqP := ProjSpace.isPullback_map R R' M
  have w : (g' ≫ i) ≫ ProjSpace.π R M = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, hif, sq.w]
  refine ⟨M, sqP.lift (g' ≫ i) f' w, ?_, sqP.lift_snd _ _ _⟩
  have s : IsPullback g' (sqP.lift (g' ≫ i) f' w ≫ ProjSpace.π R' M) (i ≫ ProjSpace.π R M)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
    rw [sqP.lift_snd, hif]; exact sq
  have l := IsPullback.of_bot s (sqP.lift_fst _ _ _).symm sqP
  exact MorphismProperty.of_isPullback (P := @IsFinite) l hi

theorem projSpace_zero_isFinite (R : Type) [CommRing R] : IsFinite (ProjSpace.π R 0) := by
  let j := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) (MvPolynomial.X 0)
    (ProjSpace.X_mem_one R 0 0) one_pos
  have hsurj : Surjective j := by
    refine ⟨fun x => ?_⟩
    have := (ProjSpace.affineOpenCover R 0).openCover.covers x
    obtain ⟨k, hk⟩ : ∃ k : Fin (0 + 1), x ∈ Set.range (Proj.awayι _ (MvPolynomial.X k)
      (ProjSpace.X_mem_one R 0 k) one_pos) := ⟨_, this⟩
    rwa [show k = 0 from Fin.fin_one_eq_zero k] at hk
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).2 ⟨inferInstance, hsurj⟩
  have hfin : (algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) (MvPolynomial.X 0))).Finite := by
    apply RingHom.Finite.of_surjective
    intro y
    have hy : y ∈ (⊥ : Subalgebra R _) := by
      have h1 : y ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R 0 0)) := by
        rw [ProjSpace.adjoin_range_ratio]; trivial
      refine Algebra.adjoin_le ?_ h1
      rintro _ ⟨l, rfl⟩
      rw [show l = 0 from Fin.fin_one_eq_zero l, ProjSpace.ratio_self]
      exact one_mem _
    exact Algebra.mem_bot.1 hy
  have e : ProjSpace.π R 0 = inv j ≫ Spec.map (CommRingCat.ofHom (algebraMap R
      (Away (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) (MvPolynomial.X 0)))) := by
    rw [← ProjSpace.awayι_comp_π, IsIso.inv_hom_id_assoc]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R
      (Away (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) (MvPolynomial.X 0))))) := by
    rw [IsFinite.SpecMap_iff]; exact hfin
  rw [e]; infer_instance
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

abbrev cA {A : Type} [CommRing A] {T : SmallScheme₂} (f : T ⟶ Sp A) : A →+* Γ(T, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

theorem gen_A1 {A : Type} [CommRing A] {T : SmallScheme₂} {f : T ⟶ Sp A} {t : Γ(T, ⊤)} (h : IsAffineLineOver f t)
    (r : Γ(T, ⊤)) : ∃ P : A[X], r = P.eval₂ (cA f) t := by
  obtain ⟨β, ⟨hβ1, hβ2⟩, -⟩ := isA1_spec A T f (fun _ => t)
  obtain ⟨α, ⟨hα1, hα2⟩, -⟩ := h (Sp A[X]) (specMapOfRingHom₂ (algebraMap A A[X]))
    (fun _ => (Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X)
  have hid : β ≫ α = 𝟙 T := by
    obtain ⟨_, -, hu⟩ := h T f (fun _ => t)
    have e1 := hu (β ≫ α) ⟨by rw [Category.assoc, hα1, hβ1], fun i => by
      change β.appTop (α.appTop t) = t
      exact (congrArg (fun z => β.appTop z) (hα2 i)).trans (hβ2 i)⟩
    have e2 := hu (𝟙 T) ⟨Category.id_comp _, fun _ => rfl⟩
    rw [e1, e2]
  have key : β.appTop.hom.comp (Scheme.ΓSpecIso (.of A[X])).inv.hom = Polynomial.eval₂RingHom (cA f) t := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ← hβ1]
      change β.appTop ((Scheme.ΓSpecIso (.of A[X])).inv (algebraMap A A[X] a)) =
        β.appTop ((specMapOfRingHom₂ (algebraMap A A[X])).appTop ((Scheme.ΓSpecIso (.of A)).inv a))
      congr 1
      exact congrArg (fun φ => φ.hom a)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A A[X])))
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact hβ2 ()
  refine ⟨(Scheme.ΓSpecIso (.of A[X])).hom (α.appTop r), ?_⟩
  have := congrArg (fun φ => φ ((Scheme.ΓSpecIso (.of A[X])).hom (α.appTop r))) key
  simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at this
  rw [← this]
  change r = β.appTop (((Scheme.ΓSpecIso (.of A[X])).hom ≫ (Scheme.ΓSpecIso (.of A[X])).inv) (α.appTop r))
  rw [Iso.hom_inv_id, CommRingCat.id_apply]
  change r = (β ≫ α).appTop r
  rw [hid]; rfl

end AffineLineCharts
end EtaleCohomologyTheory
end
end

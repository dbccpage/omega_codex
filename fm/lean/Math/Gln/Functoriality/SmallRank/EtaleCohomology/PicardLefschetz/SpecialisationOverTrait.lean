import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz

def SmoothTraitGenericRestriction : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K] [Algebra O K]
  [Trait O K], IsUnit (l : O) → ∀ (U U' : SmallScheme₂) [IsQuasiCompactSeparated U] (f : U ⟶ Sp O) [Smooth f] (f' : U' ⟶ Sp K) (g : U' ⟶ U),
    IsPullback g f' f (specMapOfRingHom₂ (algebraMap O K)) → ∀ i : ℤ, Function.Bijective (puL Λ g i)

def ProperTraitSpecialRestriction : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K] [Algebra O K]
  [Trait O K], IsUnit (l : O) → ∀ (X Xs : SmallScheme₂) (f : X ⟶ Sp O), IsProj f →
    ∀ (fs : Xs ⟶ Sp (IsLocalRing.ResidueField O)) (g : Xs ⟶ X),
    IsPullback g fs f (specMapOfRingHom₂ (IsLocalRing.residue O)) → ∀ i : ℤ, Function.Bijective (puL Λ g i)

def MayerVietorisExtension : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (X : SmallScheme₂) [IsQuasiCompactSeparated X] (V₁ V₂ : X.Opens),
  V₁ ⊔ V₂ = ⊤ → ∀ (i : ℤ) (a : EtaleHypercohomology (done Λ (V₁ ⊓ V₂ : X.Opens).toScheme) i),
    (∃ b : EtaleHypercohomology (done Λ V₁.toScheme) i, puL Λ (X.homOfLE inf_le_left) i b = a) →
    (∃ b : EtaleHypercohomology (done Λ V₂.toScheme) i, puL Λ (X.homOfLE inf_le_right) i b = a) →
    ∃ c : EtaleHypercohomology (done Λ X) i, puL Λ (V₁ ⊓ V₂ : X.Opens).ι i c = a

section lc
variable (Λ : Type) [CommRing Λ] {U X : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι]

def shriekConstantSheaf : D Λ X := (exists_isEtaleShriek_of_isOpenImmersion ι (done Λ U)).choose
def jη : done Λ U ⟶ (derivedEtalePullback Λ ι).obj (shriekConstantSheaf Λ ι) := (exists_isEtaleShriek_of_isOpenImmersion ι (done Λ U)).choose_spec.choose
theorem isEtaleShriek_jEta : IsEtaleShriek (jη Λ ι) := (exists_isEtaleShriek_of_isOpenImmersion ι (done Λ U)).choose_spec.choose_spec.1
theorem exists_shiftedHom_unit_comp_eq_uIso_inv : ∃ a : ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) (0 : ℤ),
    (ShiftedHom.mk₀ 0 rfl (jη Λ ι)).comp (a.map (derivedEtalePullback Λ ι)) (add_zero 0) = ShiftedHom.mk₀ 0 rfl (uIso Λ ι).inv :=
  (isEtaleShriek_jEta Λ ι 0 (done Λ X)).2 _
def jc : shriekConstantSheaf Λ ι ⟶ done Λ X := (exists_shiftedHom_unit_comp_eq_uIso_inv Λ ι).choose ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app _
theorem lc_ex : ∃ (Z : D Λ X) (g : done Λ X ⟶ Z) (h : Z ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧),
    Triangle.mk (jc Λ ι) g h ∈ distTriang (D Λ X) := distinguished_cocone_triangle _
def lcC : D Λ X := (lc_ex Λ ι).choose
abbrev LocalCohomology₂ (k : ℤ) : Type 1 := ShiftedHom (lcC Λ ι) (done Λ X) k
end lc

def LocalCohomologyLongExact : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (U X : SmallScheme₂) (ι : U ⟶ X) [IsOpenImmersion ι] (i : ℤ),
  ∃ (δ : EtaleHypercohomology (done Λ U) i →ₗ[Λ] LocalCohomology₂ Λ ι (i + 1)) (ρ : LocalCohomology₂ Λ ι (i + 1) →ₗ[Λ] EtaleHypercohomology (done Λ X) (i + 1)),
    LinearMap.ker δ = LinearMap.range (puL Λ ι i) ∧ LinearMap.ker ρ = LinearMap.range δ ∧
    LinearMap.ker (puL Λ ι (i + 1)) = LinearMap.range ρ

def LocalCohomologyEtaleExcision : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (U X U' W : SmallScheme₂) [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated W] (ι : U ⟶ X)
  [IsOpenImmersion ι] (ι' : U' ⟶ W) [IsOpenImmersion ι'] (e : W ⟶ X) [Etale e] (e' : U' ⟶ U),
  IsPullback e' ι' ι e → ∀ (x : X) (w : W), (Set.range ι)ᶜ = {x} → e ⁻¹' {x} = {w} →
    IsSepClosed (X.residueField x) → ∀ i : ℤ, Nonempty (LocalCohomology₂ Λ ι i ≃ₗ[Λ] LocalCohomology₂ Λ ι' i)

def DoublePointLocalCohomology : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
    let A := MvPolynomial (Fin (2 * m)) O ⧸ Ideal.span {∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π}
    let U : (Sp A).Opens := ⨆ i, (Sp A).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
      (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    ∃ c : LocalCohomology₂ Λ U.ι (2 * m : ℤ), Submodule.span Λ {c} = ⊤

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz

abbrev affineQuadricFamilyRing (O : Type) [CommRing O] (m : ℕ) (π : O) : Type :=
  MvPolynomial (Fin (2 * m)) O ⧸ Ideal.span {∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π}
def puncturedQuadricFamily (O : Type) [CommRing O] (m : ℕ) (π : O) : (Sp (affineQuadricFamilyRing O m π)).Opens :=
  ⨆ i, (Sp (affineQuadricFamilyRing O m π)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (affineQuadricFamilyRing O m π))).inv
    (Ideal.Quotient.mk _ (MvPolynomial.X i)))

def NodeLocalStep : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (Y : SmallScheme₂) [IsQuasiCompactSeparated Y] (U : Y.Opens) (y : Y), (U : Set Y)ᶜ = {y} → IsSepClosed (Y.residueField y) →
  ∀ (W : SmallScheme₂) [IsQuasiCompactSeparated W] (e : W ⟶ Y) [Etale e] (w : W), e.base ⁻¹' {y} = {w} →
  ∀ (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ], φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w} →
    ∃ c : EtaleHypercohomology (done Λ U.toScheme) ((2 * m - 1 : ℕ) : ℤ), ∀ a : EtaleHypercohomology (done Λ U.toScheme) ((2 * m - 1 : ℕ) : ℤ),
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ Y) ((2 * m - 1 : ℕ) : ℤ)), a = lam • c + puL Λ U.ι ((2 * m - 1 : ℕ) : ℤ) b

def DoublePointLocalCohomologyQuad : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
    ∃ c : LocalCohomology₂ Λ (puncturedQuadricFamily O m π).ι (2 * m : ℤ), Submodule.span Λ {c} = ⊤

theorem qloc' (h : DoublePointLocalCohomology) : DoublePointLocalCohomologyQuad := fun Λ _ l k _ O K _ _ _ _ h2 π h0 h1 m hm => h Λ l k O K h2 π h0 h1 m hm

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyReduction

def qpt {A k : Type} [CommRing A] [Field k] (g : A →+* k) : Sp A :=
  (Spec.map (CommRingCat.ofHom g)) (IsLocalRing.closedPoint k)

theorem mem_qpt_asIdeal_iff_map_eq_zero {A k : Type} [CommRing A] [Field k] (g : A →+* k) (x : A) :
    x ∈ (qpt g).asIdeal ↔ g x = 0 := by
  have : x ∈ (qpt g).asIdeal ↔ g x ∈ IsLocalRing.maximalIdeal k := Iff.rfl
  rw [this, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

theorem resField_alg {A k : Type} [CommRing A] [Field k] [IsAlgClosed k] (g : A →+* k)
    (hg : Function.Surjective g) : IsSepClosed ((Sp A).residueField (qpt g)) := by
  let f : Spec (.of k) ⟶ Sp A := Spec.map (CommRingCat.ofHom g)
  have h1 := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k (Sp A) f
  let a := (Sp A).descResidueField (Scheme.stalkClosedPointTo f)
  let h := Spec.preimage ((Sp A).fromSpecResidueField (f (IsLocalRing.closedPoint k)))
  have h2 : h ≫ a = CommRingCat.ofHom g := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact h1
  have hs : Function.Surjective a.hom := by
    intro z
    obtain ⟨x, rfl⟩ := hg z
    refine ⟨h.hom x, ?_⟩
    have := congrArg (fun t => t.hom x) h2
    simpa using this
  let e : ((Sp A).residueField (f (IsLocalRing.closedPoint k))) ≃+* k :=
    RingEquiv.ofBijective a.hom ⟨a.hom.injective, hs⟩
  have : IsAlgClosed ((Sp A).residueField (f (IsLocalRing.closedPoint k))) :=
    IsAlgClosed.of_ringEquiv k _ e.symm
  exact inferInstanceAs (IsSepClosed ((Sp A).residueField (f (IsLocalRing.closedPoint k))))

variable (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (π : O)

def gq (hπ : ¬ IsUnit π) : affineQuadricFamilyRing O m π →+* IsLocalRing.ResidueField O :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue O).comp MvPolynomial.constantCoeff) (by
    have : Ideal.span {∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π} ≤
        RingHom.ker ((IsLocalRing.residue O).comp
          (MvPolynomial.constantCoeff (σ := Fin (2 * m)) (R := O))) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have h0 : IsLocalRing.residue O π = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff]; exact hπ
      simp [h0]
    exact fun a ha => this ha)

theorem gq_mk_eq_residue_constantCoeff (hπ : ¬ IsUnit π) (f : MvPolynomial (Fin (2 * m)) O) :
    gq O m π hπ (Ideal.Quotient.mk _ f) = IsLocalRing.residue O (MvPolynomial.constantCoeff f) := rfl

theorem gq_surjective (hπ : ¬ IsUnit π) : Function.Surjective (gq O m π hπ) := by
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨Ideal.Quotient.mk _ (MvPolynomial.C a), by rw [gq_mk_eq_residue_constantCoeff]; simp⟩

variable {O m π}

theorem mem_puncturedQuadric_iff_mk_X_notMem (P : Sp (affineQuadricFamilyRing O m π)) : P ∈ puncturedQuadricFamily O m π ↔
    ∃ i, (Ideal.Quotient.mk _ (MvPolynomial.X i) : affineQuadricFamilyRing O m π) ∉ P.asIdeal := by
  unfold puncturedQuadricFamily
  rw [TopologicalSpace.Opens.mem_iSup]
  refine exists_congr fun i => ?_
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem compl_puncturedQuadric_eq_singleton (K : Type) [Field K] [Algebra O K] [Trait O K] (h0 : π ≠ 0) (hπ : ¬ IsUnit π) :
    (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {qpt (gq O m π hπ)} := by
  ext P
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe, mem_puncturedQuadric_iff_mk_X_notMem, not_exists, not_not]
  constructor
  · intro hP
    have hc : Function.Surjective (gq O m π hπ) := gq_surjective O m π hπ
    let c : O →+* affineQuadricFamilyRing O m π := (Ideal.Quotient.mk _).comp MvPolynomial.C
    have hπP : π ∈ P.asIdeal.comap c := by
      have h1 : c π = ∑ i, (Ideal.Quotient.mk _ (MvPolynomial.X i) : affineQuadricFamilyRing O m π) ^ 2 := by
        have : (Ideal.Quotient.mk (Ideal.span {∑ i : Fin (2 * m), (MvPolynomial.X i) ^ 2 - MvPolynomial.C π}))
            (∑ i : Fin (2 * m), (MvPolynomial.X i) ^ 2 - MvPolynomial.C π) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        rw [map_sub, map_sum, sub_eq_zero] at this
        simpa [c] using this.symm
      rw [Ideal.mem_comap, h1]
      exact Ideal.sum_mem _ fun i _ => Ideal.pow_mem_of_mem _ (hP i) 2 (by norm_num)
    have hmax : P.asIdeal.comap c = IsLocalRing.maximalIdeal O := by
      rcases Trait.two (K := K) _ (by haveI := P.isPrime; exact Ideal.comap_isPrime c P.asIdeal) with h | h
      · rw [h] at hπP; exact absurd ((Ideal.mem_bot).1 hπP) h0
      · exact h
    have hle : (qpt (gq O m π hπ)).asIdeal ≤ P.asIdeal := by
      intro x hx
      rw [mem_qpt_asIdeal_iff_map_eq_zero] at hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [gq_mk_eq_residue_constantCoeff, IsLocalRing.residue_eq_zero_iff, ← hmax, Ideal.mem_comap] at hx
      have hr : (Ideal.Quotient.mk P.asIdeal).comp (Ideal.Quotient.mk _) =
          ((Ideal.Quotient.mk P.asIdeal).comp c).comp MvPolynomial.constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [c]
        · intro i
          simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hP i)
      have := congrArg (fun t => t f) hr
      simp only [RingHom.comp_apply] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem, this]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hx
    have hM : (qpt (gq O m π hπ)).asIdeal.IsMaximal := by
      have : (qpt (gq O m π hπ)).asIdeal = RingHom.ker (gq O m π hπ) := by
        ext x; rw [mem_qpt_asIdeal_iff_map_eq_zero, RingHom.mem_ker]
      rw [this]
      exact RingHom.ker_isMaximal_of_surjective _ hc
    exact PrimeSpectrum.ext (hM.eq_of_le P.isPrime.ne_top hle).symm
  · rintro rfl i
    rw [mem_qpt_asIdeal_iff_map_eq_zero, gq_mk_eq_residue_constantCoeff]
    simp

end DworkFamily.DworkPicardLefschetz.LocalCohomologyReduction
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyExactness

section abstractTri
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A B Z M : C}
  {f : A ⟶ B} {g : B ⟶ Z} {h : Z ⟶ A⟦(1 : ℤ)⟧}

abbrev con (h : Z ⟶ A⟦(1 : ℤ)⟧) {k : ℤ} (a : ShiftedHom A M k) : ShiftedHom Z M (k + 1) :=
  ShiftedHom.comp (show ShiftedHom Z A (1 : ℤ) from h) a rfl

theorem con_eq {k : ℤ} (a : ShiftedHom A M k) :
    (con h a : Z ⟶ M⟦k + 1⟧) = h ≫ (a : A ⟶ M⟦k⟧)⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' C k 1 (k + 1) rfl).inv.app M := rfl

theorem ex_mid (hT : Triangle.mk f g h ∈ distTriang C) {k : ℤ} (x : B ⟶ M⟦k⟧) :
    f ≫ x = 0 ↔ ∃ y : Z ⟶ M⟦k⟧, x = g ≫ y := by
  constructor
  · intro hx
    exact Triangle.yoneda_exact₂ _ hT x hx
  · rintro ⟨y, rfl⟩
    have : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Category.assoc, this, zero_comp]

theorem ex_cone (hT : Triangle.mk f g h ∈ distTriang C) {k : ℤ} (y : Z ⟶ M⟦k + 1⟧) :
    g ≫ y = 0 ↔ ∃ a : ShiftedHom A M k, y = con h a := by
  constructor
  · intro hy
    obtain ⟨w, hw'⟩ : ∃ w : A⟦(1 : ℤ)⟧ ⟶ M⟦k + 1⟧, y = h ≫ w := Triangle.yoneda_exact₃ _ hT y hy
    have hs : ∃ a : A ⟶ M⟦k⟧, (shiftFunctor C (1 : ℤ)).map a =
        w ≫ (shiftFunctorAdd' C k 1 (k + 1) rfl).hom.app M := (shiftFunctor C (1 : ℤ)).map_surjective _
    obtain ⟨a, ha⟩ := hs
    refine ⟨show ShiftedHom A M k from a, ?_⟩
    change y = h ≫ (shiftFunctor C (1 : ℤ)).map a ≫ (shiftFunctorAdd' C k 1 (k + 1) rfl).inv.app M
    rw [ha, Category.assoc, Iso.hom_inv_id_app]
    exact hw'.trans (congrArg (h ≫ ·) (Category.comp_id w).symm)
  · rintro ⟨a, rfl⟩
    have : g ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [con_eq, ← Category.assoc, this, zero_comp]

theorem ex_sub (hT : Triangle.mk f g h ∈ distTriang C) {k : ℤ} (a : ShiftedHom A M k) :
    con h a = 0 ↔ ∃ x : B ⟶ M⟦k⟧, (a : A ⟶ M⟦k⟧) = f ≫ x := by
  constructor
  · intro ha
    have h0 : h ≫ (a : A ⟶ M⟦k⟧)⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorAdd' C k 1 (k + 1) rfl).inv.app M), Category.assoc, zero_comp]
      exact ha
    have hR := rot_of_distTriang _ (rot_of_distTriang _ hT)
    obtain ⟨y, hy⟩ : ∃ y : B⟦(1 : ℤ)⟧ ⟶ (M⟦k⟧)⟦(1 : ℤ)⟧, (a : A ⟶ M⟦k⟧)⟦(1 : ℤ)⟧' = (-f⟦(1 : ℤ)⟧') ≫ y :=
      Triangle.yoneda_exact₂ _ hR ((a : A ⟶ M⟦k⟧)⟦(1 : ℤ)⟧') h0
    obtain ⟨y', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective y
    refine ⟨-y', (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
    refine hy.trans ?_
    rw [Preadditive.comp_neg, Preadditive.neg_comp, (shiftFunctor C (1 : ℤ)).map_neg, CategoryTheory.Functor.map_comp]
  · rintro ⟨x, hx⟩
    have : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [con_eq]
    change h ≫ (shiftFunctor C (1 : ℤ)).map (a : A ⟶ M⟦k⟧) ≫ _ = 0
    rw [hx, CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% this, zero_comp]
end abstractTri

section lc
variable (Λ : Type) [CommRing Λ] {U X : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι]

def al (k : ℤ) : ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) k →ₗ[Λ] EtaleHypercohomology (done Λ U) k where
  toFun a := DerivedArrowOver.ofD (((ShiftedHom.mk₀ 0 rfl (jη Λ ι)).comp (a.map (derivedEtalePullback Λ ι)) (add_zero k)).comp
    (ShiftedHom.mk₀ 0 rfl (uIso Λ ι).hom) (zero_add k))
  map_add' a b := by
    rw [ShiftedHom.map_add, ShiftedHom.comp_add, ShiftedHom.add_comp, DerivedArrowOver.ofD_add']
  map_smul' r a := by
    rw [ShiftedHom.map_smul, ShiftedHom.comp_smul, ShiftedHom.smul_comp, DerivedArrowOver.ofD_smul']; rfl

theorem al_bijective (k : ℤ) : Function.Bijective (al Λ ι k) := by
  have h1 := isEtaleShriek_jEta Λ ι k (done Λ X)
  have h2 : Function.Bijective fun x : ShiftedHom (done Λ U) ((derivedEtalePullback Λ ι).obj (done Λ X)) k =>
      x.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ ι).hom) (zero_add k) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y => y.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ ι).inv) (zero_add k), fun x => ?_, fun y => ?_⟩
    · simp only [SH.comp_mk0]
      change (x ≫ _) ≫ _ = x
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    · simp only [SH.comp_mk0]
      change (y ≫ _) ≫ _ = y
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
  exact (DerivedArrowOver.ofD_bijective _ _ _).comp (h2.comp h1)

theorem jEta_comp_map_jc_eq_uIso_inv : jη Λ ι ≫ (derivedEtalePullback Λ ι).map (jc Λ ι) = (uIso Λ ι).inv := by
  have hs := (exists_shiftedHom_unit_comp_eq_uIso_inv Λ ι).choose_spec
  have ha : (exists_shiftedHom_unit_comp_eq_uIso_inv Λ ι).choose = ShiftedHom.mk₀ 0 rfl (jc Λ ι) := by
    simp [jc, ShiftedHom.mk₀, shiftFunctorZero']
  rw [ha, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀] at hs
  exact (cancel_mono ((shiftFunctorZero' (D Λ U) (0 : ℤ) rfl).inv.app _)).1 hs

theorem al_jc_comp_eq_puL {k : ℤ} (x : ShiftedHom (done Λ X) (done Λ X) k) :
    al Λ ι k ((ShiftedHom.mk₀ 0 rfl (jc Λ ι)).comp x (add_zero k)) = puL Λ ι k (DerivedArrowOver.ofD x) := by
  change DerivedArrowOver.ofD _ = (DerivedArrowOver.u ι).act (DerivedArrowOver.ofD x) k
  rw [DerivedArrowOver.act_eq _ _ (zero_add k), DerivedArrowOver.comp_ofD_hom _ _ (zero_add k), DerivedArrowOver.u_hom]
  congr 1
  rw [SH.comp_mk0, SH.comp_mk0, SH.mk0_comp, SH.mk0_comp, SH.map_left]
  change (jη Λ ι ≫ (derivedEtalePullback Λ ι).map (jc Λ ι) ≫ _) ≫ _ = _
  rw [← Category.assoc, jEta_comp_map_jc_eq_uIso_inv, Category.assoc]

variable {Λ ι}
def connectingLinearMap {Z : D Λ X} (h : Z ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧) (k : ℤ) :
    ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) k →ₗ[Λ] ShiftedHom Z (done Λ X) (k + 1) where
  toFun a := con h a
  map_add' _ _ := ShiftedHom.comp_add _ _ _ _
  map_smul' _ _ := ShiftedHom.comp_smul _ _ _ _

def precompShiftedHomLinearMap {Z : D Λ X} (g : done Λ X ⟶ Z) (k : ℤ) :
    ShiftedHom Z (done Λ X) k →ₗ[Λ] EtaleHypercohomology (done Λ X) k :=
  (DerivedArrowOver.ofDEquiv (done Λ X) (done Λ X) k).toLinearMap ∘ₗ
  { toFun := fun y => (ShiftedHom.mk₀ 0 rfl g).comp y (add_zero k)
    map_add' := fun _ _ => ShiftedHom.comp_add _ _ _ _
    map_smul' := fun _ _ => ShiftedHom.comp_smul _ _ _ _ }
end lc

theorem localCohomologyLongExact_holds : LocalCohomologyLongExact := by
  intro Λ _ l k _ U X ι _ i
  have hs : ∃ (g : done Λ X ⟶ lcC Λ ι) (h : lcC Λ ι ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧),
      Triangle.mk (jc Λ ι) g h ∈ distTriang (D Λ X) := (lc_ex Λ ι).choose_spec
  obtain ⟨g, h, hT⟩ := hs
  let e := LinearEquiv.ofBijective (al Λ ι i) (al_bijective Λ ι i)
  have pu : ∀ (n : ℤ) (x : ShiftedHom (done Λ X) (done Λ X) n),
      puL Λ ι n (DerivedArrowOver.ofD x) = al Λ ι n ((ShiftedHom.mk₀ 0 rfl (jc Λ ι)).comp x (add_zero n)) :=
    fun n x => (al_jc_comp_eq_puL Λ ι x).symm
  have sur : ∀ (n : ℤ) (c : EtaleHypercohomology (done Λ X) n), ∃ x, DerivedArrowOver.ofD x = c := fun n c => (DerivedArrowOver.ofD_bijective _ _ _).2 c
  refine ⟨connectingLinearMap h i ∘ₗ e.symm.toLinearMap, precompShiftedHomLinearMap g (i + 1), ?_, ?_, ?_⟩
  · ext c
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro hc
      obtain ⟨x, hx⟩ := (ex_sub hT (e.symm c)).1 hc
      refine ⟨DerivedArrowOver.ofD x, ?_⟩
      rw [pu, SH.mk0_comp]
      have : al Λ ι i (e.symm c) = c := e.apply_symm_apply c
      rw [← this]
      exact congrArg _ hx.symm
    · rintro ⟨d, rfl⟩
      obtain ⟨x, rfl⟩ := sur i d
      rw [pu]
      have : e.symm (al Λ ι i ((ShiftedHom.mk₀ 0 rfl (jc Λ ι)).comp x (add_zero i))) = _ :=
        e.symm_apply_apply _
      rw [this]
      exact (ex_sub hT _).2 ⟨x, SH.mk0_comp _ _ _⟩
  · ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h1 : precompShiftedHomLinearMap g (i + 1) y = 0 ↔ g ≫ y = 0 := by
      refine (LinearEquiv.map_eq_zero_iff (DerivedArrowOver.ofDEquiv _ _ _)).trans ?_
      exact iff_of_eq (congrArg (· = _) (SH.mk0_comp _ _ _))
    rw [h1, ex_cone hT]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      rw [e.symm_apply_apply]
      exact ha.symm
    · rintro ⟨c, rfl⟩
      exact ⟨e.symm c, rfl⟩
  · ext c
    obtain ⟨x, rfl⟩ := sur (i + 1) c
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    rw [pu]
    have h1 : al Λ ι (i + 1) ((ShiftedHom.mk₀ 0 rfl (jc Λ ι)).comp x (add_zero _)) = 0 ↔ jc Λ ι ≫ x = 0 := by
      rw [← map_zero (al Λ ι (i + 1)), (al_bijective Λ ι (i + 1)).1.eq_iff]
      exact iff_of_eq (congrArg (· = _) (SH.mk0_comp _ _ _))
    rw [h1, ex_mid hT]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg DerivedArrowOver.ofD ((SH.mk0_comp _ _ _).trans hy.symm)⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, ((DerivedArrowOver.ofD_bijective _ _ _).1 hy).symm.trans (SH.mk0_comp _ _ _)⟩

end DworkFamily.DworkPicardLefschetz.LocalCohomologyExactness
end
end
section

theorem DworkFamily.DworkPicardLefschetz.localCohomologyLongExact_holds₂ : DworkFamily.DworkPicardLefschetz.LocalCohomologyLongExact := DworkFamily.DworkPicardLefschetz.LocalCohomologyExactness.localCohomologyLongExact_holds

end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz

theorem smoothTraitGenericRestriction_holds : SmoothTraitGenericRestriction := by
  intro Λ _ l k _ O K _ _ _ _ hl U U' _ f _ f' g sq i
  have hi : Inv l (Sp O) := by
    have := hl.map (Scheme.ΓSpecIso (.of O)).inv.hom
    rwa [map_natCast] at this
  have hp : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ U') _).IsPush := by
    refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap O K)) f (DerivedArrowOver.u g) (DerivedArrowOver.u _) (DerivedArrowOver.u f') (DerivedArrowOver.u f)
      ⟨sq.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
    rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  exact hp.acyc i i (zero_add _)

theorem properTraitSpecialRestriction_holds : ProperTraitSpecialRestriction := by
  intro Λ _ l k _ O K _ _ _ hO hl X Xs f hf fs g sq i
  have hs : SH O := hO.toSH
  have hn : IsUnit (((l ^ k : ℕ)) : O) := by
    rw [Nat.cast_pow]; exact hl.pow k
  have hb : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj hn hf
  have hA : AcycMap Λ g := by
    intro M ⟨a, ha⟩
    obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push f M a
    obtain ⟨φ', hb'⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g M) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have h1 := hb.baseChangeAlong_of_properBaseChange _ φ' φ _ _ hb' ⟨a, ha⟩ hφ
    refine DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ f) rfl (add_zero 0) ?_ hφ.acyc
    rw [← hb'.w]
    exact h1.acyc.comp (acycMap_spm_residue O L ⟨a, hL⟩) _ _
  exact hA.acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _) i i (zero_add _)

end DworkFamily.DworkPicardLefschetz

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision

variable {W X : SmallScheme₂} (e : W ⟶ X) [Etale e] (Λ : Type) [CommRing Λ]

theorem isIso_of_bij {C : Type*} [Category* C] {A B : C} (a : A ⟶ B)
    (h : ∀ Z, Function.Bijective (fun g : B ⟶ Z => a ≫ g)) : IsIso a := by
  obtain ⟨r, hr⟩ := (h A).2 (𝟙 A)
  have hr' : a ≫ r = 𝟙 A := hr
  refine ⟨r, hr', (h B).1 ?_⟩
  show a ≫ r ≫ a = a ≫ 𝟙 B
  rw [← Category.assoc, hr', Category.id_comp, Category.comp_id]

section sky
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)

theorem stalk_shriek_isZero_of_lifts (F : Sh Λ W) (h : ∀ l : GeometricPointLift e y, IsZero ((stalk Λ l.1).obj F)) :
    IsZero ((stalk Λ y).obj ((etaleLowerShriek e Λ).obj F)) := by
  have key : ∀ (M : ModuleCat.{0} Λ) (g : F ⟶ RS e Λ y M), g = 0 := fun M g => by
    have h0 : g ≫ Pi.lift (aY e Λ y M) = 0 := by
      apply Pi.hom_ext; intro l
      rw [Category.assoc, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, CompatibilityTheory.CategoryTheory.Limits.zero_comp]
      apply ((Scheme.pointSmallEtale l.1).skyscraperSheafAdjunction.homEquiv _ _).symm.injective
      exact (h l).eq_of_src _ _
    have h1 := lift_aY_comp_bY_eq_id e Λ y M
    calc g = g ≫ Pi.lift (aY e Λ y M) ≫ bY e Λ y M := by rw [h1]; exact (Category.comp_id _).symm
      _ = 0 := by rw [← Category.assoc, h0, CompatibilityTheory.CategoryTheory.Limits.zero_comp]
  let adj := (shriekRestrictAdj e Λ).comp (Scheme.pointSmallEtale y).skyscraperSheafAdjunction
  show IsZero ((etaleLowerShriek e Λ ⋙ (Scheme.pointSmallEtale y).sheafFiber).obj F)
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv _ _).injective
  exact (key _ _).trans (key _ _).symm

theorem skyscraperSheaf_map_isIso {A B : X.Etale} (g : A ⟶ B) (M : ModuleCat.{0} Λ)
    (h : Function.Bijective ((Scheme.pointSmallEtale y).fiber.map g)) :
    IsIso (((Scheme.pointSmallEtale y).skyscraperSheaf M).obj.map g.op) := by
  let σ := Equiv.ofBijective _ h
  have key : ∀ s, ((Scheme.pointSmallEtale y).skyscraperSheaf M).obj.map g.op ≫ Pi.π (fun _ => M) s =
      Pi.π (fun _ => M) ((Scheme.pointSmallEtale y).fiber.map g s) := fun s => by
    erw [Pi.map'_comp_π]; exact Category.comp_id _
  let i : ((Scheme.pointSmallEtale y).skyscraperSheaf M).obj.obj (op A) ⟶
      ((Scheme.pointSmallEtale y).skyscraperSheaf M).obj.obj (op B) :=
    Pi.lift fun b => Pi.π (fun _ => M) (σ.symm b)
  have hi : ∀ b, i ≫ Pi.π (fun _ => M) b = Pi.π (fun _ => M) (σ.symm b) := fun b => CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π _ _
  refine ⟨i, ?_, ?_⟩
  · apply Pi.hom_ext; intro b
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => ((Scheme.pointSmallEtale y).skyscraperSheaf M).obj.map g.op ≫ z) (hi b)).trans ?_
    refine (key _).trans ?_
    have : (Scheme.pointSmallEtale y).fiber.map g (σ.symm b) = b := σ.apply_symm_apply b
    rw [this]; exact (Category.id_comp _).symm
  · apply Pi.hom_ext; intro a
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => i ≫ z) (key a)).trans ?_
    refine (hi _).trans ?_
    have : σ.symm ((Scheme.pointSmallEtale y).fiber.map g a) = a := σ.symm_apply_apply a
    rw [this]; exact (Category.id_comp _).symm

variable {y}
lemma fiber_bij (hl : ∀ a b : GeometricPointLift e y, a = b) (l : GeometricPointLift e y) (V : X.Etale) :
    Function.Bijective ((Scheme.pointSmallEtale y).fiber.map ((etAdj e).counit.app V)) := by
  have hc : ((etAdj e).counit.app V).left = etaleBaseChangeFst e V := by
    simp [etAdj]
    exact Category.id_comp _
  have hw : ∀ t : (Scheme.pointSmallEtale y).fiber.obj ((etMap e).obj ((bcE e).obj V)),
      ((Scheme.pointSmallEtale y).fiber.map ((etAdj e).counit.app V) t).left = t.left ≫ etaleBaseChangeFst e V := fun t => by
    rw [← hc]; rfl
  have hL : ∀ t : (Scheme.pointSmallEtale y).fiber.obj ((etMap e).obj ((bcE e).obj V)),
      t.left ≫ eh ((bcE e).obj V) = l.1 := fun t =>
    congrArg Subtype.val (hl ⟨t.left ≫ eh ((bcE e).obj V), (Category.assoc _ _ _).trans (Over.w t)⟩ l)
  constructor
  · intro s t hst
    apply Over.OverMorphism.ext
    refine (etaleBaseChange_isPullback e V).hom_ext ?_ ((hL s).trans (hL t).symm)
    exact (hw s).symm.trans ((congrArg (fun a => a.left) hst).trans (hw t))
  · intro s
    have hs : s.left ≫ eh V = l.1 ≫ e := (Over.w s).trans l.2.symm
    refine ⟨Over.homMk ((etaleBaseChange_isPullback e V).lift s.left l.1 hs) ?_, ?_⟩
    · show (etaleBaseChange_isPullback e V).lift s.left l.1 hs ≫ eh ((bcE e).obj V) ≫ e = y
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) ((etaleBaseChange_isPullback e V).lift_snd _ _ _)).trans l.2)
    · apply Over.OverMorphism.ext
      exact (hw _).trans ((etaleBaseChange_isPullback e V).lift_fst _ _ _)

theorem restr_unit_isIso (hl : ∀ a b : GeometricPointLift e y, a = b) (l : GeometricPointLift e y) (M : ModuleCat.{0} Λ) :
    IsIso ((restrAdj e Λ).unit.app ((Scheme.pointSmallEtale y).skyscraperSheaf M)) := by
  have : IsIso ((sheafToPresheaf _ _).map ((restrAdj e Λ).unit.app ((Scheme.pointSmallEtale y).skyscraperSheaf M))) := by
    have : ∀ V, IsIso (((sheafToPresheaf _ _).map ((restrAdj e Λ).unit.app
        ((Scheme.pointSmallEtale y).skyscraperSheaf M))).app V) := by
      intro V
      simp [restrAdj]
      exact skyscraperSheaf_map_isIso Λ y _ M (fiber_bij e hl l V.unop)
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

theorem counit_bij {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} {P : C ⥤ D} (la : L ⊣ R)
    (ra : R ⊣ P) (F S : D) [IsIso (ra.unit.app S)] :
    Function.Bijective fun f : F ⟶ S => la.counit.app F ≫ f := by
  have e : (fun f : F ⟶ S => ra.homEquiv _ _ (la.homEquiv _ _ (la.counit.app F ≫ f))) = fun f => f ≫ ra.unit.app S := by
    funext f
    have a : la.homEquiv _ _ (la.counit.app F ≫ f) = R.map f := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, la.right_triangle_components,
        Category.id_comp]
    show ra.homEquiv _ _ (la.homEquiv _ _ _) = _
    rw [a, Adjunction.homEquiv_unit, ra.unit_naturality]
  have h1 : Function.Bijective (fun f : F ⟶ S => ra.homEquiv _ _ (la.homEquiv _ _ (la.counit.app F ≫ f))) := by
    rw [e]; exact EtaleCohomologyTheory.bijective_comp_of_isIso _
  have h2 : Function.Bijective (fun g : L.obj (R.obj F) ⟶ S => ra.homEquiv _ _ (la.homEquiv _ _ g)) :=
    (ra.homEquiv _ _).bijective.comp (la.homEquiv _ _).bijective
  exact (Function.Bijective.of_comp_iff' h2 _).1 h1

theorem stalk_counit_isIso (hl : ∀ a b : GeometricPointLift e y, a = b) (l : GeometricPointLift e y) (F : Sh Λ X) :
    IsIso ((stalk Λ y).map ((shriekRestrictAdj e Λ).counit.app F)) := by
  refine isIso_of_bij _ fun M => ?_
  have := restr_unit_isIso e Λ hl l M
  have h := counit_bij (shriekRestrictAdj e Λ) (restrAdj e Λ) F ((Scheme.pointSmallEtale y).skyscraperSheaf M)
  let ad := (Scheme.pointSmallEtale y).skyscraperSheafAdjunction (A := ModuleCat.{0} Λ)
  have e1 : (fun g : (stalk Λ y).obj F ⟶ M => ad.homEquiv _ _ ((stalk Λ y).map ((shriekRestrictAdj e Λ).counit.app F) ≫ g)) =
      ((fun f => (shriekRestrictAdj e Λ).counit.app F ≫ f) ∘ fun g => ad.homEquiv _ _ g) := by
    funext g
    exact Adjunction.homEquiv_naturality_left ad _ _
  have h2 : Function.Bijective (fun g : (stalk Λ y).obj F ⟶ M =>
      ad.homEquiv _ _ ((stalk Λ y).map ((shriekRestrictAdj e Λ).counit.app F) ≫ g)) := by
    rw [e1]; exact h.comp (ad.homEquiv F M).bijective
  exact (Function.Bijective.of_comp_iff' (ad.homEquiv _ M).bijective _).1 h2

theorem isIso_pullback_map_of_isIso_stalk_map {F G : Sh Λ X} (y : Spec (.of Ω) ⟶ X) (a : F ⟶ G) (h : IsIso ((stalk Λ y).map a)) :
    IsIso ((pb Λ y).map a) := by
  refine isIso_of_stalks_3a Λ (fun _ : Unit => 𝟙 (Sp Ω)) (range_3a _) _ (fun _ => ?_)
  refine (NatIso.isIso_map_iff (stalkPullbackIso₂ Λ y (𝟙 (Sp Ω))) a).2 ?_
  rw [Category.id_comp]; exact h

theorem isIso_pullback_shriek_counit_of_unique_lift (hl : ∀ a b : GeometricPointLift e y, a = b) (l : GeometricPointLift e y) (F : Sh Λ X) :
    IsIso ((pb Λ y).map ((shriekPullbackAdj e Λ).counit.app F)) := by
  have e1 : (shriekPullbackAdj e Λ).counit.app F = (etaleLowerShriek e Λ).map ((etalePullbackIsoRestrict e Λ).hom.app F) ≫ (shriekRestrictAdj e Λ).counit.app F := by
    simp [shriekPullbackAdj]
  apply isIso_pullback_map_of_isIso_stalk_map
  have := stalk_counit_isIso e Λ hl l F
  rw [e1, Functor.map_comp]
  infer_instance

theorem derivedPullback_derivedShriek_isZero (y : Spec (.of Ω) ⟶ X) (N : D Λ W) (h : ∀ l : GeometricPointLift e y, IsZero ((derivedEtalePullback Λ l.1).obj N)) :
    IsZero ((derivedEtalePullback Λ y).obj ((derivedShriek e Λ).obj N)) := by
  refine IsZero.of_iso ?_ ((dComp (etaleLowerShriek e Λ) (pb Λ y)).app N)
  rw [isZero_map_iff_3a]
  intro n
  refine (isZero_pb_iff_isZero_stalk y _).2 (stalk_shriek_isZero_of_lifts e Λ y _ fun l => ?_)
  exact (isZero_pb_iff_isZero_stalk l.1 _).1 ((isZero_map_iff_3a (pb Λ l.1) N).1 (h l) n)

theorem derivedPullback_counit_isIso (y : Spec (.of Ω) ⟶ X) (hF : ∀ F, IsIso ((pb Λ y).map ((shriekPullbackAdj e Λ).counit.app F))) (K : D Λ X) :
    IsIso ((derivedEtalePullback Λ y).map ((derivedShriekPullbackAdj e Λ).counit.app K)) := by
  have : IsIso (Functor.whiskerRight (derivedShriekPullbackAdj e Λ).counit (derivedEtalePullback Λ y)) := by
    apply isIso_of_isIso_app_Q_obj
    intro K'
    show IsIso ((derivedEtalePullback Λ y).map ((derivedShriekPullbackAdj e Λ).counit.app (DerivedCategory.Q.obj K')))
    simp only [derivedShriekPullbackAdj, dAdj3c, Adjunction.localization_counit_app]
    rw [Functor.map_comp, Functor.map_comp]
    have hc : IsIso ((pb Λ y).mapHomologicalComplex (ComplexShape.up ℤ) |>.map
        ((mapHomologicalComplexAdj (shriekPullbackAdj e Λ) (ComplexShape.up ℤ)).counit.app K')) := by
      have : ∀ i, IsIso ((((pb Λ y).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((mapHomologicalComplexAdj (shriekPullbackAdj e Λ) (ComplexShape.up ℤ)).counit.app K')).f i) := fun i => hF (K'.X i)
      exact HomologicalComplex.Hom.isIso_of_components _
    have h3 : IsIso ((derivedEtalePullback Λ y).map (DerivedCategory.Q.map ((mapHomologicalComplexAdj (shriekPullbackAdj e Λ) (ComplexShape.up ℤ)).counit.app K'))) :=
      (NatIso.isIso_map_iff (pb Λ y).mapDerivedCategoryFactors _).2 (by exact Functor.map_isIso DerivedCategory.Q _)
    infer_instance
  exact NatIso.isIso_app_of_isIso (Functor.whiskerRight (derivedShriekPullbackAdj e Λ).counit (derivedEtalePullback Λ y)) K
end sky
end DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MorphismProperty
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision

def ofI (R : CommRingCat.{0}) : CommRingCat.of R ≅ R := Iso.refl _

theorem isIso_of_etale_pt {F : SmallScheme₂} {k : Type} [Field k] [IsSepClosed k] (f : F ⟶ Spec (.of k)) [Etale f]
    (p : F) (hp : ∀ q : F, q = p) : IsIso f := by
  have hss : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨s, hs, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := k) f (𝟙 _) p (Subsingleton.elim _ _)
  have h1 : IsOpenImmersion s := by
    have h0 : IsOpenImmersion (s ≫ f) := by rw [hs]; infer_instance
    let gr : _ ⟶ pullback (s ≫ f) f := pullback.lift (𝟙 _) s (by simp)
    have hg : IsOpenImmersion gr := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback s f) (inferInstanceAs (IsOpenImmersion (pullback.diagonal f)))
    have : s = gr ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
    rw [this]; infer_instance
  have h2 : Surjective s := ⟨fun q => ⟨default, (hp _).trans (hp q).symm⟩⟩
  have : IsIso s := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨h1, h2⟩
  have : f = inv s := by rw [← cancel_epi s, hs, IsIso.hom_inv_id]
  rw [this]; infer_instance

variable {W X : SmallScheme₂} (e : W ⟶ X) [Etale e] {x : X} {w : W}

theorem nonempty_lift_of_preimage_singleton (he : e ⁻¹' {x} = {w}) {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (hy : y (IsLocalRing.closedPoint Ω) = x) : Nonempty (GeometricPointLift e y) := by
  have hw : e w = x := by
    have : w ∈ e ⁻¹' {x} := by rw [he]; rfl
    exact this
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e y w (by
    rw [hw, ← hy]; congr 1; subsingleton)
  exact ⟨⟨l, hl⟩⟩

theorem lift_geometric_point_unique (he : e ⁻¹' {x} = {w}) (hk : IsSepClosed (X.residueField x)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ X) (hy : y (IsLocalRing.closedPoint Ω) = x) (a b : GeometricPointLift e y) : a = b := by
  subst hy
  have exists_place_above₆ : ∀ q : e.fiber (y (IsLocalRing.closedPoint Ω)), e.fiberι _ q = w := fun q => by
    have : e.fiberι _ q ∈ Set.range (e.fiberι (y (IsLocalRing.closedPoint Ω))) := ⟨q, rfl⟩
    rw [Scheme.Hom.range_fiberι, he] at this
    exact this
  have hinj : Function.Injective (e.fiberι (y (IsLocalRing.closedPoint Ω))) :=
    (Scheme.Hom.isEmbedding (e.fiberι _)).injective
  have hwr : w ∈ Set.range (e.fiberι (y (IsLocalRing.closedPoint Ω))) := by
    rw [Scheme.Hom.range_fiberι, he]; rfl
  obtain ⟨p, -⟩ := hwr
  have hI : IsIso (e.fiberToSpecResidueField (y (IsLocalRing.closedPoint Ω))) := by
    have := isIso_of_etale_pt (k := X.residueField (y (IsLocalRing.closedPoint Ω)))
      (e.fiberToSpecResidueField (y (IsLocalRing.closedPoint Ω)) ≫ Spec.map (ofI _).hom)
      p fun q => hinj ((exists_place_above₆ q).trans (exists_place_above₆ p).symm)
    exact IsIso.of_isIso_comp_right _ (Spec.map (ofI _).hom)
  let y₀ := Spec.map (X.descResidueField (Scheme.stalkClosedPointTo y))
  have hy₀ : y₀ ≫ X.fromSpecResidueField _ = y :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X y
  have key : ∀ c : GeometricPointLift e y, ∃ c' : Spec (.of Ω) ⟶ e.fiber (y (IsLocalRing.closedPoint Ω)),
      c' ≫ e.fiberι _ = c.1 ∧ c' ≫ e.fiberToSpecResidueField _ = y₀ := fun c =>
    ⟨pullback.lift c.1 y₀ (c.2.trans hy₀.symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨a', ha, ha'⟩ := key a
  obtain ⟨b', hb, hb'⟩ := key b
  have : a' = b' := by rw [← cancel_mono (e.fiberToSpecResidueField _), ha', hb']
  apply Subtype.ext
  rw [← ha, ← hb, this]
end DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision

variable {Λ : Type} [CommRing Λ]

theorem mk0_inj {C : Type*} [Category* C] [HasShift C ℤ] {A B : C} {a b : A ⟶ B}
    (h : ShiftedHom.mk₀ (0 : ℤ) rfl a = ShiftedHom.mk₀ (0 : ℤ) rfl b) : a = b :=
  (ShiftedHom.homEquiv (0 : ℤ) rfl).injective h

section shr
variable {A B : SmallScheme₂} {h : A ⟶ B} {K : D Λ A} {L : D Λ B} {η : K ⟶ (derivedEtalePullback Λ h).obj L}

theorem shiftedHom_mk_comp_map_derivedPullback {M : D Λ B} (a : L ⟶ M) :
    (ShiftedHom.mk₀ 0 rfl η).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl a).map (derivedEtalePullback Λ h)) (add_zero 0) =
      ShiftedHom.mk₀ 0 rfl (η ≫ (derivedEtalePullback Λ h).map a) := by
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀]

theorem exists_factor_of_isEtaleShriek (hη : IsEtaleShriek η) {M : D Λ B} (c : K ⟶ (derivedEtalePullback Λ h).obj M) : ∃ a : L ⟶ M, η ≫ (derivedEtalePullback Λ h).map a = c := by
  obtain ⟨a, ha⟩ := (hη 0 M).2 (ShiftedHom.mk₀ 0 rfl c)
  obtain ⟨b, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective a
  refine ⟨b, mk0_inj ?_⟩
  rw [← shiftedHom_mk_comp_map_derivedPullback]; exact ha

theorem hom_ext_of_isEtaleShriek (hη : IsEtaleShriek η) {M : D Λ B} {a b : L ⟶ M} (h' : η ≫ (derivedEtalePullback Λ h).map a = η ≫ (derivedEtalePullback Λ h).map b) : a = b := by
  apply (ShiftedHom.homEquiv (0 : ℤ) rfl).injective
  apply (hη 0 M).1
  exact (shiftedHom_mk_comp_map_derivedPullback a).trans ((congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) h').trans (shiftedHom_mk_comp_map_derivedPullback b).symm)
end shr

variable (Λ)
theorem uIso_comp {A B C : SmallScheme₂} (a : A ⟶ B) (b : B ⟶ C) (g : A ⟶ C) (h : a ≫ b = g) :
    (uIso Λ a).inv ≫ (derivedEtalePullback Λ a).map (uIso Λ b).inv ≫ (derivedPullbackCompIso Λ a b g h).hom.app (done Λ C) = (uIso Λ g).inv := by
  have h1 : (DerivedArrowOver.u a).comp (DerivedArrowOver.u b) g 0 h = DerivedArrowOver.u (Λ := Λ) g := DerivedArrowOver.cst_comp _ h
  have h2 := congrArg DerivedArrowOver.hom h1
  rw [DerivedArrowOver.derivedArrowOver_comp_hom, DerivedArrowOver.u_hom, DerivedArrowOver.u_hom, DerivedArrowOver.u_hom, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀] at h2
  have e : ∀ {P Q R : D Λ A} (f : P ⟶ Q) (g : Q ⟶ R), f ≫ ShiftedHom.mk₀ (0 : ℤ) rfl g = ShiftedHom.mk₀ (0 : ℤ) rfl (f ≫ g) :=
    fun f g => by simp [ShiftedHom.mk₀]
  rw [e] at h2
  have h3 := mk0_inj h2
  rw [← Iso.comp_hom_eq_id, ← h3]
  simp

section lc
variable {U X : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι]

theorem jη_iso : IsIso (jη Λ ι) := (exists_isEtaleShriek_of_isOpenImmersion ι (done Λ U)).choose_spec.choose_spec.2.1
theorem jL_vanOn_compl_range : VanOn (shriekConstantSheaf Λ ι) (Set.range ι)ᶜ := (exists_isEtaleShriek_of_isOpenImmersion ι (done Λ U)).choose_spec.choose_spec.2.2.1

theorem mk_jc_eq_choose : ShiftedHom.mk₀ 0 rfl (jc Λ ι) = (exists_shiftedHom_unit_comp_eq_uIso_inv Λ ι).choose := by
  simp [ShiftedHom.mk₀, shiftFunctorZero', jc]

theorem unit_comp_map_jc_eq_uIso_inv : jη Λ ι ≫ (derivedEtalePullback Λ ι).map (jc Λ ι) = (uIso Λ ι).inv := by
  apply mk0_inj
  have := (exists_shiftedHom_unit_comp_eq_uIso_inv Λ ι).choose_spec
  rw [← mk_jc_eq_choose, shiftedHom_mk_comp_map_derivedPullback] at this
  exact this

theorem lc_zero_on : IsZero ((derivedEtalePullback Λ ι).obj (lcC Λ ι)) := by
  obtain ⟨g, h, hT⟩ := (lc_ex Λ ι).choose_spec
  have hD := (derivedEtalePullback Λ ι).map_distinguished _ hT
  have hiso : IsIso ((derivedEtalePullback Λ ι).map (jc Λ ι)) := by
    have := jη_iso Λ ι
    have h2 : IsIso (jη Λ ι ≫ (derivedEtalePullback Λ ι).map (jc Λ ι)) := by rw [unit_comp_map_jc_eq_uIso_inv]; infer_instance
    exact IsIso.of_isIso_comp_left (jη Λ ι) _
  exact (Triangle.isZero₃_iff_isIso₁ _ hD).2 hiso

variable {Ω : Type} [Field Ω]
theorem lift_of_range {T : SmallScheme₂} (j : T ⟶ X) [IsOpenImmersion j] (y : Spec (.of Ω) ⟶ X)
    (hy : y (IsLocalRing.closedPoint Ω) ∈ Set.range j) : ∃ y' : Spec (.of Ω) ⟶ T, y' ≫ j = y := by
  refine ⟨IsOpenImmersion.lift j y ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨a, rfl⟩
  have : a = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := PrimeSpectrum Ω) _ _
  rwa [this]

theorem lc_van (y : Spec (.of Ω) ⟶ X) (hy : y (IsLocalRing.closedPoint Ω) ∈ Set.range ι) :
    IsZero ((derivedEtalePullback Λ y).obj (lcC Λ ι)) := by
  obtain ⟨y', hy'⟩ := lift_of_range ι y hy
  exact ((derivedEtalePullback Λ y').map_isZero (lc_zero_on Λ ι)).of_iso ((derivedPullbackCompIso Λ y' ι y hy').app _).symm
end lc

theorem isIso_of_points {T : SmallScheme₂} {A B : D Λ T} (a : A ⟶ B)
    (h : ∀ y : GPt T, IsIso ((derivedEtalePullback Λ y.x).map a)) : IsIso a := by
  let G : (i : {y : GPt T // y.Small}) → D Λ T ⥤ D Λ (Sp i.1.Ω) := fun i => derivedEtalePullback Λ i.1.x
  exact isIso_of_family_3a G (fun Z hZ => isZero_of_small Z fun y hy => hZ ⟨y, hy⟩) a (fun i => h i.1)

section main
variable {U X U' W : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι] (ι' : U' ⟶ W) [IsOpenImmersion ι'] (e : W ⟶ X) [Etale e]
  (e' : U' ⟶ U)

theorem counit_iso {x : X} {w : W} (hx : (Set.range ι)ᶜ = {x}) (hw : e ⁻¹' {x} = {w})
    (hk : IsSepClosed (X.residueField x)) : IsIso ((derivedShriekPullbackAdj e Λ).counit.app (lcC Λ ι)) := by
  refine isIso_of_points Λ _ fun y => ?_
  by_cases hy : y.pt ∈ Set.range ι
  · have h1 := lc_van Λ ι y.x hy
    have h2 : IsZero ((derivedEtalePullback Λ y.x).obj ((derivedShriek e Λ).obj ((derivedEtalePullback Λ e).obj (lcC Λ ι)))) :=
      derivedPullback_derivedShriek_isZero e Λ y.x _ fun l => h1.of_iso ((derivedPullbackCompIso Λ l.1 e y.x l.2).app _)
    exact ⟨0, h2.eq_of_src _ _, h1.eq_of_src _ _⟩
  · have hy' : y.x (IsLocalRing.closedPoint y.Ω) = x := by
      have : y.pt ∈ (Set.range ι)ᶜ := hy
      rw [hx] at this; exact this
    exact derivedPullback_counit_isIso e Λ y.x (fun F => isIso_pullback_shriek_counit_of_unique_lift e Λ (lift_geometric_point_unique e hw hk y.x hy')
      (nonempty_lift_of_preimage_singleton e hw y.x hy').some F) _
end main
end DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
namespace LocalCohomologyExcision

variable (Λ : Type) [CommRing Λ] {U X U' W : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι] (ι' : U' ⟶ W) [IsOpenImmersion ι']
  (e : W ⟶ X) [Etale e] (e' : U' ⟶ U)

theorem exists_theta (hp : IsPullback e' ι' ι e) : ∃ θ : shriekConstantSheaf Λ ι' ⟶ (derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι), IsIso θ ∧
    θ ≫ (derivedEtalePullback Λ e).map (jc Λ ι) ≫ (uIso Λ e).hom = jc Λ ι' := by
  let A := derivedPullbackCompIso Λ e' ι (ι' ≫ e) hp.w
  let B := derivedPullbackCompIso Λ ι' e (ι' ≫ e) rfl
  let c₀ : done Λ U' ⟶ (derivedEtalePullback Λ ι').obj ((derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι)) :=
    (uIso Λ e').inv ≫ (derivedEtalePullback Λ e').map (jη Λ ι) ≫ A.hom.app _ ≫ B.inv.app _
  obtain ⟨θ, hθ⟩ := exists_factor_of_isEtaleShriek (isEtaleShriek_jEta Λ ι') c₀
  have hη := jη_iso Λ ι
  have hη' := jη_iso Λ ι'
  refine ⟨θ, ?_, ?_⟩
  · have hc₀ : IsIso c₀ := by dsimp only [c₀]; infer_instance
    have h1 : IsIso ((derivedEtalePullback Λ ι').map θ) := by
      have : IsIso (jη Λ ι' ≫ (derivedEtalePullback Λ ι').map θ) := by rw [hθ]; exact hc₀
      exact IsIso.of_isIso_comp_left (jη Λ ι') _
    refine isIso_of_points Λ _ fun y => ?_
    by_cases hy : y.pt ∈ Set.range ι'
    · obtain ⟨y', hy'⟩ := lift_of_range ι' y.x hy
      exact (NatIso.isIso_map_iff (derivedPullbackCompIso Λ y' ι' y.x hy') θ).1 (Functor.map_isIso (derivedEtalePullback Λ y') _)
    · have h2 : IsZero ((derivedEtalePullback Λ y.x).obj (shriekConstantSheaf Λ ι')) := jL_vanOn_compl_range Λ ι' y hy
      have h3 : IsZero ((derivedEtalePullback Λ (y.x ≫ e)).obj (shriekConstantSheaf Λ ι)) := jL_vanOn_compl_range Λ ι (y.map e) (by
        rintro ⟨u, hu⟩
        obtain ⟨p, -, hp'⟩ := Scheme.exists_preimage_of_isPullback hp u y.pt hu
        exact hy ⟨p, hp'⟩)
      have h4 : IsZero ((derivedEtalePullback Λ y.x).obj ((derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι))) := h3.of_iso ((derivedPullbackCompIso Λ y.x e _ rfl).app _)
      exact ⟨0, h2.eq_of_src _ _, h4.eq_of_src _ _⟩
  · apply hom_ext_of_isEtaleShriek (isEtaleShriek_jEta Λ ι')
    rw [unit_comp_map_jc_eq_uIso_inv, Functor.map_comp, Functor.map_comp, ← Category.assoc, hθ]
    have n1 := B.inv.naturality (jc Λ ι)
    have n2 := A.hom.naturality (jc Λ ι)
    have u1 : (uIso Λ e').inv ≫ (derivedEtalePullback Λ e').map (uIso Λ ι).inv ≫ A.hom.app (done Λ X) = (uIso Λ (ι' ≫ e)).inv :=
      uIso_comp Λ e' ι (ι' ≫ e) hp.w
    have u2 : (uIso Λ ι').inv ≫ (derivedEtalePullback Λ ι').map (uIso Λ e).inv ≫ B.hom.app (done Λ X) = (uIso Λ (ι' ≫ e)).inv :=
      uIso_comp Λ ι' e (ι' ≫ e) rfl
    have u3 := unit_comp_map_jc_eq_uIso_inv Λ ι
    dsimp only [Functor.comp_map] at n1 n2
    dsimp only [c₀]
    simp only [Category.assoc]
    rw [← reassoc_of% n1, ← reassoc_of% n2, ← Functor.map_comp_assoc, u3, reassoc_of% u1, ← u2]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

theorem exists_cone (hp : IsPullback e' ι' ι e) : ∃ c : lcC Λ ι' ⟶ (derivedEtalePullback Λ e).obj (lcC Λ ι), IsIso c := by
  obtain ⟨g, h, hT⟩ := (lc_ex Λ ι).choose_spec
  obtain ⟨g', h', hT'⟩ := (lc_ex Λ ι').choose_spec
  have hF := (derivedEtalePullback Λ e).map_distinguished _ hT
  obtain ⟨θ, hθ, hc⟩ := exists_theta Λ ι ι' e e' hp
  let I := isoTriangleOfIso₁₂ _ _ hT' hF (@asIso _ _ _ _ θ hθ) (uIso Λ e).symm (by
    show jc Λ ι' ≫ (uIso Λ e).inv = θ ≫ (derivedEtalePullback Λ e).map (jc Λ ι)
    rw [← hc]; simp)
  exact ⟨(Triangle.π₃.mapIso I).hom, (Triangle.π₃.mapIso I).isIso_hom⟩
end LocalCohomologyExcision

open LocalCohomologyExcision in
theorem localCohomologyEtaleExcision_holds : LocalCohomologyEtaleExcision := by
  intro Λ _ l k _ U X U' W _ _ ι _ ι' _ e _ e' hp x w hx hw hk i
  obtain ⟨c, hc⟩ := exists_cone Λ ι ι' e e' hp
  have hcu := counit_iso Λ ι e hx hw hk
  let Φ : LocalCohomology₂ Λ ι i →ₗ[Λ] LocalCohomology₂ Λ ι' i :=
    { toFun a := (ShiftedHom.mk₀ 0 rfl c).comp ((a.map (derivedEtalePullback Λ e)).comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom)
        (zero_add i)) (add_zero i)
      map_add' a b := by
        simp only [ShiftedHom.map_add, ShiftedHom.add_comp, ShiftedHom.comp_add]
      map_smul' r a := by
        simp only [ShiftedHom.map_smul, ShiftedHom.smul_comp, ShiftedHom.comp_smul, RingHom.id_apply] }
  have hb : Function.Bijective Φ := by
    have h1 := map_bij_of_counit3c (derivedShriekPullbackAdj e Λ) (lcC Λ ι) (done Λ X) i
    have h2 : Function.Bijective fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) ((derivedEtalePullback Λ e).obj (done Λ X)) i =>
        a.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom) (zero_add i) := by
      have e1 : (fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) ((derivedEtalePullback Λ e).obj (done Λ X)) i =>
          a.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom) (zero_add i)) = fun a => a ≫ (uIso Λ e).hom⟦i⟧' := by
        funext a; exact ShiftedHom.comp_mk₀ _ _ _ _
      rw [e1]; exact bijective_comp_of_isIso _
    have h3 : Function.Bijective fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) (done Λ W) i =>
        (ShiftedHom.mk₀ 0 rfl c).comp a (add_zero i) := by
      have e1 : (fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) (done Λ W) i =>
          (ShiftedHom.mk₀ 0 rfl c).comp a (add_zero i)) = fun a => c ≫ a := by
        funext a; exact ShiftedHom.mk₀_comp _ _ _ _
      rw [e1]; exact bijective_isIso_comp _
    exact h3.comp (h2.comp h1)
  exact ⟨LinearEquiv.ofBijective Φ hb⟩
end DworkFamily.DworkPicardLefschetz

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.UnitClassPullback
open LocalCohomologyExcision LocalCohomologyExactness

variable (Λ : Type) [CommRing Λ] {U X U' W : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι] (ι' : U' ⟶ W) [IsOpenImmersion ι']
  (e : W ⟶ X) (e' : U' ⟶ U)

def unitPull (hp : IsPullback e' ι' ι e) : done Λ U' ⟶ (derivedEtalePullback Λ ι').obj ((derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι)) :=
  (uIso Λ e').inv ≫ (derivedEtalePullback Λ e').map (jη Λ ι) ≫ (derivedPullbackCompIso Λ e' ι (ι' ≫ e) hp.w).hom.app _ ≫
    (derivedPullbackCompIso Λ ι' e (ι' ≫ e) rfl).inv.app _

theorem exists_thetaUnit (hp : IsPullback e' ι' ι e) : ∃ θ : shriekConstantSheaf Λ ι' ⟶ (derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι), IsIso θ ∧
    θ ≫ (derivedEtalePullback Λ e).map (jc Λ ι) ≫ (uIso Λ e).hom = jc Λ ι' ∧
    jη Λ ι' ≫ (derivedEtalePullback Λ ι').map θ = unitPull Λ ι ι' e e' hp := by
  let A := derivedPullbackCompIso Λ e' ι (ι' ≫ e) hp.w
  let B := derivedPullbackCompIso Λ ι' e (ι' ≫ e) rfl
  let c₀ : done Λ U' ⟶ (derivedEtalePullback Λ ι').obj ((derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι)) := unitPull Λ ι ι' e e' hp
  obtain ⟨θ, hθ⟩ := exists_factor_of_isEtaleShriek (isEtaleShriek_jEta Λ ι') c₀
  have hη := jη_iso Λ ι
  have hη' := jη_iso Λ ι'
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hc₀ : IsIso c₀ := by dsimp only [c₀, unitPull]; infer_instance
    have h1 : IsIso ((derivedEtalePullback Λ ι').map θ) := by
      have : IsIso (jη Λ ι' ≫ (derivedEtalePullback Λ ι').map θ) := by rw [hθ]; exact hc₀
      exact IsIso.of_isIso_comp_left (jη Λ ι') _
    refine isIso_of_points Λ _ fun y => ?_
    by_cases hy : y.pt ∈ Set.range ι'
    · obtain ⟨y', hy'⟩ := lift_of_range ι' y.x hy
      exact (NatIso.isIso_map_iff (derivedPullbackCompIso Λ y' ι' y.x hy') θ).1 (Functor.map_isIso (derivedEtalePullback Λ y') _)
    · have h2 : IsZero ((derivedEtalePullback Λ y.x).obj (shriekConstantSheaf Λ ι')) := jL_vanOn_compl_range Λ ι' y hy
      have h3 : IsZero ((derivedEtalePullback Λ (y.x ≫ e)).obj (shriekConstantSheaf Λ ι)) := jL_vanOn_compl_range Λ ι (y.map e) (by
        rintro ⟨u, hu⟩
        obtain ⟨p, -, hp'⟩ := Scheme.exists_preimage_of_isPullback hp u y.pt hu
        exact hy ⟨p, hp'⟩)
      have h4 : IsZero ((derivedEtalePullback Λ y.x).obj ((derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι))) := h3.of_iso ((derivedPullbackCompIso Λ y.x e _ rfl).app _)
      exact ⟨0, h2.eq_of_src _ _, h4.eq_of_src _ _⟩
  · apply hom_ext_of_isEtaleShriek (isEtaleShriek_jEta Λ ι')
    rw [unit_comp_map_jc_eq_uIso_inv, Functor.map_comp, Functor.map_comp, ← Category.assoc, hθ]
    have n1 := B.inv.naturality (jc Λ ι)
    have n2 := A.hom.naturality (jc Λ ι)
    have u1 : (uIso Λ e').inv ≫ (derivedEtalePullback Λ e').map (uIso Λ ι).inv ≫ A.hom.app (done Λ X) = (uIso Λ (ι' ≫ e)).inv :=
      uIso_comp Λ e' ι (ι' ≫ e) hp.w
    have u2 : (uIso Λ ι').inv ≫ (derivedEtalePullback Λ ι').map (uIso Λ e).inv ≫ B.hom.app (done Λ X) = (uIso Λ (ι' ≫ e)).inv :=
      uIso_comp Λ ι' e (ι' ≫ e) rfl
    have u3 := unit_comp_map_jc_eq_uIso_inv Λ ι
    dsimp only [Functor.comp_map] at n1 n2
    dsimp only [c₀, unitPull]
    simp only [Category.assoc]
    rw [← reassoc_of% n1, ← reassoc_of% n2, ← Functor.map_comp_assoc, u3, reassoc_of% u1, ← u2]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable {Λ ι ι' e}

def pullCl {P : D Λ W} {Q : D Λ X} (t : P ⟶ (derivedEtalePullback Λ e).obj Q) {k : ℤ} (y : ShiftedHom Q (done Λ X) k) :
    ShiftedHom P (done Λ W) k :=
  (ShiftedHom.mk₀ 0 rfl t).comp ((y.map (derivedEtalePullback Λ e)).comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom) (zero_add k)) (add_zero k)

theorem pullCl_eq {P : D Λ W} {Q : D Λ X} (t : P ⟶ (derivedEtalePullback Λ e).obj Q) {k : ℤ} (y : ShiftedHom Q (done Λ X) k) :
    pullCl t y = t ≫ ((DerivedArrowOver.u e).comp (DerivedArrowOver.ofD y) e k).hom := by
  rw [DerivedArrowOver.comp_ofD_hom _ _ (zero_add k), DerivedArrowOver.u_hom]
  exact SH.mk0_comp _ _ _

variable (Λ ι)
theorem al_eq_ofD_comp {k : ℤ} (A : ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) k) :
    al Λ ι k A = DerivedArrowOver.ofD (jη Λ ι ≫ ((DerivedArrowOver.u ι).comp (DerivedArrowOver.ofD A) ι k).hom) := by
  rw [DerivedArrowOver.comp_ofD_hom _ _ (zero_add k), DerivedArrowOver.u_hom]
  change DerivedArrowOver.ofD _ = _
  congr 1
  rw [SH.mk0_comp, SH.comp_left]
variable {Λ ι}

theorem al_pullCl_eq_puL_al (hp : IsPullback e' ι' ι e) (θ : shriekConstantSheaf Λ ι' ⟶ (derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι))
    (hθ : jη Λ ι' ≫ (derivedEtalePullback Λ ι').map θ = unitPull Λ ι ι' e e' hp) {k : ℤ} (A : ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) k) :
    al Λ ι' k (pullCl θ A) = puL Λ e' k (al Λ ι k A) := by
  have r1 : (DerivedArrowOver.u e').comp ((DerivedArrowOver.u ι).comp (DerivedArrowOver.ofD A) ι k) (ι' ≫ e) k hp.w (zero_add k) =
      (DerivedArrowOver.u (ι' ≫ e)).comp (DerivedArrowOver.ofD A) (ι' ≫ e) k := by
    rw [← DerivedArrowOver.comp_assoc (ef := ι' ≫ e) (fg := ι) (efg := ι' ≫ e) (DerivedArrowOver.u e') (DerivedArrowOver.u ι) (DerivedArrowOver.ofD A) hp.w (by simp) (by simp)
      (add_zero 0) (zero_add k) (zero_add k), DerivedArrowOver.cst_comp _ hp.w]
  have r2 : (DerivedArrowOver.u ι').comp ((DerivedArrowOver.u e).comp (DerivedArrowOver.ofD A) e k) (ι' ≫ e) k rfl (zero_add k) =
      (DerivedArrowOver.u (ι' ≫ e)).comp (DerivedArrowOver.ofD A) (ι' ≫ e) k := by
    rw [← DerivedArrowOver.comp_assoc (ef := ι' ≫ e) (fg := e) (efg := ι' ≫ e) (DerivedArrowOver.u ι') (DerivedArrowOver.u e) (DerivedArrowOver.ofD A) rfl (by simp) (by simp)
      (add_zero 0) (zero_add k) (zero_add k), DerivedArrowOver.cst_comp _ rfl]
  have r3 := (DerivedArrowOver.derivedArrowOver_comp_hom (DerivedArrowOver.u e') ((DerivedArrowOver.u ι).comp (DerivedArrowOver.ofD A) ι k) _ k hp.w (zero_add k)).symm.trans
    ((congrArg DerivedArrowOver.hom (r1.trans r2.symm)).trans (DerivedArrowOver.derivedArrowOver_comp_hom (DerivedArrowOver.u ι') ((DerivedArrowOver.u e).comp (DerivedArrowOver.ofD A) e k) _ k rfl (zero_add k)))
  rw [al_eq_ofD_comp, al_eq_ofD_comp]
  change _ = (DerivedArrowOver.u e').act (DerivedArrowOver.ofD _) k
  rw [DerivedArrowOver.act_eq _ _ (zero_add k), DerivedArrowOver.comp_ofD_hom _ _ (zero_add k), DerivedArrowOver.comp_ofD_hom _ _ (zero_add k), pullCl_eq]
  congr 1
  rw [SH.map_left, SH.map_left, SH.comp_left, SH.comp_left, ← Category.assoc, hθ]
  simp only [unitPull, Category.assoc]
  rw [← r3, Iso.hom_inv_id_app_assoc]

theorem exists_coneMor {g : done Λ X ⟶ lcC Λ ι} {h : lcC Λ ι ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (jc Λ ι) g h ∈ distTriang (D Λ X)) {g' : done Λ W ⟶ lcC Λ ι'}
    {h' : lcC Λ ι' ⟶ (shriekConstantSheaf Λ ι')⟦(1 : ℤ)⟧} (hT' : Triangle.mk (jc Λ ι') g' h' ∈ distTriang (D Λ W))
    (θ : shriekConstantSheaf Λ ι' ⟶ (derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι)) [IsIso θ] (hc : θ ≫ (derivedEtalePullback Λ e).map (jc Λ ι) ≫ (uIso Λ e).hom = jc Λ ι') :
    ∃ c : lcC Λ ι' ⟶ (derivedEtalePullback Λ e).obj (lcC Λ ι), IsIso c ∧
      h' ≫ θ⟦(1 : ℤ)⟧' = c ≫ ShiftedHom.map (show ShiftedHom _ _ (1 : ℤ) from h) (derivedEtalePullback Λ e) := by
  have hF := (derivedEtalePullback Λ e).map_distinguished _ hT
  have hm : jc Λ ι' ≫ (uIso Λ e).inv = θ ≫ (derivedEtalePullback Λ e).map (jc Λ ι) := by rw [← hc]; simp
  obtain ⟨c, h2, h3⟩ := complete_distinguished_triangle_morphism _ _ hT' hF θ (uIso Λ e).inv hm
  let φ : Triangle.mk (jc Λ ι') g' h' ⟶ (derivedEtalePullback Λ e).mapTriangle.obj (Triangle.mk (jc Λ ι) g h) :=
    { hom₁ := θ, hom₂ := (uIso Λ e).inv, hom₃ := c, comm₁ := hm.symm ▸ rfl, comm₂ := h2, comm₃ := h3 }
  have : IsIso φ.hom₂ := inferInstanceAs (IsIso (uIso Λ e).inv)
  have : IsIso φ.hom₁ := inferInstanceAs (IsIso θ)
  exact ⟨c, isIso₃_of_isIso₁₂ φ hT' hF inferInstance inferInstance, h3⟩

theorem con_pull {Z : D Λ X} {Z' : D Λ W} (h : Z ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧) (h' : Z' ⟶ (shriekConstantSheaf Λ ι')⟦(1 : ℤ)⟧)
    (θ : shriekConstantSheaf Λ ι' ⟶ (derivedEtalePullback Λ e).obj (shriekConstantSheaf Λ ι)) (c : Z' ⟶ (derivedEtalePullback Λ e).obj Z)
    (hc : h' ≫ θ⟦(1 : ℤ)⟧' = c ≫ ShiftedHom.map (show ShiftedHom _ _ (1 : ℤ) from h) (derivedEtalePullback Λ e)) {k : ℤ}
    (A : ShiftedHom (shriekConstantSheaf Λ ι) (done Λ X) k) : con h' (pullCl θ A) = pullCl c (con h A) := by
  unfold pullCl
  rw [ShiftedHom.map_comp, ShiftedHom.comp_assoc _ _ _ rfl (zero_add k) (zero_add k |>.symm ▸ rfl), SH.mk0_comp, SH.mk0_comp]
  refine (SH.comp_mid _ _ _ _).trans ?_
  refine (congrArg (fun z : ShiftedHom Z' _ (1 : ℤ) => ShiftedHom.comp z _ _) hc).trans ?_
  exact SH.comp_left _ _ _ _

variable (e) in
theorem pull_bij [Etale e] {x : X} {w : W} (hx : (Set.range ι)ᶜ = {x}) (hw : e ⁻¹' {x} = {w})
    (hk : IsSepClosed (X.residueField x)) (c : lcC Λ ι' ⟶ (derivedEtalePullback Λ e).obj (lcC Λ ι)) [IsIso c] (i : ℤ) :
    Function.Bijective (pullCl c : ShiftedHom (lcC Λ ι) (done Λ X) i → _) := by
  have hcu := counit_iso Λ ι e hx hw hk
  have h1 := map_bij_of_counit3c (derivedShriekPullbackAdj e Λ) (lcC Λ ι) (done Λ X) i
  have h2 : Function.Bijective fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) ((derivedEtalePullback Λ e).obj (done Λ X)) i =>
      a.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom) (zero_add i) := by
    have e1 : (fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) ((derivedEtalePullback Λ e).obj (done Λ X)) i =>
        a.comp (ShiftedHom.mk₀ 0 rfl (uIso Λ e).hom) (zero_add i)) = fun a => a ≫ (uIso Λ e).hom⟦i⟧' := by
      funext a; exact ShiftedHom.comp_mk₀ _ _ _ _
    rw [e1]; exact bijective_comp_of_isIso _
  have h3 : Function.Bijective fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) (done Λ W) i =>
      (ShiftedHom.mk₀ 0 rfl c).comp a (add_zero i) := by
    have e1 : (fun a : ShiftedHom ((derivedEtalePullback Λ e).obj (lcC Λ ι)) (done Λ W) i =>
        (ShiftedHom.mk₀ 0 rfl c).comp a (add_zero i)) = fun a => c ≫ a := by
      funext a; exact ShiftedHom.mk₀_comp _ _ _ _
    rw [e1]; exact bijective_isIso_comp _
  exact h3.comp (h2.comp h1)
end DworkFamily.DworkPicardLefschetz.UnitClassPullback
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

abbrev qStructMap (O : Type) [CommRing O] (m : ℕ) (π : O) : Sp (affineQuadricFamilyRing O m π) ⟶ Sp O := specMapOfRingHom₂ (algebraMap O (affineQuadricFamilyRing O m π))

def PuncturedQuadricSmooth : Prop := ∀ (O : Type) [CommRing O] (π : O) (m : ℕ), 1 ≤ m → IsUnit (2 : O) →
  Smooth ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) ∧ IsQuasiCompactSeparated (puncturedQuadricFamily O m π).toScheme

def PuncturedQuadricGenericFibre : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (π : O) (m : ℕ), 1 ≤ m → algebraMap O K π ≠ 0 →
  ∃ (g : Sp (affineQuadricFamilyRing K m (algebraMap O K π)) ⟶ (puncturedQuadricFamily O m π).toScheme) (f' : Sp (affineQuadricFamilyRing K m (algebraMap O K π)) ⟶ Sp K),
    IsPullback g f' ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) (specMapOfRingHom₂ (algebraMap O K))

def AffineQuadricMiddleCyclic : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (K : Type) [Field K] [IsAlgClosed K],
  (l : K) ≠ 0 → (2 : K) ≠ 0 → ∀ c : K, c ≠ 0 → ∀ m : ℕ, 1 ≤ m →
    ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing K m c))) (2 * m - 1 : ℤ), Submodule.span Λ {a} = ⊤

def QuadricTotalSpaceVanishing : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ π : O, π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
    Subsingleton (EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) (2 * m : ℤ))

namespace LocalCohomologyCyclic

theorem cyc_of_surj {Λ M N : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (f : M →ₗ[Λ] N) (hf : LinearMap.range f = ⊤) {a : M} (ha : Submodule.span Λ {a} = ⊤) :
    Submodule.span Λ {f a} = ⊤ := by
  rw [← Set.image_singleton, ← Submodule.map_span, ha, Submodule.map_top, hf]

theorem localCohomology_cyclic_of_cyclic_of_vanishing {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {U X : SmallScheme₂} (ι : U ⟶ X) [IsOpenImmersion ι] (i : ℤ)
    (hc : ∃ a : EtaleHypercohomology (done Λ U) i, Submodule.span Λ {a} = ⊤) (hz : Subsingleton (EtaleHypercohomology (done Λ X) (i + 1))) :
    ∃ c : LocalCohomology₂ Λ ι (i + 1), Submodule.span Λ {c} = ⊤ := by
  obtain ⟨δ, ρ, -, h2, -⟩ := localCohomologyLongExact_holds₂ Λ l k U X ι i
  obtain ⟨a, ha⟩ := hc
  have hρ : LinearMap.ker ρ = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  exact ⟨δ a, cyc_of_surj δ (h2 ▸ hρ) ha⟩

end LocalCohomologyCyclic

open LocalCohomologyCyclic in
theorem qloc'_of_parts (hs : PuncturedQuadricSmooth) (hg : PuncturedQuadricGenericFibre) (hq : AffineQuadricMiddleCyclic) (ht : QuadricTotalSpaceVanishing) : DoublePointLocalCohomologyQuad := by
  intro Λ _ l k _ O K _ _ _ hO h2 π h0 h1 m hm
  have := hO.cl
  have hdom := hO.dom
  have hfr := hO.fr
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2
  have h2O : IsUnit (2 : O) := isUnit_of_mul_isUnit_left h2
  have hlO : IsUnit (l : O) := isUnit_of_mul_isUnit_right h2
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hc : algebraMap O K π ≠ 0 := fun h => h0 (hinj (by rw [h, map_zero]))
  have hlK : (l : K) ≠ 0 := by
    have := hlO.map (algebraMap O K); rw [map_natCast] at this; exact this.ne_zero
  have h2K : (2 : K) ≠ 0 := by
    have := h2O.map (algebraMap O K); rw [map_ofNat] at this; exact this.ne_zero
  obtain ⟨hsm, hqs⟩ := hs O π m hm h2O
  obtain ⟨g, f', sq⟩ := hg O K π m hm hc
  have hb := smoothTraitGenericRestriction_holds Λ l k O K hlO (puncturedQuadricFamily O m π).toScheme _ ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) f' g sq (2 * m - 1)
  obtain ⟨a', ha'⟩ := hq Λ l k K hlK h2K _ hc m hm
  have hcyc : ∃ a : EtaleHypercohomology (done Λ (puncturedQuadricFamily O m π).toScheme) (2 * m - 1 : ℤ), Submodule.span Λ {a} = ⊤ := by
    let e := LinearEquiv.ofBijective (puL Λ g (2 * m - 1 : ℤ)) hb
    refine ⟨e.symm a', cyc_of_surj e.symm.toLinearMap ?_ ha'⟩
    exact LinearMap.range_eq_top.2 e.symm.surjective
  have hz := ht Λ l k O K (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h2) π h0 h1 m hm
  have e1 : (2 * m : ℤ) = (2 * m - 1 : ℤ) + 1 := by ring
  rw [e1] at hz ⊢
  exact localCohomology_cyclic_of_cyclic_of_vanishing (puncturedQuadricFamily O m π).ι _ hcyc hz

theorem doublePointLocalCohomology_of_quadric_inputs (hs : PuncturedQuadricSmooth) (hg : PuncturedQuadricGenericFibre) (hq : AffineQuadricMiddleCyclic) (ht : QuadricTotalSpaceVanishing) : DoublePointLocalCohomology :=
  fun Λ _ l k _ O K _ _ _ _ h2 π h0 h1 m hm => qloc'_of_parts hs hg hq ht Λ l k O K h2 π h0 h1 m hm

end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open MvPolynomial
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace PuncturedQuadricCharts

theorem unit_lift {B : Type} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B)
    (hb : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨d', hd'⟩ := hb.exists_right_inv
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
  have hu : 1 - b * d ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hd', sub_self]
  have h0 : (1 - b * d) * (1 - b * d) = 0 := by
    have : (1 - b * d) * (1 - b * d) ∈ I ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hu hu
    rw [hI] at this
    simpa using this
  refine IsUnit.of_mul_eq_one (d * (1 + (1 - b * d))) ?_
  linear_combination (-1 : B) * h0

abbrev quadCoord (O : Type) [CommRing O] (m : ℕ) (π : O) (i : Fin (2 * m)) : affineQuadricFamilyRing O m π :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

def ptHom {O : Type} [CommRing O] {m : ℕ} {π : O} {B : Type} [CommRing B] [Algebra O B]
    (c : Fin (2 * m) → B) (hc : ∑ j, c j ^ 2 - algebraMap O B π = 0) : affineQuadricFamilyRing O m π →ₐ[O] B :=
  Ideal.Quotient.liftₐ _ (aeval c) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul, map_sub, map_sum, map_pow, aeval_X, aeval_C, hc, mul_zero])

theorem ptHom_y {O : Type} [CommRing O] {m : ℕ} {π : O} {B : Type} [CommRing B] [Algebra O B]
    (c : Fin (2 * m) → B) (hc : ∑ j, c j ^ 2 - algebraMap O B π = 0) (j : Fin (2 * m)) :
    ptHom (π := π) c hc (quadCoord O m π j) = c j := by
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X c j)

theorem hom_ext {O : Type} [CommRing O] {m : ℕ} {π : O} {B : Type} [CommRing B] [Algebra O B]
    (f g : affineQuadricFamilyRing O m π →ₐ[O] B) (h : ∀ j, f (quadCoord O m π j) = g (quadCoord O m π j)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  exact h j

theorem rel_zero (O : Type) [CommRing O] (m : ℕ) (π : O) :
    ∑ j, quadCoord O m π j ^ 2 - algebraMap O (affineQuadricFamilyRing O m π) π = 0 := by
  have : Ideal.Quotient.mk (Ideal.span {∑ i, (MvPolynomial.X i : MvPolynomial (Fin (2 * m)) O) ^ 2 - MvPolynomial.C π})
      (∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h : algebraMap O (affineQuadricFamilyRing O m π) π = Ideal.Quotient.mk _ (MvPolynomial.C π) := rfl
  rw [h]
  simpa [quadCoord, map_sub, map_sum, map_pow] using this

theorem formallySmooth_away (O : Type) [CommRing O] (π : O) (m : ℕ) (i : Fin (2 * m)) (h2 : IsUnit (2 : O)) :
    Algebra.FormallySmooth O (Localization.Away (quadCoord O m π i)) := by
  set L := Localization.Away (quadCoord O m π i)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI φ => ?_
  let φ₀ : affineQuadricFamilyRing O m π →ₐ[O] B ⧸ I := φ.comp (IsScalarTower.toAlgHom O (affineQuadricFamilyRing O m π) L)
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  choose c hc using fun j => hsurj (φ₀ (quadCoord O m π j))
  have hyu : IsUnit (φ₀ (quadCoord O m π i)) := by
    have : IsUnit (algebraMap (affineQuadricFamilyRing O m π) L (quadCoord O m π i)) := IsLocalization.Away.algebraMap_isUnit _
    exact this.map φ
  have hcu : IsUnit (c i) := unit_lift I hI _ (by rw [hc]; exact hyu)
  obtain ⟨v, hv⟩ := hcu.exists_right_inv
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  set F : B := ∑ j, c j ^ 2 - algebraMap O B π with hF
  have hFI : F ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hF]
    have := congrArg φ₀ (rel_zero O m π)
    simp only [map_sub, map_sum, map_pow, AlgHom.commutes, map_zero] at this
    simp only [map_sub, map_sum, map_pow, hc]
    exact this
  set e : B := -(F * algebraMap O B w * v) with he
  have heI : e ∈ I := by
    rw [he]
    exact I.neg_mem (I.mul_mem_right _ (I.mul_mem_right _ hFI))
  have he2 : e * e = 0 := by
    have : e * e ∈ I ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul heI heI
    rw [hI] at this
    simpa using this
  have hw' : 2 * algebraMap O B w = 1 := by
    have := congrArg (algebraMap O B) hw
    rwa [map_mul, map_ofNat, map_one] at this
  let c' : Fin (2 * m) → B := fun j => c j + if j = i then e else 0
  have hmk : ∀ j, Ideal.Quotient.mk I (c' j) = φ₀ (quadCoord O m π j) := by
    intro j
    have : Ideal.Quotient.mk I (if j = i then e else 0) = 0 := by
      split_ifs
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr heI
      · simp
    simp only [c', map_add, this, add_zero, hc]
  have hrel : ∑ j, c' j ^ 2 - algebraMap O B π = 0 := by
    have h1 : ∀ j, c' j ^ 2 = c j ^ 2 + if j = i then 2 * c i * e + e * e else 0 := by
      intro j
      simp only [c']
      split_ifs with h
      · subst h; ring
      · ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h3 : 2 * c i * e = -F := by
      rw [he]
      linear_combination (-F) * (c i * v) * hw' + (-F) * hv
    rw [h3, he2, hF]
    ring
  let ψ₁ : affineQuadricFamilyRing O m π →ₐ[O] B := ptHom c' hrel
  have hkey : (Ideal.Quotient.mkₐ O I).comp ψ₁ = φ₀ := by
    apply hom_ext
    intro j
    simp only [AlgHom.comp_apply, ψ₁, ptHom_y, Ideal.Quotient.mkₐ_eq_mk, hmk]
  have hun : IsUnit (ψ₁ (quadCoord O m π i)) := by
    refine unit_lift I hI _ ?_
    have := congrArg (fun f => f (quadCoord O m π i)) hkey
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [this]
    exact hyu
  have hun' : ∀ y : Submonoid.powers (quadCoord O m π i), IsUnit (ψ₁ y) := by
    rintro ⟨_, n, rfl⟩
    simpa using hun.pow n
  let ψ : L →ₐ[O] B := IsLocalization.liftAlgHom (M := Submonoid.powers (quadCoord O m π i)) hun'
  refine ⟨ψ, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (quadCoord O m π i))
  refine RingHom.ext fun x => ?_
  have hψ : ψ (algebraMap (affineQuadricFamilyRing O m π) L x) = ψ₁ x := IsLocalization.lift_eq _ _
  change Ideal.Quotient.mk I (ψ (algebraMap (affineQuadricFamilyRing O m π) L x)) = φ (algebraMap (affineQuadricFamilyRing O m π) L x)
  rw [hψ]
  exact AlgHom.congr_fun hkey x

theorem finPres_away (O : Type) [CommRing O] (π : O) (m : ℕ) (i : Fin (2 * m)) :
    Algebra.FinitePresentation O (Localization.Away (quadCoord O m π i)) := by
  have : Algebra.FinitePresentation O (affineQuadricFamilyRing O m π) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have : Algebra.FinitePresentation (affineQuadricFamilyRing O m π) (Localization.Away (quadCoord O m π i)) :=
    IsLocalization.Away.finitePresentation (quadCoord O m π i)
  exact Algebra.FinitePresentation.trans O (affineQuadricFamilyRing O m π) _

end PuncturedQuadricCharts
end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace PuncturedQuadricSmoothness
open PuncturedQuadricCharts

theorem smooth_local : IsZariskiLocalAtSource @Smooth.{0} :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)

attribute [local instance] smooth_local

theorem basic_smooth (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (a : A)
    (h : Algebra.Smooth O (Localization.Away a)) {W : SmallScheme₂} (j : W ⟶ Sp A) [IsOpenImmersion j]
    (hr : Set.range j = ((Sp A).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) : Set (Sp A))) :
    Smooth (j ≫ specMapOfRingHom₂ (algebraMap O A)) := by
  let s : Sp (Localization.Away a) ⟶ Sp A := specMapOfRingHom₂ (algebraMap A (Localization.Away a))
  have e : Set.range j = Set.range s := by
    rw [hr, basicOpen_eq_of_affine]
    exact (PrimeSpectrum.localization_away_comap_range _ _).symm
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac j s e, Category.assoc]
  refine IsZariskiLocalAtSource.comp (P := @Smooth) ?_ _
  have hc : s ≫ specMapOfRingHom₂ (algebraMap O A) = specMapOfRingHom₂ (algebraMap O (Localization.Away a)) := by
    simp only [s, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [hc]
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ?_
  exact RingHom.smooth_algebraMap.mpr h

theorem smooth_puncturedQuadric (O : Type) [CommRing O] (π : O) (m : ℕ) (h2 : IsUnit (2 : O)) :
    Smooth ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) := by
  set U := puncturedQuadricFamily O m π with hUdef
  let D : Fin (2 * m) → (Sp (affineQuadricFamilyRing O m π)).Opens := fun i =>
    (Sp (affineQuadricFamilyRing O m π)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (affineQuadricFamilyRing O m π))).inv (quadCoord O m π i))
  have hDU : ∀ i, D i ≤ U := fun i => le_iSup D i
  have hU : iSup (fun i => U.ι ⁻¹ᵁ D i) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) _ hU fun i => ?_
  rw [← Category.assoc]
  refine basic_smooth O (affineQuadricFamilyRing O m π) (quadCoord O m π i) ?_ _ ?_
  · exact ⟨formallySmooth_away O π m i h2, finPres_away O π m i⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hDU i hx⟩, hx, rfl⟩

theorem qs_quadU_toScheme (O : Type) [CommRing O] (π : O) (m : ℕ) : IsQuasiCompactSeparated (puncturedQuadricFamily O m π).toScheme := by
  refine ⟨?_, ?_⟩
  · have : IsCompact ((puncturedQuadricFamily O m π : (Sp (affineQuadricFamilyRing O m π)).Opens) : Set (Sp (affineQuadricFamilyRing O m π))) := by
      rw [puncturedQuadricFamily, TopologicalSpace.Opens.coe_iSup]
      exact isCompact_iUnion fun i => ((isAffineOpen_top _).basicOpen _).isCompact
    exact isCompact_iff_compactSpace.mp this
  · refine ⟨?_⟩
    rw [show terminal.from (puncturedQuadricFamily O m π).toScheme = (puncturedQuadricFamily O m π).ι ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance

end PuncturedQuadricSmoothness

open PuncturedQuadricSmoothness in
theorem puncturedQuadricSmooth_holds : PuncturedQuadricSmooth := fun O _ π m _ h2 => ⟨smooth_puncturedQuadric O π m h2, qs_quadU_toScheme O π m⟩

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

abbrev A1 (κ : Type) [Field κ] : SmallScheme₂ := Sp (Polynomial κ)
abbrev MultiplicativeGroupScheme (κ : Type) [Field κ] : SmallScheme₂ := Sp (Localization.Away (Polynomial.X : Polynomial κ))
abbrev jG (κ : Type) [Field κ] : MultiplicativeGroupScheme κ ⟶ A1 κ :=
  specMapOfRingHom₂ (algebraMap (Polynomial κ) (Localization.Away (Polynomial.X : Polynomial κ)))
abbrev z0 (κ : Type) [Field κ] : Sp κ ⟶ A1 κ := specMapOfRingHom₂ (Polynomial.evalRingHom (0 : κ))

def AffineLineGysin : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∃ (L C : D Λ (A1 κ)) (φ : DerivedArrowOver (jG κ) 0 (done Λ (MultiplicativeGroupScheme κ)) L) (T : Tri (done Λ (A1 κ)) L C)
    (ψ : DerivedArrowOver (z0 κ) (-1) (done Λ (Sp κ)) C), φ.IsPush ∧ φ.comp T.a (jG κ) 0 = DerivedArrowOver.u (jG κ) ∧ ψ.IsPush ∧ ψ.IsCartesianOfDegree

def SmoothFunctionGysin : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (B : Type) [CommRing B] (φ : Polynomial κ →+* B), Smooth (specMapOfRingHom₂ φ) → ∀ n : ℤ,
    ∃ g : EtaleHypercohomology (done Λ (Sp (B ⧸ Ideal.span {φ Polynomial.X}))) (n - 2) →ₗ[Λ] EtaleHypercohomology (done Λ (Sp B)) n,
      LinearMap.ker (puL Λ (specMapOfRingHom₂ (algebraMap B (Localization.Away (φ Polynomial.X)))) n) ≤ LinearMap.range g

def uq (κ : Type) [Field κ] (m : ℕ) (c ι : κ) : affineQuadricFamilyRing κ (m + 1) c :=
  Ideal.Quotient.mk _ (MvPolynomial.X ⟨0, by omega⟩ + MvPolynomial.C ι * MvPolynomial.X ⟨1, by omega⟩)

def uφ (κ : Type) [Field κ] (m : ℕ) (c ι : κ) : Polynomial κ →+* affineQuadricFamilyRing κ (m + 1) c :=
  Polynomial.eval₂RingHom (algebraMap κ _) (uq κ m c ι)

def QuadricCoordinateSmooth : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (2 : κ) ≠ 0 → ∀ c : κ, c ≠ 0 → ∀ ι : κ, ι * ι = -1 →
  ∀ m : ℕ, Smooth (specMapOfRingHom₂ (uφ κ m c ι))

def QuadricOpenPartVanishing : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → (2 : κ) ≠ 0 → ∀ c : κ, c ≠ 0 → ∀ ι : κ, ι * ι = -1 → ∀ (m : ℕ) (n : ℤ), 2 ≤ n →
    Subsingleton (EtaleHypercohomology (done Λ (Sp (Localization.Away (uφ κ m c ι Polynomial.X)))) n)

def QuadricZeroSetCyclic : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → (2 : κ) ≠ 0 → ∀ c : κ, c ≠ 0 → ∀ ι : κ, ι * ι = -1 → ∀ (m : ℕ) (n : ℤ),
    (∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ m c))) n, Submodule.span Λ {a} = ⊤) →
    ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ (m + 1) c ⧸ Ideal.span {uφ κ m c ι Polynomial.X}))) n, Submodule.span Λ {a} = ⊤

def ConicFirstCohomologyCyclic : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → (2 : κ) ≠ 0 → ∀ c : κ, c ≠ 0 →
    ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ 1 c))) (1 : ℤ), Submodule.span Λ {a} = ⊤

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait
end
end

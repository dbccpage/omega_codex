import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Commutant
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints.MorphismStabilizer

open Five CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : Fld} {A B : AbVar K}

theorem spec_fix (g : Gal K) :
    specMap (g.1 : Qb →+* Qb) ≫ specMap (algebraMap K Qb) = specMap (algebraMap K Qb) := by
  rw [StructureMorphism.specMap_comp, fix_comp]

noncomputable def hat (A : AbVar K) (g : Gal K) :
    pullback A.X.hom (specMap (algebraMap K Qb)) ⟶ pullback A.X.hom (specMap (algebraMap K Qb)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap (g.1 : Qb →+* Qb)) (by
    rw [Category.assoc, spec_fix, pullback.condition])

noncomputable def sec (P : Geo A) :
    Spec (.of Qb) ⟶ pullback A.X.hom (specMap (algebraMap K Qb)) :=
  pullback.lift P.mor (𝟙 _) ((StructureMorphism.mor_comp P).trans (Category.id_comp _).symm)

theorem sec_hat (g : Gal K) (P : Geo A) :
    sec (g • P) ≫ hat A g = specMap (g.1 : Qb →+* Qb) ≫ sec P := by
  apply pullback.hom_ext
  · simp only [hat, sec, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, sec, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem isAlg_conj {φ : Geo A →+ Geo B} (h : IsAlg φ) (g : Gal K) :
    IsAlg ((DistribSMul.toAddMonoidHom (Geo B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (Geo A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, spec_fix]
  · obtain rfl : s = sec (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, sec, pullback.lift_fst]) (by rw [h₂, sec, pullback.lift_snd])
    rw [← Category.assoc, sec_hat, Category.assoc,
      ← h _ (sec (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem exists_chart {Ω : Type} [Field Ω] (B : AbVar K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem tensor_fix {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] Qb) : ∃ S : Finset Qb,
    ∀ σ : R ⊗[K] Qb →+* R ⊗[K] Qb, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem integral_base (A : AbVar K) :
    IsIntegral (pullback A.X.hom (specMap (algebraMap K Qb))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (specMap (algebraMap K Qb))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem exists_generic (A : AbVar K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (specMap (algebraMap K Qb))) (_ : IsDominant η)
    (σ : Gal K → Ω →+* Ω), (∀ g, specMap (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset Qb, ∀ g : Gal K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := exists_chart A (0 : Geo A).mor
  let _ : Algebra K R := b.hom.toAlgebra
  have := integral_base A
  have : Nontrivial (R ⊗[K] Qb) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R Qb
      (algebraMap K Qb).injective
  let k : Spec (.of (R ⊗[K] Qb)) ⟶ pullback A.X.hom (specMap (algebraMap K Qb)) :=
    (pullbackSpecIso K R Qb).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have k1 : k ≫ pullback.fst _ _ = specMap Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have k2 : k ≫ pullback.snd _ _ =
      specMap (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := Qb)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] Qb) :=
    (affine_isIntegral_iff (.of (R ⊗[K] Qb))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] Qb) (FractionRing (R ⊗[K] Qb))
  have : IsDominant (specMap (algebraMap (R ⊗[K] Qb) (FractionRing (R ⊗[K] Qb)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : Gal K → R ⊗[K] Qb ≃+* R ⊗[K] Qb := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : Qb ≃ₐ[K] Qb)).toRingEquiv
  have ht : ∀ g (r : R) (z : Qb), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : Gal K → FractionRing (R ⊗[K] Qb) →+* FractionRing (R ⊗[K] Qb) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] Qb) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] Qb) _ c) = algebraMap (R ⊗[K] Qb) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] Qb), inferInstance, specMap (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, k1]
    simp only [← Category.assoc, StructureMorphism.specMap_comp]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, k2, reassoc_of% k2, StructureMorphism.specMap_comp]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] Qb) x
    obtain ⟨S, hS⟩ := tensor_fix c
    obtain ⟨T, hT⟩ := tensor_fix d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem open_stab {φ : Geo A →+ Geo B} (h : IsAlg φ) : ∃ S : Finset Qb, ∀ g : Gal K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := exists_generic A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := exists_chart B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => AdditiveValuedPoints.ext ?_⟩
  have ov : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, spec_fix]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), ov]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := integral_base A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom ov η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = specMap (g.1 : Qb →+* Qb) ≫ (φ P).mor
  rw [h P (sec P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (sec (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← sec_hat, Category.assoc, e2]

end ThetaGeometricPoints.MorphismStabilizer

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : AlgNumberField}

theorem toSchemeHom_point_map {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : Variety K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : ValuedPoint A i) :
    (ValuedPoint.mapRing A ψ h P).toSchemeHom = specMorphism ψ ≫ P.toSchemeHom := rfl

theorem point_map_injective_of_field {K R R' : Type} [Field K] [Field R] [Field R'] (A : Variety K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (ValuedPoint.mapRing A ψ h) := by
  intro P Q e
  have : Flat (specMorphism ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMorphism ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMorphism ψ)
  exact ValuedPoint.ext ((cancel_epi (specMorphism ψ)).mp (congrArg ValuedPoint.toSchemeHom e))

theorem exists_geometricPoint_of_torsion (h : TorsionCount) {A : Variety K} {σ : K →+* ℂ}
    {e : AlgNumbers →+* ℂ}
    (he : e.comp (algebraMap K AlgNumbers) = σ) {n : ℕ} (hn : n ≠ 0) {P : ValuedPoint A σ}
      (hP : n • P = 0) :
    ∃ Q : GeometricPoint A, ValuedPoint.mapRing A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := GeometricPoint A) n).ker →
    (nsmulAddMonoidHom (α := ValuedPoint A σ) n).ker :=
    fun Q => ⟨ValuedPoint.mapRing A e he Q.1, by
      show n • ValuedPoint.mapRing A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A AlgNumbers (algebraMap K AlgNumbers) n hn
  have : Finite (nsmulAddMonoidHom (α := ValuedPoint A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (point_map_injective_of_field A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem nonempty_algNumbers_complex : Nonempty (AlgNumbers →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)⟩

theorem mem_of_forall_galois_fixed [NumberField K] {z : AlgNumbers} (h : ∀ g : AbsGalois K,
    g.1 z = z) : z ∈ K := by
  have := isGalois_algNumbers_of_numberField K
  have h1 : z ∈ (⊥ : IntermediateField K AlgNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem nonempty_retraction_of_fg {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_retraction_ne_zero {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    nonempty_retraction_of_fg (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have k1 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← k1, map_mul]
  exact mul_eq_zero_of_left e _

theorem exists_algebraMap_eq_of_finite_values {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_retraction_ne_zero h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : AlgNumberField} {X : Variety K}

theorem point_map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : ValuedPoint X i) :
    ValuedPoint.mapRing X ψ h' (ValuedPoint.mapRing X φ h P) = ValuedPoint.mapRing X χ h'' P := by
  apply ValuedPoint.ext
  rw [toSchemeHom_point_map, toSchemeHom_point_map, toSchemeHom_point_map, ← Category.assoc,
    specMap_comp_specMap, e]

theorem point_map_id {R : Type} [CommRing R] {i : K →+* R} (h) (P : ValuedPoint X i) :
    ValuedPoint.mapRing X (RingHom.id R) h P = P := by
  apply ValuedPoint.ext
  rw [toSchemeHom_point_map]
  simp [specMorphism]

theorem point_map_injective_of_isDomain {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (ValuedPoint.mapRing X φ h) := by
  intro P Q e
  have : IsDominant (specMorphism φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact ValuedPoint.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((toSchemeHom_comp_structure P).trans (toSchemeHom_comp_structure Q).symm) (specMorphism φ)
      (congrArg ValuedPoint.toSchemeHom e))

variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

noncomputable abbrev structureMap (K : AlgNumberField) (R : Type) [CommRing R]
    [Algebra AlgNumbers R] : K →+* R :=
  (algebraMap AlgNumbers R).comp (algebraMap K AlgNumbers)

theorem algHom_comp_structureMap {R S : Type} [CommRing R] [CommRing S] [Algebra AlgNumbers R]
    [Algebra AlgNumbers S]
    (s : R →ₐ[AlgNumbers] S) : (s : R →+* S).comp (structureMap K R) = structureMap K S :=
  RingHom.ext fun _ => s.commutes _

theorem exists_point_spread_fg (Q : ValuedPoint X (structureMap K Ω)) :
    ∃ (S : Subalgebra AlgNumbers Ω) (_ : S.FG) (Q' : ValuedPoint X (structureMap K S)),
    ValuedPoint.mapRing X (S.val : S →+* Ω) (algHom_comp_structureMap _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[AlgNumbers] AlgNumbers =>
      ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s) Q').Finite →
      ∃ P : GeometricPoint X, ValuedPoint.mapRing X (algebraMap AlgNumbers Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.toSchemeHom x))
  have hr : Set.range Q.toSchemeHom ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.toSchemeHom hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.toSchemeHom := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (structureMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact toSchemeHom_comp_structure Q
  have hab' : ∀ y : K, a (b y) = algebraMap AlgNumbers Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin AlgNumbers (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : ValuedPoint X i, P.toSchemeHom = specMorphism c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMorphism c ≫ j) ?_), rfl⟩
    change (specMorphism c ≫ j) ≫ X.X.hom = specMorphism i
    rw [Category.assoc, ← hb, ← hc, ← specMap_comp_specMap]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := structureMap K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', ValuedPoint.ext ?_, fun hf => ?_⟩
  · rw [toSchemeHom_point_map, hQ', ← Category.assoc, specMap_comp_specMap, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[AlgNumbers] AlgNumbers,
      (ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s) Q').toSchemeHom =
        specMorphism ((s : S →+* AlgNumbers).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [toSchemeHom_point_map, hQ', ← Category.assoc, specMap_comp_specMap]
    have k : ∀ z, ∃ c, algebraMap AlgNumbers S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine exists_algebraMap_eq_of_finite_values ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[AlgNumbers] AlgNumbers =>
          ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s) Q')
        fun s : S →ₐ[AlgNumbers] AlgNumbers => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg ValuedPoint.toSchemeHom h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of AlgNumbers => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := nonempty_retraction_of_fg (S := S) ⟨_, rfl⟩
    refine ⟨ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s) Q',
      ValuedPoint.ext ?_⟩
    rw [toSchemeHom_point_map]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, specMap_comp_specMap, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap AlgNumbers Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem exists_geometricPoint_nsmul_eq {n : ℕ} {P : GeometricPoint X}
    {Q : ValuedPoint X (structureMap K Ω)}
    (h : n • Q = ValuedPoint.mapRing X (algebraMap AlgNumbers Ω) rfl P) :
      ∃ Q₀ : GeometricPoint X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := exists_point_spread_fg Q
  obtain ⟨s⟩ := nonempty_retraction_of_fg hS
  have k : n • Q' = ValuedPoint.mapRing X (algebraMap AlgNumbers S) rfl P := by
    apply point_map_injective_of_isDomain (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (algHom_comp_structureMap _)
    rw [map_nsmul, e, h, point_map_map _ _ _ _ (χ := algebraMap AlgNumbers Ω) rfl]
  refine ⟨ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s) Q', ?_⟩
  have := congrArg (ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s)) k
  rw [map_nsmul] at this
  exact this.trans ((point_map_map _ (s : S →+* AlgNumbers) _ _ (χ := RingHom.id AlgNumbers)
    (RingHom.ext s.commutes)
    rfl P).trans (point_map_id _ P))

theorem card_torsion_eq_of_extension {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := GeometricPoint X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := GeometricPoint X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := ValuedPoint X (structureMap K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨ValuedPoint.mapRing X (algebraMap AlgNumbers Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (point_map_injective_of_field X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • ValuedPoint.mapRing X (algebraMap AlgNumbers Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := exists_point_spread_fg Q.1
    have k : n • Q' = 0 := by
      apply point_map_injective_of_isDomain (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (algHom_comp_structureMap _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := GeometricPoint X) n).ker : Set
      (GeometricPoint X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (ValuedPoint.mapRing X (s : S →+* AlgNumbers) (algHom_comp_structureMap s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, point_map_injective_of_field X (algebraMap AlgNumbers Ω) rfl ?_⟩, Subtype.ext hP⟩
    show ValuedPoint.mapRing X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surjective_nsmul_and_card_of_torus {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem multiplicationIsogeny_of_exponential (h₁ : TangentChartExists) (h₂ : ExponentialLattice) :
    MultiplicationIsogeny := by
  intro K X n hn
  obtain ⟨e⟩ := nonempty_algNumbers_complex
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (structureMap K ℂ)
  obtain ⟨k1, k2⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := surjective_nsmul_and_card_of_torus hu.surj k1 k2 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := ValuedPoint X (structureMap K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (card_torsion_eq_of_extension ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (ValuedPoint.mapRing X (algebraMap AlgNumbers ℂ) rfl P)
    exact exists_geometricPoint_nsmul_eq hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := ValuedPoint X (structureMap K ℂ)) n).ker)
      (fun P => ⟨ValuedPoint.mapRing X (algebraMap AlgNumbers ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (point_map_injective_of_field X _ rfl (congrArg Subtype.val e))
    show n • ValuedPoint.mapRing X (algebraMap AlgNumbers ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem torsionCount_of_multiplicationIsogeny (h : MultiplicationIsogeny) : TorsionCount := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* Ω, e.comp (algebraMap K AlgNumbers) = i := by
    let _ := i.toAlgebra
    let e : AlgNumbers →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (card_torsion_eq_of_extension (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end Abc.AbelianVariety

end

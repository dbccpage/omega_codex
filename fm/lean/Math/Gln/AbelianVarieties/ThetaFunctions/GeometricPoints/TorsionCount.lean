import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.MultiplicationStatement
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.FixedField

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry NumberField Five
namespace TorsionCount₂

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem exists_retr {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_retr_ne {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := exists_retr (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have k1 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← k1, map_mul]
  exact mul_eq_zero_of_left e _

theorem mem_of_finite {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_retr_ne h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : Fld} {X : AbVar K}

theorem map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : AdditiveValuedPoints X i) :
    AdditiveValuedPoints.map X ψ h' (AdditiveValuedPoints.map X φ h P) = AdditiveValuedPoints.map X χ h'' P := by
  apply AdditiveValuedPoints.ext
  rw [ptMap_mor, ptMap_mor, ptMap_mor, ← Category.assoc, StructureMorphism.specMap_comp, e]

theorem map_id {R : Type} [CommRing R] {i : K →+* R} (h) (P : AdditiveValuedPoints X i) :
    AdditiveValuedPoints.map X (RingHom.id R) h P = P := by
  apply AdditiveValuedPoints.ext
  rw [ptMap_mor]
  simp [specMap]

theorem map_inj {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (AdditiveValuedPoints.map X φ h) := by
  intro P Q e
  have : IsDominant (specMap φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact AdditiveValuedPoints.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((StructureMorphism.mor_comp P).trans (StructureMorphism.mor_comp Q).symm) (specMap φ) (congrArg AdditiveValuedPoints.mor e))

variable {Ω : Type} [Field Ω] [Algebra Qb Ω]

noncomputable abbrev str (K : Fld) (R : Type) [CommRing R] [Algebra Qb R] : K →+* R :=
  (algebraMap Qb R).comp (algebraMap K Qb)

theorem alg_comp {R S : Type} [CommRing R] [CommRing S] [Algebra Qb R] [Algebra Qb S]
    (s : R →ₐ[Qb] S) : (s : R →+* S).comp (str K R) = str K S :=
  RingHom.ext fun _ => s.commutes _

theorem spread (Q : AdditiveValuedPoints X (str K Ω)) : ∃ (S : Subalgebra Qb Ω) (_ : S.FG) (Q' : AdditiveValuedPoints X (str K S)),
    AdditiveValuedPoints.map X (S.val : S →+* Ω) (alg_comp _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[Qb] Qb => AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s) Q').Finite →
      ∃ P : Geo X, AdditiveValuedPoints.map X (algebraMap Qb Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.mor x))
  have hr : Set.range Q.mor ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.mor hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.mor := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (str K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact StructureMorphism.mor_comp Q
  have hab' : ∀ y : K, a (b y) = algebraMap Qb Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin Qb (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : AdditiveValuedPoints X i, P.mor = specMap c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMap c ≫ j) ?_), rfl⟩
    change (specMap c ≫ j) ≫ X.X.hom = specMap i
    rw [Category.assoc, ← hb, ← hc, ← StructureMorphism.specMap_comp]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := str K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', AdditiveValuedPoints.ext ?_, fun hf => ?_⟩
  · rw [ptMap_mor, hQ', ← Category.assoc, StructureMorphism.specMap_comp, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[Qb] Qb, (AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s) Q').mor =
        specMap ((s : S →+* Qb).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [ptMap_mor, hQ', ← Category.assoc, StructureMorphism.specMap_comp]
    have k : ∀ z, ∃ c, algebraMap Qb S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine mem_of_finite ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[Qb] Qb => AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s) Q')
        fun s : S →ₐ[Qb] Qb => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg AdditiveValuedPoints.mor h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of Qb => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := exists_retr (S := S) ⟨_, rfl⟩
    refine ⟨AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s) Q', AdditiveValuedPoints.ext ?_⟩
    rw [ptMap_mor]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, StructureMorphism.specMap_comp, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap Qb Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem descend {n : ℕ} {P : Geo X} {Q : AdditiveValuedPoints X (str K Ω)}
    (h : n • Q = AdditiveValuedPoints.map X (algebraMap Qb Ω) rfl P) : ∃ Q₀ : Geo X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := spread Q
  obtain ⟨s⟩ := exists_retr hS
  have k : n • Q' = AdditiveValuedPoints.map X (algebraMap Qb S) rfl P := by
    apply map_inj (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_comp _)
    rw [map_nsmul, e, h, map_map _ _ _ _ (χ := algebraMap Qb Ω) rfl]
  refine ⟨AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s) Q', ?_⟩
  have := congrArg (AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s)) k
  rw [map_nsmul] at this
  exact this.trans ((map_map _ (s : S →+* Qb) _ _ (χ := RingHom.id Qb) (RingHom.ext s.commutes)
    rfl P).trans (map_id _ P))

theorem rigid {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := Geo X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := Geo X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := AdditiveValuedPoints X (str K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨AdditiveValuedPoints.map X (algebraMap Qb Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (ptMap_injective X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • AdditiveValuedPoints.map X (algebraMap Qb Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := spread Q.1
    have k : n • Q' = 0 := by
      apply map_inj (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_comp _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := Geo X) n).ker : Set (Geo X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (AdditiveValuedPoints.map X (s : S →+* Qb) (alg_comp s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, ptMap_injective X (algebraMap Qb Ω) rfl ?_⟩, Subtype.ext hP⟩
    show AdditiveValuedPoints.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem count_quot {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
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

end TorsionCount₂

theorem multiplication_of (h₁ : ExpExists) (h₂ : ExpLattice) : Multiplication := by
  intro K X n hn
  obtain ⟨e⟩ := exists_emb
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (TorsionCount₂.str K ℂ)
  obtain ⟨k1, k2⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := TorsionCount₂.count_quot hu.surj k1 k2 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := AdditiveValuedPoints X (TorsionCount₂.str K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (TorsionCount₂.rigid ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (AdditiveValuedPoints.map X (algebraMap Qb ℂ) rfl P)
    exact TorsionCount₂.descend hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := AdditiveValuedPoints X (TorsionCount₂.str K ℂ)) n).ker)
      (fun P => ⟨AdditiveValuedPoints.map X (algebraMap Qb ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (ptMap_injective X _ rfl (congrArg Subtype.val e))
    show n • AdditiveValuedPoints.map X (algebraMap Qb ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem torsionCount_of (h : Multiplication) : TorsionCount := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : Qb →+* Ω, e.comp (algebraMap K Qb) = i := by
    let _ := i.toAlgebra
    let e : Qb →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (TorsionCount₂.rigid (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end ThetaGeometricPoints

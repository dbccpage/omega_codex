import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.BaseChange
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Exponential
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.LinearHomomorphisms
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.LocalQuotients

section
open Abc.Galois Abc.ThetaFunction
namespace Abc.AbelianVariety.Torus

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem pointMap_pointMap {K : AlgNumberField} {A : Variety K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : ValuedPoint A i) :
    ValuedPoint.mapRing A ψ' h' (ValuedPoint.mapRing A ψ h P) = ValuedPoint.mapRing A χ h'' P := by
  subst w
  apply ValuedPoint.ext
  show CategoryTheory.CategoryStruct.comp (specMorphism ψ')
    (CategoryTheory.CategoryStruct.comp (specMorphism ψ) P.toSchemeHom) = _
  rw [← CategoryTheory.Category.assoc, specMap_comp_specMap]
  rfl

variable {K : AlgNumberField} {A : Variety K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits Abc.AbelianVariety.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_matrix_extendHom_exponential {F : AlgNumberField} {B : Variety F}
    {φ : GeometricPoint A →+ GeometricPoint B} (h : IsGeometricHom φ) (a : TangentChart A)
    (b : TangentChart B) :
    ∃ J : Matrix (Fin (varietyDimension B)) (Fin (varietyDimension A)) AlgNumbers,
      ∀ (e : AlgNumbers →+* ℂ) σ σ' (p : e.comp (algebraMap K AlgNumbers) = σ)
      (p' : e.comp (algebraMap F AlgNumbers) = σ') (u : _ →+ ValuedPoint A σ)
        (v : _ →+ ValuedPoint B σ'), IsExponential a.t u → IsExponential b.t v →
        ∀ z, extendHom h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := nonempty_etaleChart_dim A
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, hu₀⟩ := a.exp (e₀.comp (algebraMap K AlgNumbers))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F AlgNumbers))
  obtain ⟨c, hc⟩ := C.exists_jacobian (C.origin_mem_iff.1 (u₀.map_zero ▸ hu₀.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] AlgNumbers)) ⟶ geometricFibre A := pullback.lift
    (Affine.specOfHom (includeLeft (R := K) (S := K) (B := AlgNumbers)).toRingHom ≫
      Complex.underlying C.θ)
    (Affine.specOfHom (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.underlying C.θ ≫ A.X.hom = Affine.specOfHom
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.specOfHom_comp, ← Affine.specOfHom_comp]
      exact congrArg Affine.specOfHom (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : AlgNumbers →+* Ω)
    (P : ValuedPoint A (e.comp (algebraMap K AlgNumbers)))
      (w : C.S ⊗[K] AlgNumbers →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.toSchemeHom = Affine.specOfHom z ≫ Complex.underlying C.θ →
        (extendHom h e rfl rfl P).toSchemeHom = Affine.specOfHom w ≫ j ≫ underlyingHom h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ underlyingHom h) (pullback.hom_ext ?_ ?_)
    · rw [liftPoint_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.specOfHom_comp, h3]
      exact congrArg (Affine.specOfHom · ≫ _) (RingHom.ext h1).symm
    · rw [liftPoint_snd, Category.assoc, pullback.lift_snd, ← Affine.specOfHom_comp]
      exact congrArg Affine.specOfHom (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.specOfHom (productMap ((Algebra.ofId K AlgNumbers).comp C.o)
    (AlgHom.id K AlgNumbers)).toRingHom ≫
      j ≫ underlyingHom h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id AlgNumbers) 0 _ ((Algebra.ofId K AlgNumbers).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.underlying C.one_eq), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (ValuedPoint.mapRing B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.specOfHom e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    exists_fderiv_eval_section_eq_sum (differential_combination_tensor C.o fun a =>
      differential_combination_of_isStandardEtale (n := varietyDimension A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K AlgNumbers), ?_⟩
  rintro e _ _ rfl rfl u v hu hv z
  obtain ⟨L, M, l1, l2, l3⟩ := hc _ _ u (holomorphic_of_isExp hu)
  obtain rfl := hu.deriv.unique l2
  obtain ⟨-, c2⟩ := isUnit_det_of_mulVec_eq l3
  obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_lift (holomorphic_of_isExp hu)
  obtain ⟨Y, y1, y2⟩ : ∃ Y : _ → C.S ⊗[K] AlgNumbers →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K AlgNumbers)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, z1 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have y3 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← y1, ← y2 x, ← map_mul]
    simp
  have y4 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [y3] using (z2 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have y0 : Y 0 = e.comp (productMap ((Algebra.ofId K AlgNumbers).comp C.o)
    (AlgHom.id K AlgNumbers)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [y3, z0]
      | add a b h k => simp only [map_add, h, k]
  have y5 : ∀ᶠ x in 𝓝 0, (((extendHom h e rfl rfl).comp u) x).toSchemeHom = Affine.specOfHom
    (Y x) ≫ j ≫ underlyingHom h :=
    z3.mono fun x hx => key e _ _ _ (y1 x) (y2 x) hx
  have hw : HolomorphicAtOrigin ((extendHom h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨k1, k2⟩ := differentiableAt_eval_section _ y4 (y5.self_of_nhds ▸ hs) s
    exact ⟨(k1.and y5).mono fun x hx => hx.2 ▸ hx.1,
      k2.congr_of_eventuallyEq (y5.mono fun x hx => congrArg (sectionValue · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.hol _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hv.mem)).2.hasFDerivAt
  refine ((isExp_lattice_conjugate_factor hv).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.coordinate l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (z3.mono fun x hx => by simp only [hx, C.eval_parameter])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (y5.mono fun x hx => congrArg (sectionValue · b.U (b.t i)) hx), hc' i e _ Y y0 y2 y4,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, y1, ← k, EtaleChart.coordinate]

theorem linearMap_eq_zero_of_torsion {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : Embedding.DiscreteKernel u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end Abc.AbelianVariety.Torus

end

section
open Abc.Galois Abc.Holomorphic
namespace Abc.AbelianVariety.Torus

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AlgNumberField} {A : Variety K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem exists_ball_quotient_valueAt {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ ValuedPoint A σ} (k : IsExponential t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).toSchemeHom ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V ∧
          p z = q z * sectionValue (u z).toSchemeHom V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).toSchemeHom (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_opens_sections_of_isOpenImmersion (S := R) θ
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (k.hol U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.exists_specOfHom_of_range_subset (R := R) θ (u a).toSchemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self r0) (Set.mem_univ x)))).choose⟩
  choose! Z hZ using fun z (m : z ∈ Metric.ball a r) =>
    Affine.exists_specOfHom_of_range_subset (R := R) θ (u z).toSchemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have an : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((analyticOnNhd_of_differentiableOn (k.hol U s').1 (k.hol U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hZ z m]
        exact (eval_section_comp_ringHom h₁ _).2 s'
  refine ⟨r, r0, fun b m v => ?_⟩
  obtain ⟨f, g, f0, e⟩ := exists_eval_section_eq_div (S := R) θ (z₀ := Z b) (hZ b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨an g z n, an f z n, fun q => f0
    ((an f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hZ z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem isLocalQuotient_valueAt {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ ValuedPoint A σ} (k : IsExponential t u)
    (s : Γ(A.X.left, V)) :
      ThetaFunction.Quotient.IsLocalQuotient fun z => sectionValue (u z).toSchemeHom V s := by
  choose r r0 h using exists_ball_quotient_valueAt k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).toSchemeHom ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (r0 a))
  have c : closure {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, r0 a, fun z q => by
      obtain ⟨b, b1, b2⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b b1 b2
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, b1, b2⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b b1 b2
  have := e a (Metric.mem_ball_self (r0 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (r0 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem exists_compact_translates_cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end Abc.AbelianVariety.Torus

end

section
open Abc.Galois Abc.Holomorphic Abc.ThetaFunction
namespace Abc.AbelianVariety.Torus

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : AlgNumberField} {A : Variety K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ ValuedPoint A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : ValuedPoint A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem div_eq_div_of_proportional {x y : ι → ℂ} (h : Embedding.Proportional x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem ne_zero_iff_of_proportional {x y : ι → ℂ} (h : Embedding.Proportional x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem exists_relation_ratio_coordinates (k : IsExponential t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : Embedding.IsTorusEmbedding π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : ValuedPoint A σ, ⊤ ≤ Q.toSchemeHom ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          sectionValue Q.toSchemeHom V (t r)) P = 0 := by
  classical
  have dm : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have df : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp dm) i
  have an : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    analyticOnNhd_of_differentiableOn isOpen_univ (df i).differentiableOn a trivial
  obtain ⟨C, hC, per⟩ := exists_compact_translates_cover s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue (u z).toSchemeHom V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue (u z).toSchemeHom V (t r)) P = 0 := fun p => by
    refine ThetaFunction.Quotient.exists_relation_of_periodic (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact ThetaFunction.Quotient.isLocalQuotient_div (an p.1) (an p.2)
      | some r => exact isLocalQuotient_valueAt k (t r)
    · obtain ⟨y, hy, m⟩ := per z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, div_eq_div_of_proportional b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, div_eq_div_of_proportional b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (an i z).continuousAt.div (an j z).continuousAt ((ne_zero_iff_of_proportional b j).1 n)
  | some r =>
    exact ((k.hol V (t r)).2.differentiableAt ((k.hol V (t r)).1.mem_nhds hQ)).continuousAt

theorem exists_matrix_conjugate_exponential (k : IsExponential t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : Embedding.IsTorusEmbedding π f)
    (e' : Embedding.IsTorusEmbedding π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → Embedding.Proportional (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, ValuedPoint.mapRing A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := exists_relation_ratio_coordinates k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    ThetaFunction.Quotient.exists_matrix_of_relation e'
    (m.comp (κ.comp ((ValuedPoint.mapRing A _ c').comp u)))
    (τ := fun z r => sectionValue (u z).toSchemeHom V (t r)) (analyticAt_pi_iff.2 fun j =>
      analyticOnNhd_of_differentiableOn (k.hol V (t j)).1 (k.hol V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.hol V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := eval_section_comp_ringHom hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.onto (κ (ValuedPoint.mapRing A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (ne_zero_iff_of_proportional p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (ValuedPoint.mapRing A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (div_eq_div_of_proportional p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : ValuedPoint.mapRing A _ c' (u x) = Q := by
    rw [← hx, pointMap_pointMap (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply ValuedPoint.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.toSchemeHom = _
    simp
  rw [← this]
  rfl

end Abc.AbelianVariety.Torus

end

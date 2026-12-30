import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Multiplication
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.ClosedField
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Morphism
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.AdditionLaw

section

open Abc.ComplexTorus Abc.Galois
namespace Abc.ThetaFunction.Conjugate

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgNumberField}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealVector (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))}

structure IsConjugateGraph (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (RealVector (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))) :
      Prop where
  sg : IsPeriodMatrix Ω
  lat : IsFullLattice Λ
  le : K ≤ realLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ realLattice g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  hol : ∀ x, ∃ q : (Fin g → ℂ) → LevelIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (thetaCoordinate 4 Ω a b)) = c • q z

def IsHolomorphicConjugate (Ω : Matrix (Fin g) (Fin g) ℂ) (j : RealVector (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → LevelIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → periodPoint Ω a' = z → ∃ c : ℂ,
      (fun b => σ (thetaCoordinate 4 Ω a b)) = c • q z

structure IsGaloisTorus (Ω : Matrix (Fin g) (Fin g) ℂ) (j : RealVector (Fin g) →+ A)
    (φ : pointwiseFixer (e '' M) →* Module.End ℤ A) : Prop where
  sg : IsPeriodMatrix Ω
  ker : j.ker ≤ realLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ realLattice g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset AlgNumbers, ∀ σ : pointwiseFixer (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  hol : ∀ σ, IsHolomorphicConjugate Ω j σ.1 (φ σ)

structure HasContinuousLaw {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    AlgNumbers) (θ : RatVector n → AlgNumbers)
    (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ActsOnValues E θ g.1 N U ∧ ∀ a : RatVector n,
    N • a ∈ integralLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : AbsGalois M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end Abc.ThetaFunction.Conjugate

end

section

section
open Abc.AbelianVariety
namespace Abc.ThetaFunction.Conjugate

open Filter Topology CategoryTheory AlgebraicGeometry Abc.AbelianVariety.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_holomorphic_uniformisation {F : Type} [Field F] {n : ℕ} {A : Variety F}
    (C : EtaleChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ ValuedPoint A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => sectionValue (u x).toSchemeHom W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, eo⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AbelianVariety.Complex.specOverMap o ≫ C.θ := by
    rw [eo, AbelianVariety.Complex.specOverMap_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_analytic_chart_of_isStandardEtale (n := n) o
  have b0 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← b0, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ :
    ∃ e : OpenPartialHomeomorph (AbelianVariety.Complex.specOver F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AbelianVariety.Complex.specOverMap w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AbelianVariety.Complex.specOverMap (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AbelianVariety.Complex.isOpenEmbedding_complexPoints C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AbelianVariety.Complex.isOpenEmbedding_complexPoints
        C.θ), fun _ => rfl⟩
  have an : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AbelianVariety.Complex.specOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AbelianVariety.Complex.specOverMap (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AbelianVariety.Complex.specOverMap (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AbelianVariety.Complex.exists_fraction_near_point C.θ h
      (congrArg AbelianVariety.Complex.underlying (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((hZ (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((hZ f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsAnalyticChart e := ⟨e1, by rw [ho, e2, b0], by
    simp only [e3, AbelianVariety.Complex.mul_specOverMap_comp]
    refine an _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AbelianVariety.Complex.mul_specOverMap_comp, Prod.fst_zero, Prod.snd_zero, b1, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AbelianVariety.Complex.compactSpace_complexPoints (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AbelianVariety.Complex.exists_analytic_chart_complexPoints A
  obtain ⟨u, u1, u2, u3, ⟨k, k1, k2, k3⟩, -⟩ := exists_exp_of_compact_group hc hd
  have dk : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AbelianVariety.Complex.underlying (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AbelianVariety.Complex.underlying (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          sectionValue (AbelianVariety.Complex.underlying (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AbelianVariety.Complex.exists_affine_chart_at_point (u z).toMul
    have ev1 : ∀ᶠ x in 𝓝 0, AbelianVariety.Complex.underlying (u (z + x)).toMul = Affine.specOfHom
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AbelianVariety.Complex.underlying ((AbelianVariety.Complex.specOverMap includeLeft ≫ κ) *
          (AbelianVariety.Complex.specOverMap includeRight ≫ C.θ)) := k1.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, AbelianVariety.Complex.mul_specOverMap_comp]; rfl
    obtain ⟨q1, q2⟩ :=
      differentiableAt_eval_section (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (dk b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev1.self_of_nhds, add_zero]; exact hz) s
    have tz : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tz.eventually (ev1.and q1)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tz.eventually ev1).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (sectionValue · W s) hx
  exact ⟨u, u1, u2, u3, key⟩

end Abc.ThetaFunction.Conjugate

end

section
open Abc.AbelianVariety Abc.ComplexTorus Abc.Galois Abc.ProjectiveModel
namespace Abc.ThetaFunction.Conjugate

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgNumberField}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealVector (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_variety_of_projective_group {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : IsProjectiveSet x) (ρ : pointwiseFixer (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : HasSubtractionLaw
      (RingHom.id k) x) :
    ∃ (A : Variety F) (c : ProjectiveCharts A.X J) (Θ : ValuedPoint A i ≃+ G), ∀ P,
      c.HoldsAt P.toSchemeHom (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → pointwiseFixer (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have sm : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have iv : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := sm (f g.symm) a
    obtain ⟨v, -, hv⟩ := sm (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← hv]
    exact (g.apply_symm_apply _).symm.trans this
  have sv : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := sm (f g) (ρ (f g.symm) a)
      rwa [iv] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    exists_projective_variety_of_points (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := isIntegral_tensor_of_geometricallyIntegral X X
  obtain ⟨_, _⟩ := isIntegral_tensor_of_geometricallyIntegral (X ⊗ X) X
  have mn : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      IsVeryDense ((·.left) '' (Set.univ : Set (specOverBase i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact dense_range_points_of_isAlgClosed _ T
  have law' := laws_descend_of_galois_stable (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact sv g a.1
    · exact sv g a.2, by
    simpa only [← map_sub] using (sv g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := exists_hom_of_sections c (mn (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_sections_sub h₁ ![fst X X, snd X X] law' P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := sm (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      ProjectiveCharts.HoldsAt.descend c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.iff_unit_smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := exists_grpObj_of_sub θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => hom_ext_of_dense (mn X) fun P _ => e P) fun f g e =>
      hom_ext_of_dense (mn _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem exists_variety_of_embedded_torus {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : IsTorusOver (RingHom.id ℂ) Λ X) :
    ∃ (A : Variety ℂ) (c : ProjectiveCharts A.X J) (u : E →+ ValuedPoint A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.HoldsAt (u z).toSchemeHom (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    exists_variety_of_projective_group (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.exists_eq_smul_of_forms hy fun p d hp k => H p fun a c =>
        (eval₂_smul_of_isHomogeneous_degree hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, k1⟩, b, d, k2⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.exists_torsion_eval_mul_ne_zero ⟨_, c, k1⟩ ⟨_, d, k2⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, p3⟩ := h.laws (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := p3 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.iff_unit_smul.2 ⟨Units.mk0 d d0, e⟩

theorem isLattice_of_periods_iff (h : IsPeriodMatrix Ω) (k : ∀ a, periodPoint Ω a ∈ Λ ↔
    a ∈ realLattice g) : IsFullLattice Λ := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := mem_realLattice_iff_exists_eq_int.1 ((k a).1 hz)
    have e' : ‖latticeVector l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (mem_realLattice_iff_exists_eq_int.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [latticeVector, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [latticeVector, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_conjugate_torus_graph (h : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Λ G, IsConjugateGraph Ω σ Λ (realLattice g) G := by
  obtain ⟨Λ, k, tk⟩ := exists_embeddedTorus_thetaVector_four h
  obtain ⟨A, c, u₀, u1, rfl, u3⟩ := exists_variety_of_embedded_torus tk
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨n, ⟨C⟩⟩ := exists_etaleChart A
  obtain ⟨u, hu, k1, k2, k3⟩ := exists_holomorphic_uniformisation C (σ : ℂ →+* ℂ)
  let m := ValuedPoint.mapRing A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := point_map_injective_of_field A _ rfl
  have m2 : Function.Surjective m := fun Q =>
    ⟨ValuedPoint.mapRing A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      ValuedPoint.ext (by
      change specMorphism _ ≫ specMorphism _ ≫ Q.toSchemeHom = Q.toSchemeHom
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (surjective_nsmul_and_card_of_torus hu k1 k2 two_ne_zero).2
    have b := (surjective_nsmul_and_card_of_torus (u := m.comp u₀) (m2.comp u1)
      (km ▸ (isLattice_of_periods_iff h k).1)
      (km ▸ (isLattice_of_periods_iff h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : RealVector (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨k1, k2⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((m2.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_coordinates (u x).toSchemeHom
  refine ⟨fun z b => sectionValue (u z).toSchemeHom (c.U j) (c.t j b), ?_⟩
  filter_upwards [(k3 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (k3 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).toSchemeHom = specMorphism (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).toSchemeHom :=
    congrArg ValuedPoint.toSchemeHom e
  have := (e' ▸ (u3 (P a)).map c (σ : ℂ →+* ℂ)).chart c j
  rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate, ← hP]
  generalize expPiI _ = t
  refine ⟨σ t * σ (holomorphicCoordinate 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end Abc.ThetaFunction.Conjugate

end

end

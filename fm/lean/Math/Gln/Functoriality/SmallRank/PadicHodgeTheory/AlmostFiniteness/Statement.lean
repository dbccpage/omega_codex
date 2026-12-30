import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.TwistCohomologyFinite
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PadicHodge UnitarySimilitudeShimura
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace ChartCoverNerve
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} (P : FiniteMapToProjectiveSpace f r)
abbrev im {a : ℕ} (I : Fin (a + 1) → Fin (r + 1)) : Finset (Fin (r + 1)) := Finset.univ.image I
theorem im_ne {a : ℕ} (I : Fin (a + 1) → Fin (r + 1)) : (im I).Nonempty :=
  ⟨I 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
abbrev NerveRing (a : ℕ) : Type := ∀ I : Fin (a + 1) → Fin (r + 1), P.W (im I)
def Aff : Prop := ∀ J : Finset (Fin (r + 1)), J.Nonempty → IsAffineOpen (P.ChartIntersection J)
def face (a : ℕ) (j : Fin (a + 2)) : NerveRing P a →+* NerveRing P (a + 1) :=
  RingHom.pi fun I => (P.ρ (img_face I j)).toRingHom.comp (Pi.evalRingHom _ (I ∘ j.succAbove))
theorem im_const {a : ℕ} (I : Fin (a + 1) → Fin (r + 1)) (i : Fin (a + 1)) :
    im (fun _ : Fin 1 => I i) ⊆ im I := by
  intro k hk; obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hk
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
def pr (a : ℕ) (i : Fin (a + 1)) : NerveRing P 0 →+* NerveRing P a :=
  RingHom.pi fun I => (P.ρ (im_const I i)).toRingHom.comp (Pi.evalRingHom _ fun _ => I i)
variable {P} (ha : Aff P)
def v (a : ℕ) : Sp (NerveRing P a) ⟶ X :=
  inv (sigmaSpec fun I : Fin (a + 1) → Fin (r + 1) => CommRingCat.of (P.W (im I))) ≫
    Sigma.desc fun I => (ha (im I) (im_ne I)).fromSpec
variable {p : ℕ} [Fact p.Prime] (ι : R₀ →+* PadicComplexIntegers₃ p)
def u0 : fib ι f (v ha 0) ⟶ (Functor.const _).obj PUnit := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
def fibMap {R R' : Type} [CommRing R] [CommRing R'] {w : Sp R ⟶ X} {w' : Sp R' ⟶ X} (ψ : R →+* R')
    (h : spectrumMap₂ ψ ≫ w = w') : fib ι f w' ⟶ fib ι f w where
  app c := TypeCat.ofHom fun y => ⟨y.1.comp ψ, by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact (congrArg (Spec.map (CommRingCat.ofHom y.1) ≫ ·) h).trans y.2⟩
  naturality _ _ _ := rfl
def Cov : Prop := ∀ c, Nonempty ((fib ι f (v ha 0)).obj c)
structure Nerve where
  hv : ∀ a (j : Fin (a + 2)), spectrumMap₂ (face P a j) ≫ v ha a = v ha (a + 1)
  hp : ∀ a (i : Fin (a + 1)), spectrumMap₂ (pr P a i) ≫ v ha 0 = v ha a
  e : ∀ a, cechNerveTuples (u0 ha ι) a ≅ fib ι f (v ha a)
  equivCompProj : ∀ a c y (i : Fin (a + 1)), ((e a).hom.app c y).1.comp (pr P a i) = (y.1 i).1
  e0 : ∀ c y, (e 0).hom.app c y = y.1 0
  e_face : ∀ a (j : Fin (a + 2)) c y, (e a).hom.app c ⟨y.1 ∘ j.succAbove, fun _ _ => y.2 _ _⟩ =
    (fibMap ι (face P a j) (hv a j)).app c ((e (a + 1)).hom.app c y)
def HasNerveCharts (d : ℕ) : Prop := ∀ a (I : Fin (a + 1) → Fin (r + 1)), ∃ T : Fin d → P.W (im I),
  (∀ i, IsUnit (T i)) ∧ (MvPolynomial.aeval (R := R₀) T).toRingHom.Etale
end ChartCoverNerve

namespace AlmostQuasiCoherent
variable (p : ℕ) [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} {f : X ⟶ Sp R₀}
  {r : ℕ} (P : FiniteMapToProjectiveSpace f r)
def IntegerSubring (L : IntermediateField ℚ_[p] (Qp p)) : Subring (PadicComplexIntegers₃ p) where
  carrier := {x | ∃ y ∈ L, (x : ℂ_[p]) = ((y : Qp p) : ℂ_[p])}
  mul_mem' := by
    rintro _ _ ⟨y, hy, e⟩ ⟨y', hy', e'⟩
    exact ⟨y * y', L.mul_mem hy hy', by push_cast [e, e']; rfl⟩
  one_mem' := ⟨1, L.one_mem, by push_cast; rfl⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, e⟩ ⟨y', hy', e'⟩
    exact ⟨y + y', L.add_mem hy hy', by push_cast [e, e']; rfl⟩
  zero_mem' := ⟨0, L.zero_mem, by push_cast; rfl⟩
  neg_mem' := by
    rintro _ ⟨y, hy, e⟩
    exact ⟨-y, L.neg_mem hy, by push_cast [e]; rfl⟩
structure AlmostQuasiCoherentSystem where
  G : Finset (Fin (r + 1)) ⥤ ModuleCat.{u} (Ainf p)
  act : ∀ J, P.W J →+* Module.End (Ainf p) (G.obj J)
  act_map : ∀ {J J'} (h : J ⊆ J') (w : P.W J) (y : G.obj J),
    G.map (homOfLE h) (act J w y) = act J' (P.ρ h w) (G.map (homOfLE h) y)
  kp : ∀ J (y : G.obj J), (p : Ainf p) • y = 0
  kt : ∀ J (y : G.obj J), tm (pb p) • y = 0
  loc : ∀ x : Fl p, nF x < 1 → ∀ {J J'} (h : J ⊆ J') {j} (hj : j ∈ J),
    (∀ y' : G.obj J', ∃ (n : ℕ) (y : G.obj J),
      G.map (homOfLE h) y = tm x • act J' (P.ρ h (∏ k ∈ J', P.coordinateRatio hj k) ^ n) y') ∧
    ∀ y : G.obj J, G.map (homOfLE h) y = 0 → ∃ n : ℕ, tm x • act J ((∏ k ∈ J', P.coordinateRatio hj k) ^ n) y = 0
variable {p ι P}
def Loc (Q : AlmostQuasiCoherentSystem.{u} p P) (x : Fl p) (j : Fin (r + 1)) : Prop :=
  ∃ (L : IntermediateField ℚ_[p] (Qp p)) (_ : FiniteDimensional ℚ_[p] L) (hL : ∀ a, ι a ∈ IntegerSubring p L),
    letI : Algebra R₀ (IntegerSubring p L) := (ι.codRestrict _ hL).toAlgebra
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module (P.W {j} ⊗[R₀] IntegerSubring p L) F),
      Module.Finite (P.W {j} ⊗[R₀] IntegerSubring p L) F ∧
    ∃ u : F →+ Q.G.obj {j},
      (∀ w y, u ((w ⊗ₜ (1 : IntegerSubring p L) : P.W {j} ⊗[R₀] IntegerSubring p L) • y) = Q.act {j} w (u y)) ∧
      (∀ (s : IntegerSubring p L) (b : Ainf p) y, PadicHodge.θ p b = s →
        u (((1 : P.W {j}) ⊗ₜ s : P.W {j} ⊗[R₀] IntegerSubring p L) • y) = b • u y) ∧
      (∀ z, tm x • z ∈ Submodule.span (Ainf p) (Set.range u)) ∧
      ∀ (n : ℕ) (y : Fin n → F) (b : Fin n → Ainf p), ∑ i, b i • u (y i) = 0 →
        letI : Module (IntegerSubring p L) F := Module.compHom F
          (Algebra.TensorProduct.includeRight : IntegerSubring p L →ₐ[R₀] P.W {j} ⊗[R₀] IntegerSubring p L).toRingHom
        ∑ i, y i ⊗ₜ[IntegerSubring p L] PadicHodge.θ p (tm x * b i) = (0 : F ⊗[IntegerSubring p L] PadicComplexIntegers₃ p)
end AlmostQuasiCoherent

namespace T
variable (p : ℕ) [Fact p.Prime]
def ChartCoverNerveStatement : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} (f : X ⟶ Sp R₀) (r : ℕ)
  (P : FiniteMapToProjectiveSpace f r) (ha : ChartCoverNerve.Aff P), Nonempty (ChartCoverNerve.Nerve ha ι)
def NerveCharted : Prop := ChartRingFunctoriality → ∀ {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} (f : X ⟶ Sp R₀) (r d : ℕ)
  (P : FiniteMapToProjectiveSpace f r), P.Charted d → ChartCoverNerve.HasNerveCharts (P := P) d
def IntegerRingApproximation : Prop :=
  (∀ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L → IsNoetherianRing (AlmostQuasiCoherent.IntegerSubring p L)) ∧
  (∀ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L → Module.Flat (AlmostQuasiCoherent.IntegerSubring p L) (PadicComplexIntegers₃ p)) ∧
  ∀ o : PadicComplexIntegers₃ p, ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧
    ∃ y ∈ AlmostQuasiCoherent.IntegerSubring p L, o - y ∈ Ideal.span {(p : PadicComplexIntegers₃ p)}
def AlmostFin : Prop := IntegerRingApproximation p → ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃}
  {f : X ⟶ Sp R₀} {r : ℕ} (P : FiniteMapToProjectiveSpace f r) (Q : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{u} p P), (∀ x, nF x < 1 → ∀ j, AlmostQuasiCoherent.Loc (ι := ι) Q x j) →
  ∀ q, IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech Q.G).H q)
end T
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal
namespace PerfectRingCohomology
noncomputable section
namespace ChartNerveMaps
variable {A : Type} [CommRing A]
abbrev q (e : A) : A →+* A ⧸ span {1 - e} := Ideal.Quotient.mk _
theorem q_e (e : A) : q e e = 1 := by
  have h : e - 1 ∈ Ideal.span ({1 - e} : Set A) := by
    exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
  rw [← map_one (q e)]
  exact Ideal.Quotient.eq.2 h
theorem q_zero {e e' : A} (h : e' * e = 0) : q e e' = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, show e' = e' * (1 - e) by rw [mul_sub, h, mul_one, sub_zero]]
  exact mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
variable {ι : Type} [Fintype ι] {e : ι → A}
theorem pi_bij (he : CompleteOrthogonalIdempotents e) :
    Function.Bijective (RingHom.pi fun i => q (e i)) := by
  classical
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · rw [← sub_eq_zero]
    have h : ∀ i, (x - y) * e i = 0 := fun i => by
      have := congrFun hxy i
      simp only [RingHom.pi_apply] at this
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton'] at this
      obtain ⟨c, hc⟩ := this
      rw [← hc, mul_assoc, mul_comm (1 - e i), mul_sub, mul_one, (he.idem i).eq, sub_self, mul_zero]
    rw [← mul_one (x - y), ← he.complete, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  · choose a ha using fun i => Ideal.Quotient.mk_surjective (z i)
    refine ⟨∑ i, a i * e i, funext fun i => ?_⟩
    simp only [RingHom.pi_apply, map_sum, map_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [q_zero (he.ortho hj), mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), q_e, mul_one]
    exact ha i
theorem hom_ext (he : CompleteOrthogonalIdempotents e) {Y : SmallScheme₃} (h₁ h₂ : Sp A ⟶ Y)
    (H : ∀ i, spectrumMap₂ (q (e i)) ≫ h₁ = spectrumMap₂ (q (e i)) ≫ h₂) : h₁ = h₂ := by
  let ψ : A →+* ∀ i, A ⧸ span {1 - e i} := RingHom.pi fun i => q (e i)
  let R : ι → CommRingCat := fun i => CommRingCat.of (A ⧸ span {1 - e i})
  have : IsIso (CommRingCat.ofHom ψ) := by
    rw [ConcreteCategory.isIso_iff_bijective]; exact pi_bij he
  have : IsIso (sigmaSpec R ≫ spectrumMap₂ ψ) := inferInstance
  rw [← cancel_epi (sigmaSpec R ≫ spectrumMap₂ ψ)]
  refine Sigma.hom_ext _ _ fun i => ?_
  simp only [Category.assoc, ι_sigmaSpec_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact H i
theorem lift {Y : SmallScheme₃} {U : Y.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B] (g : Sp B ⟶ Y)
    (hg : Set.range g ⊆ U) : ∃ φ : Γ(Y, U) →+* B, spectrumMap₂ φ ≫ hU.fromSpec = g := by
  refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec g (by rwa [hU.range_fromSpec]))).hom, ?_⟩
  change Spec.map (CommRingCat.ofHom (Spec.preimage _).hom) ≫ _ = _
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
theorem lift_uniq {Y : SmallScheme₃} {U : Y.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B]
    (φ ψ : Γ(Y, U) →+* B) (h : spectrumMap₂ φ ≫ hU.fromSpec = spectrumMap₂ ψ ≫ hU.fromSpec) : φ = ψ := by
  have := (cancel_mono hU.fromSpec).1 h
  have := Spec.map_injective this
  exact congrArg CommRingCat.Hom.hom this
theorem range_fromSpec_comp {Y : SmallScheme₃} {U : Y.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B]
    (φ : Γ(Y, U) →+* B) : Set.range (spectrumMap₂ φ ≫ hU.fromSpec) ⊆ U := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans hU.range_fromSpec.le
theorem range_comp_le {Y Z W : SmallScheme₃} (a : Z ⟶ W) (b : W ⟶ Y) : Set.range (a ≫ b) ⊆ Set.range b := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp]; exact Set.range_comp_subset_range _ _
end ChartNerveMaps
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal
namespace PerfectRingCohomology
noncomputable section
namespace ChartNerveMaps
theorem ext_pi {κ : Type} [Finite κ] (R : κ → Type) [∀ k, CommRing (R k)] {Y : SmallScheme₃}
    (h₁ h₂ : Sp (∀ k, R k) ⟶ Y) (H : ∀ k, spectrumMap₂ (Pi.evalRingHom R k) ≫ h₁ = spectrumMap₂ (Pi.evalRingHom R k) ≫ h₂) :
    h₁ = h₂ := by
  let S : κ → CommRingCat := fun k => CommRingCat.of (R k)
  rw [← cancel_epi (sigmaSpec S)]
  refine Sigma.hom_ext _ _ fun k => ?_
  rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
  exact H k
end ChartNerveMaps
namespace ChartCoverNerve
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r}
theorem ρ_apply {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (w : P.W J) :
    P.ρ h w = (X.presheaf.map (homOfLE (P.UJ_le_UJ_of_subset h)).op).hom w := rfl
theorem ρ_ρ {J J' J'' : Finset (Fin (r + 1))} (h : J ⊆ J') (h' : J' ⊆ J'') (w : P.W J) :
    P.ρ h' (P.ρ h w) = P.ρ (h.trans h') w := by
  change (X.presheaf.map (homOfLE (P.UJ_le_UJ_of_subset h)).op ≫ X.presheaf.map (homOfLE (P.UJ_le_UJ_of_subset h')).op).hom w = _
  rw [← Functor.map_comp]; rfl
theorem ρ_refl {J : Finset (Fin (r + 1))} (h : J ⊆ J) (w : P.W J) : P.ρ h w = w := by
  change (X.presheaf.map (𝟙 _)).hom w = w
  rw [CategoryTheory.Functor.map_id]; rfl
theorem ρ_eq {J J' K : Finset (Fin (r + 1))} (e : J = J') (h : J ⊆ K) (h' : J' ⊆ K) (φ : ∀ J, P.W J) :
    P.ρ h (φ J) = P.ρ h' (φ J') := by subst e; rfl
variable (ha : Aff P)
theorem specMap_restriction_comp_fromSpec {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (hJ : J.Nonempty) (hJ' : J'.Nonempty) :
    spectrumMap₂ (P.ρ h).toRingHom ≫ (ha J hJ).fromSpec = (ha J' hJ').fromSpec :=
  IsAffineOpen.map_fromSpec (ha J hJ) (ha J' hJ') (homOfLE (P.UJ_le_UJ_of_subset h)).op
theorem v_eval (a : ℕ) (I : Fin (a + 1) → Fin (r + 1)) :
    spectrumMap₂ (Pi.evalRingHom (fun I : Fin (a + 1) → Fin (r + 1) => P.W (im I)) I) ≫ v ha a =
      (ha (im I) (im_ne I)).fromSpec := by
  rw [v, ← ι_sigmaSpec_assoc (fun I : Fin (a + 1) → Fin (r + 1) => CommRingCat.of (P.W (im I))),
    IsIso.hom_inv_id_assoc]
  exact Sigma.ι_desc _ _
theorem hv (a : ℕ) (j : Fin (a + 2)) : spectrumMap₂ (face P a j) ≫ v ha a = v ha (a + 1) := by
  refine ChartNerveMaps.ext_pi _ _ _ fun I => ?_
  rw [v_eval, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (Pi.evalRingHom _ I).comp (face P a j) = (P.ρ (img_face I j)).toRingHom.comp
      (Pi.evalRingHom (fun I : Fin (a + 1) → Fin (r + 1) => P.W (im I)) (I ∘ j.succAbove)) from rfl,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, v_eval]
  exact specMap_restriction_comp_fromSpec ha _ (im_ne _) (im_ne I)
theorem hp (a : ℕ) (i : Fin (a + 1)) : spectrumMap₂ (pr P a i) ≫ v ha 0 = v ha a := by
  refine ChartNerveMaps.ext_pi _ _ _ fun I => ?_
  rw [v_eval, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (Pi.evalRingHom _ I).comp (pr P a i) = (P.ρ (im_const I i)).toRingHom.comp
      (Pi.evalRingHom (fun I : Fin 1 → Fin (r + 1) => P.W (im I)) fun _ => I i) from rfl,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, v_eval]
  exact specMap_restriction_comp_fromSpec ha _ (im_ne _) (im_ne I)
end ChartCoverNerve
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal
namespace PerfectRingCohomology
noncomputable section
namespace ChartNerveMaps
variable {A : Type} [CommRing A] {κ : Type} [Fintype κ] [DecidableEq κ] (R : κ → Type) [∀ k, CommRing (R k)]
theorem idem (y : (∀ k, R k) →+* A) : CompleteOrthogonalIdempotents fun k => y (Pi.single k 1) :=
  (CompleteOrthogonalIdempotents.single R).map y
def cmp (y : (∀ k, R k) →+* A) (k : κ) (e : A) (he : y (Pi.single k 1) = e) : R k →+* A ⧸ span {1 - e} where
  toFun x := q e (y (Pi.single k x))
  map_one' := by rw [he, q_e]
  map_mul' x z := by rw [Pi.single_mul, map_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
  map_add' x z := by rw [Pi.single_add, map_add, map_add]
theorem cmp_comp (y : (∀ k, R k) →+* A) (k : κ) (e : A) (he : y (Pi.single k 1) = e) :
    (q e).comp y = (cmp R y k e he).comp (Pi.evalRingHom R k) := by
  refine RingHom.ext fun φ => ?_
  change q e (y φ) = q e (y (Pi.single k (φ k)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply q_zero
  rw [← he, ← map_mul]
  convert map_zero y
  funext l
  by_cases hl : l = k
  · subst hl; simp
  · simp [Pi.single_apply, hl]
theorem q_sub {e x c : A} (hx : IsIdempotentElem x) (h : e = x * c) : q e (1 - x) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨1 - x, by rw [h]; linear_combination c * hx.eq⟩
theorem q_one {e x c : A} (hx : IsIdempotentElem x) (h : e = x * c) : q e x = 1 := by
  have := q_sub hx h; rwa [map_sub, map_one, sub_eq_zero, eq_comm] at this
end ChartNerveMaps
namespace ChartCoverNerve
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r} (ha : Aff P)
theorem comp_eq {A : Type} [CommRing A] {a : ℕ} (y : NerveRing P a →+* A) (g : Sp A ⟶ X) (hy : spectrumMap₂ y ≫ v ha a = g)
    (I : Fin (a + 1) → Fin (r + 1)) (e : A) (he : y (Pi.single I 1) = e) :
    spectrumMap₂ (ChartNerveMaps.q e) ≫ g = spectrumMap₂ (ChartNerveMaps.cmp _ y I e he) ≫ (ha (im I) (im_ne I)).fromSpec := by
  rw [← hy, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ChartNerveMaps.cmp_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, v_eval]
theorem uniq {A : Type} [CommRing A] {a : ℕ} (y₁ y₂ : NerveRing P a →+* A) (h : spectrumMap₂ y₁ ≫ v ha a = spectrumMap₂ y₂ ≫ v ha a)
    (he : ∀ I, y₁ (Pi.single I 1) = y₂ (Pi.single I 1)) : y₁ = y₂ := by
  refine RingHom.ext fun φ => (ChartNerveMaps.pi_bij (ChartNerveMaps.idem _ y₂)).1 (funext fun I => ?_)
  have h1 := comp_eq ha y₁ _ h I _ (he I)
  have h2 := comp_eq ha y₂ _ rfl I _ rfl
  have e := ChartNerveMaps.lift_uniq _ _ _ (h1.symm.trans h2)
  simp only [RingHom.pi_apply]
  rw [← RingHom.comp_apply, ChartNerveMaps.cmp_comp _ y₁ I _ (he I), e, ← ChartNerveMaps.cmp_comp]; rfl
theorem single_eq {a : ℕ} (I : Fin (a + 1) → Fin (r + 1)) :
    (Pi.single I 1 : NerveRing P a) = ∏ i, pr P a i (Pi.single (fun _ => I i) 1) := by
  funext J
  rw [Finset.prod_apply]
  by_cases hJ : J = I
  · subst hJ
    rw [Pi.single_eq_same]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    change P.ρ _ ((Pi.single (fun _ => J i) 1 : NerveRing P 0) fun _ => J i) = 1
    rw [Pi.single_eq_same, map_one]
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ I i := by
      by_contra h; push_neg at h; exact hJ (funext h)
    rw [Pi.single_eq_of_ne hJ]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    change P.ρ _ ((Pi.single (fun _ => I i) 1 : NerveRing P 0) fun _ => J i) = 0
    rw [Pi.single_eq_of_ne (fun h => hi (congrFun h 0)), map_zero]
theorem inj {A : Type} [CommRing A] {a : ℕ} (y₁ y₂ : NerveRing P a →+* A) (h : spectrumMap₂ y₁ ≫ v ha a = spectrumMap₂ y₂ ≫ v ha a)
    (hp : ∀ i, y₁.comp (pr P a i) = y₂.comp (pr P a i)) : y₁ = y₂ :=
  uniq ha y₁ y₂ h fun I => by
    rw [single_eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => RingHom.congr_fun (hp i) _
end ChartCoverNerve
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal
namespace PerfectRingCohomology
noncomputable section
theorem ChartNerveMaps.specMap_comp₉ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (ψ : R →+* S) (φ : S →+* T) :
    spectrumMap₂ (φ.comp ψ) = spectrumMap₂ φ ≫ spectrumMap₂ ψ := by
  simp only [spectrumMap₂, CommRingCat.ofHom_comp, Spec.map_comp]
namespace ChartCoverNerve
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r} (ha : Aff P)
variable {A : Type} [CommRing A] {a : ℕ} (y : Fin (a + 1) → (NerveRing P 0 →+* A))
def E (I : Fin (a + 1) → Fin (r + 1)) : A := ∏ i, y i (Pi.single (fun _ => I i) 1)
theorem x_sum (i : Fin (a + 1)) : ∑ j : Fin (r + 1), y i (Pi.single (fun _ => j) 1) = 1 := by
  rw [← (ChartNerveMaps.idem _ (y i)).complete]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (r + 1))).symm _ _ (fun j => rfl)
theorem completeOrthogonalIdempotents_chart : CompleteOrthogonalIdempotents (E y) := by
  classical
  refine ⟨⟨fun I => ?_, fun I J hIJ => ?_⟩, ?_⟩
  · unfold IsIdempotentElem E; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => ((ChartNerveMaps.idem _ (y i)).idem _).eq
  · obtain ⟨i, hi⟩ : ∃ i, I i ≠ J i := by
      by_contra h; push_neg at h; exact hIJ (funext h)
    simp only [E]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((ChartNerveMaps.idem _ (y i)).ortho (fun h => hi (congrFun h 0)))
  · exact (Fintype.prod_sum (fun i j => y i (Pi.single (fun _ => j) 1))).symm.trans
      (Finset.prod_eq_one fun i _ => x_sum y i)
theorem E_fac (I : Fin (a + 1) → Fin (r + 1)) (i : Fin (a + 1)) :
    E y I = y i (Pi.single (fun _ => I i) 1) * ∏ l ∈ Finset.univ.erase i, y l (Pi.single (fun _ => I l) 1) :=
  (Finset.mul_prod_erase _ (fun l => y l (Pi.single (fun _ => I l) 1)) (Finset.mem_univ i)).symm
variable {y} (g : Sp A ⟶ X) (hy : ∀ i, spectrumMap₂ (y i) ≫ v ha 0 = g)
include hy
theorem range_E (I : Fin (a + 1) → Fin (r + 1)) : Set.range (spectrumMap₂ (ChartNerveMaps.q (E y I)) ≫ g) ⊆ P.ChartIntersection (im I) := by
  rw [FiniteMapToProjectiveSpace.ChartIntersection, TopologicalSpace.Opens.coe_finset_inf]
  refine Finset.le_inf fun b hb => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
  have hx := ((ChartNerveMaps.idem _ (y i)).idem (fun _ => I i))
  have hm : span {1 - y i (Pi.single (fun _ => I i) 1)} ≤ span {1 - E y I} := by
    rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ChartNerveMaps.q_sub hx (E_fac y I i)
  have e1 : ChartNerveMaps.q (E y I) = (Ideal.Quotient.factor hm).comp (ChartNerveMaps.q _) := (Ideal.Quotient.factor_comp_mk hm).symm
  rw [e1, ChartNerveMaps.specMap_comp₉, Category.assoc,
    comp_eq ha (y i) g (hy i) (fun _ => I i) _ rfl]
  refine (ChartNerveMaps.range_comp_le _ _).trans ((ChartNerveMaps.range_fromSpec_comp _ _).trans ?_)
  exact P.UJ_le_U_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
theorem ex_φ (I : Fin (a + 1) → Fin (r + 1)) : ∃ φ : P.W (im I) →+* A ⧸ span {1 - E y I},
    spectrumMap₂ φ ≫ (ha (im I) (im_ne I)).fromSpec = spectrumMap₂ (ChartNerveMaps.q (E y I)) ≫ g :=
  ChartNerveMaps.lift _ _ (range_E ha g hy I)
def Y : NerveRing P a →+* A :=
  ((RingEquiv.ofBijective _ (ChartNerveMaps.pi_bij (completeOrthogonalIdempotents_chart y))).symm : _ →+* A).comp
    (RingHom.pi fun I => (Classical.choose (ex_φ ha g hy I)).comp (Pi.evalRingHom _ I))
theorem qY (I : Fin (a + 1) → Fin (r + 1)) :
    (ChartNerveMaps.q (E y I)).comp (Y ha g hy) = (Classical.choose (ex_φ ha g hy I)).comp (Pi.evalRingHom _ I) := by
  refine RingHom.ext fun φ => ?_
  exact congrFun (RingEquiv.apply_symm_apply (RingEquiv.ofBijective _ (ChartNerveMaps.pi_bij (completeOrthogonalIdempotents_chart y))) _) I
theorem Y_v : spectrumMap₂ (Y ha g hy) ≫ v ha a = g := by
  refine ChartNerveMaps.hom_ext (completeOrthogonalIdempotents_chart y) _ _ fun I => ?_
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, qY, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc, v_eval]
  exact Classical.choose_spec (ex_φ ha g hy I)
theorem tuple_map_comp_proj (i : Fin (a + 1)) : (Y ha g hy).comp (pr P a i) = y i := by
  classical
  refine uniq ha _ _ ?_ fun K => (ChartNerveMaps.pi_bij (completeOrthogonalIdempotents_chart y)).1 (funext fun I => ?_)
  · rw [ChartNerveMaps.specMap_comp₉, Category.assoc, hp, Y_v, hy]
  · simp only [RingHom.pi_apply]
    rw [RingHom.comp_apply, ← RingHom.comp_apply (ChartNerveMaps.q _), qY]
    change Classical.choose (ex_φ ha g hy I) (P.ρ (im_const I i) ((Pi.single K 1 : NerveRing P 0) fun _ => I i)) = _
    have hx := ((ChartNerveMaps.idem _ (y i)).idem (fun _ => I i))
    by_cases hK : (fun _ : Fin 1 => I i) = K
    · subst hK
      rw [Pi.single_eq_same, map_one, map_one, ChartNerveMaps.q_one hx (E_fac y I i)]
    · rw [Pi.single_eq_of_ne hK, map_zero, map_zero, eq_comm]
      apply ChartNerveMaps.q_zero
      rw [E_fac y I i, ← mul_assoc, (ChartNerveMaps.idem _ (y i)).ortho (Ne.symm hK), zero_mul]
end ChartCoverNerve
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura PadicHodge
namespace PerfectRingCohomology
noncomputable section
namespace ChartCoverNerve
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r} (ha : Aff P)
variable {p : ℕ} [Fact p.Prime] (ι : R₀ →+* PadicComplexIntegers₃ p)
def res (a : ℕ) : fib ι f (v ha a) ⟶ cechNerveTuples (u0 ha ι) a where
  app c := TypeCat.ofHom fun Y => ⟨fun i => ⟨Y.1.comp (pr P a i), by
    change spectrumMap₂ (Y.1.comp (pr P a i)) ≫ v ha 0 = _
    rw [ChartNerveMaps.specMap_comp₉, Category.assoc, hp]; exact Y.2⟩, fun _ _ => rfl⟩
  naturality _ _ _ := rfl
theorem res_bij (a : ℕ) (c : TestObjectOverScheme ι f) : Function.Bijective ((res ha ι a).app c) := by
  refine ⟨fun Y₁ Y₂ h => Subtype.ext (inj ha Y₁.1 Y₂.1 (Y₁.2.trans Y₂.2.symm) fun i => ?_), fun t => ?_⟩
  · exact congrArg (fun z : (cechNerveTuples (u0 ha ι) a).obj c => (z.1 i).1) h
  · have hy : ∀ i, spectrumMap₂ (t.1 i).1 ≫ v ha 0 = c.2.1 := fun i => (t.1 i).2
    refine ⟨⟨Y ha c.2.1 hy, Y_v ha c.2.1 hy⟩, Subtype.ext (funext fun i => Subtype.ext ?_)⟩
    exact tuple_map_comp_proj ha c.2.1 hy i
instance (a : ℕ) : IsIso (res ha ι a) := by
  have : ∀ c, IsIso ((res ha ι a).app c) := fun c => (isIso_iff_bijective _).2 (res_bij ha ι a c)
  exact NatIso.isIso_of_isIso_app _
def e (a : ℕ) : cechNerveTuples (u0 ha ι) a ≅ fib ι f (v ha a) := (asIso (res ha ι a)).symm
theorem res_e (a : ℕ) (c : TestObjectOverScheme ι f) (y : (cechNerveTuples (u0 ha ι) a).obj c) : (res ha ι a).app c ((e ha ι a).hom.app c y) = y :=
  congrArg (fun φ => φ.app c y) (asIso (res ha ι a)).inv_hom_id
theorem nerve_iso_hom_comp_proj (a : ℕ) (c : TestObjectOverScheme ι f) (y : (cechNerveTuples (u0 ha ι) a).obj c) (i : Fin (a + 1)) :
    ((e ha ι a).hom.app c y).1.comp (pr P a i) = (y.1 i).1 :=
  congrArg (fun z : (cechNerveTuples (u0 ha ι) a).obj c => (z.1 i).1) (res_e ha ι a c y)
theorem chart_projection_zero_zero_eq_id : pr P 0 0 = RingHom.id _ := by
  refine RingHom.ext fun φ => funext fun I => ?_
  have key : ∀ I' (_ : I' = I) (h : im I' ⊆ im I), P.ρ h (φ I') = φ I := by
    rintro _ rfl h; exact ρ_refl h _
  exact key _ (funext fun k => by rw [Fin.fin_one_eq_zero k]) _
theorem face_comp_proj (a : ℕ) (j : Fin (a + 2)) (i : Fin (a + 1)) :
    (face P a j).comp (pr P a i) = pr P (a + 1) (j.succAbove i) := by
  refine RingHom.ext fun φ => funext fun I => ?_
  change P.ρ _ (P.ρ _ (φ fun _ => I (j.succAbove i))) = P.ρ _ (φ fun _ => I (j.succAbove i))
  rw [ρ_ρ]
theorem e0 (c : TestObjectOverScheme ι f) (y : (cechNerveTuples (u0 ha ι) 0).obj c) : (e ha ι 0).hom.app c y = y.1 0 := by
  refine Subtype.ext ?_
  rw [← nerve_iso_hom_comp_proj ha ι 0 c y 0, chart_projection_zero_zero_eq_id]; rfl
theorem e_face (a : ℕ) (j : Fin (a + 2)) (c : TestObjectOverScheme ι f) (y : (cechNerveTuples (u0 ha ι) (a + 1)).obj c) :
    (e ha ι a).hom.app c ⟨y.1 ∘ j.succAbove, fun _ _ => y.2 _ _⟩ =
      (fibMap ι (face P a j) (hv ha a j)).app c ((e ha ι (a + 1)).hom.app c y) := by
  apply (res_bij ha ι a c).1
  refine (res_e ha ι a c ⟨y.1 ∘ j.succAbove, fun _ _ => y.2 _ _⟩).trans
    (Subtype.ext (funext fun i => Subtype.ext ?_))
  change (y.1 (j.succAbove i)).1 = (((e ha ι (a + 1)).hom.app c y).1.comp (face P a j)).comp (pr P a i)
  rw [RingHom.comp_assoc, face_comp_proj, nerve_iso_hom_comp_proj]
theorem surj (hc : Cov ha ι) (c : TestObjectOverScheme ι f) : Function.Surjective ((u0 ha ι).app c) :=
  fun _ => ⟨Classical.choice (hc c), rfl⟩
abbrev nerveY (hc : Cov ha ι) : Res (TestObjectOverScheme ι f) := nerve (u0 ha ι) (surj ha ι hc)
def zIso (a : ℕ) : FreeAbelianFunctor.obj (cechNerveTuples (u0 ha ι) a) ≅ FreeAbelianFunctor.obj (fib ι f (v ha a)) := FreeAbelianFunctor.mapIso (e ha ι a)
variable (p) in
theorem chartCoverNerve_holds : T.ChartCoverNerveStatement p := fun ι _ _ _ _ ha =>
  ⟨{ hv := hv ha, hp := hp ha, e := e ha ι, equivCompProj := nerve_iso_hom_comp_proj ha ι, e0 := e0 ha ι, e_face := e_face ha ι }⟩
end ChartCoverNerve
end
end PerfectRingCohomology
end
section

open CategoryTheory AlgebraicGeometry UnitarySimilitudeShimura
namespace PerfectRingCohomology
noncomputable section
namespace ChartCoverNerve
theorem aff_of (h0 : ChartRingFunctoriality) {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} (P : FiniteMapToProjectiveSpace f r) :
    Aff P := by
  obtain ⟨-, -, -, ha, -⟩ := h0 f r P
  exact ha
theorem nerveCharted_holds : T.NerveCharted := by
  intro h0 R₀ _ X f r d P hC a I
  obtain ⟨-, -, -, -, -, -, -, hG, -⟩ := h0 f r P
  have hj : I 0 ∈ im I := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  obtain ⟨T, hu, he⟩ := hC (I 0)
  let _ := (Sec.res f (P.UJ_le_U_of_mem hj)).toRingHom.toAlgebra
  have := hG (im I) (I 0) hj
  refine ⟨fun i => Sec.res f (P.UJ_le_U_of_mem hj) (T i), fun i => (hu i).map _, ?_⟩
  have e : (MvPolynomial.aeval (R := R₀) fun i => Sec.res f (P.UJ_le_U_of_mem hj) (T i)).toRingHom =
      (algebraMap (Sec f (P.U (I 0))) (P.W (im I))).comp (MvPolynomial.aeval (R := R₀) T).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · change MvPolynomial.aeval _ (MvPolynomial.C c) =
        Sec.res f (P.UJ_le_U_of_mem hj) (MvPolynomial.aeval (R := R₀) T (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
    · change MvPolynomial.aeval _ (MvPolynomial.X i) =
        Sec.res f (P.UJ_le_U_of_mem hj) (MvPolynomial.aeval (R := R₀) T (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [e]
  exact RingHom.Etale.propertyIsLocal.StableUnderCompositionWithLocalizationAwayTarget _
    (∏ k ∈ im I, P.t (I 0) k) _ he
end ChartCoverNerve
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge ProjSpaceCech
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable (p : ℕ) [Fact p.Prime]
abbrev AinfModPTeichmuller : Type := Ainf p ⧸ Ideal.span {(p : Ainf p), tm (pb p)}
variable {p} (r : ℕ) (n : ℕ) (d : ℤ)
def TwistedMonomialFunctor : Finset (Fin (r + 1)) ⥤ ModuleCat.{0} (Ainf p) where
  obj J := ModuleCat.of (Ainf p) (Twist.Sec (Fin n → AinfModPTeichmuller p) r d J)
  map {J J'} h := ModuleCat.ofHom (Finsupp.lmapDomain (Fin n → AinfModPTeichmuller p) (Ainf p) (Twist.Mon.incl r d h.le))
  map_id J := by
    ext1; refine LinearMap.ext fun x => ?_
    change Finsupp.mapDomain _ x = x
    exact (congrArg (Finsupp.mapDomain · x) (funext fun a => rfl : Twist.Mon.incl r d (le_refl J) = id)).trans
      Finsupp.mapDomain_id
  map_comp {J J' J''} h h' := by
    ext1; refine LinearMap.ext fun x => ?_
    change Finsupp.mapDomain _ x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    rw [← Finsupp.mapDomain_comp]; rfl
theorem cech_d_eq (i : ℕ) (f : (orderedCech (TwistedMonomialFunctor (p := p) r n d)).X i) :
    (orderedCech (TwistedMonomialFunctor (p := p) r n d)).d i f = Twist.d (Fin n → AinfModPTeichmuller p) r d i f := by
  have h := Cx.alt_d (cechFace (TwistedMonomialFunctor (p := p) r n d) (fun _ s => StrictMono s)
    (fun _ _ j h => h.comp (Fin.strictMono_succAbove j))) (cechFace_cechFace _ _ _) i f
  erw [h]
  funext s
  rw [Finset.sum_apply]
  erw [Twist.d_apply]
  rfl
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura AlgebraicGeometry
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable (p : ℕ) [Fact p.Prime] (r : ℕ)
def M0 (J : Finset (Fin (r + 1))) : AddSubmonoid (Fin (r + 1) → ℤ) where
  carrier := {b | ∑ k, b k = 0 ∧ ∀ k ∉ J, 0 ≤ b k}
  add_mem' {a b} ha hb := ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1, add_zero],
    fun k hk => add_nonneg (ha.2 k hk) (hb.2 k hk)⟩
  zero_mem' := ⟨by simp, fun _ _ => le_refl _⟩
variable {r}
theorem M0_mono {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') {b} (hb : b ∈ M0 r J) : b ∈ M0 r J' :=
  ⟨hb.1, fun k hk => hb.2 k fun h' => hk (h h')⟩
def ek (j k : Fin (r + 1)) : Fin (r + 1) → ℤ := Pi.single k 1 - Pi.single j 1
theorem coordinateExponent_mem {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (k : Fin (r + 1)) : ek j k ∈ M0 r J := by
  refine ⟨by simp [ek, Finset.sum_sub_distrib], fun l hl => ?_⟩
  have : l ≠ j := fun e => hl (e ▸ hj)
  simp only [ek, Pi.sub_apply, Pi.single_apply, this, if_false, sub_zero]
  split_ifs <;> norm_num
def tv (j : Fin (r + 1)) (J' : Finset (Fin (r + 1))) : Fin (r + 1) → ℤ := ∑ k ∈ J', ek j k
theorem transitionExponent_mem {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (J' : Finset (Fin (r + 1))) :
    tv j J' ∈ M0 r J := AddSubmonoid.sum_mem _ fun k _ => coordinateExponent_mem hj k
abbrev mo {J : Finset (Fin (r + 1))} (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) : Multiplicative (M0 r J) :=
  Multiplicative.ofAdd ⟨b, hb⟩
variable (r)
structure MonomialSystem where
  G : Finset (Fin (r + 1)) ⥤ ModuleCat.{u} (Ainf p)
  mon : ∀ J, Multiplicative (M0 r J) →* Module.End (Ainf p) (G.obj J)
  mon_map : ∀ {J J'} (h : J ⊆ J') (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (y : G.obj J),
    G.map (homOfLE h) (mon J (mo b hb) y) = mon J' (mo b (M0_mono h hb)) (G.map (homOfLE h) y)
  kp : ∀ J (y : G.obj J), (p : Ainf p) • y = 0
  kt : ∀ J (y : G.obj J), tm (pb p) • y = 0
  loc : ∀ x : Fl p, nF x < 1 → ∀ {J J'} (h : J ⊆ J') {j} (hj : j ∈ J),
    (∀ y' : G.obj J', ∃ (n : ℕ) (y : G.obj J),
      G.map (homOfLE h) y = tm x • mon J' (mo (n • tv j J') (nsmul_mem (transitionExponent_mem (h hj) J') n)) y') ∧
    ∀ y : G.obj J, G.map (homOfLE h) y = 0 →
      ∃ n : ℕ, tm x • mon J (mo (n • tv j J') (nsmul_mem (transitionExponent_mem hj J') n)) y = 0
variable {p r}
def MonomialSystem.Loc (M : MonomialSystem.{u} p r) (x : Fl p) (j : Fin (r + 1)) : Prop :=
  ∃ (L : IntermediateField ℚ_[p] (Qp p)) (_ : FiniteDimensional ℚ_[p] L)
    (F : Type) (_ : AddCommGroup F) (_ : Module (MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) F),
    Module.Finite (MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) F ∧
    ∃ u : F →+ M.G.obj {j},
      (∀ k y, u ((MvPolynomial.X k : MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) • y) =
        M.mon {j} (mo (ek j k) (coordinateExponent_mem (Finset.mem_singleton_self j) k)) (u y)) ∧
      (∀ (s : IntegerSubring p L) (b : Ainf p) y, PadicHodge.θ p b = s → u ((MvPolynomial.C s : MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) • y) = b • u y) ∧
      (∀ z, tm x • z ∈ Submodule.span (Ainf p) (Set.range u)) ∧
      ∀ (n : ℕ) (y : Fin n → F) (b : Fin n → Ainf p), ∑ i, b i • u (y i) = 0 →
        letI : Module (IntegerSubring p L) F := Module.compHom F (MvPolynomial.C : IntegerSubring p L →+* MvPolynomial (Fin (r + 1)) (IntegerSubring p L))
        ∑ i, y i ⊗ₜ[IntegerSubring p L] PadicHodge.θ p (tm x * b i) = (0 : F ⊗[IntegerSubring p L] PadicComplexIntegers₃ p)
def shM {J : Finset (Fin (r + 1))} {d : ℤ} (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) :
    ProjSpaceCech.Twist.Mon r d J → ProjSpaceCech.Twist.Mon r d J := fun a =>
  ⟨a.1 + b, by have := a.2.1; simp only [Pi.add_apply, Finset.sum_add_distrib, hb.1, add_zero]; exact this,
    fun k hk => by
    rw [ProjSpaceCech.Twist.mem_negSupp] at hk
    by_contra hJ
    have h1 : 0 ≤ a.1 k := not_lt.1 fun h => hJ (a.2.2 ((ProjSpaceCech.Twist.mem_negSupp r).2 h))
    have h2 := hb.2 k hJ
    simp only [Pi.add_apply] at hk; omega⟩
def sh {J : Finset (Fin (r + 1))} (n : ℕ) (d : ℤ) (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) :
    (TwistedMonomialFunctor (p := p) r n d).obj J →ₗ[Ainf p] (TwistedMonomialFunctor (p := p) r n d).obj J :=
  Finsupp.lmapDomain (Fin n → AinfModPTeichmuller p) (Ainf p) (shM (d := d) b hb)
structure MonomialSystem.TwistModPHom (n : ℕ) (d : ℤ) (M : MonomialSystem.{u} p r) where
  φ : ∀ J, (TwistedMonomialFunctor (p := p) r n d).obj J →ₗ[Ainf p] M.G.obj J
  nat : ∀ {J J'} (h : J ⊆ J') e, M.G.map (homOfLE h) (φ J e) = φ J' ((TwistedMonomialFunctor r n d).map (homOfLE h) e)
  mon : ∀ J b (hb : b ∈ M0 r J) e, φ J (sh n d b hb e) = M.mon J (mo b hb) (φ J e)
def MonomialSystem.TwistModPHom.kernelFunctor {n : ℕ} {d : ℤ} {M : MonomialSystem.{u} p r} (φ : M.TwistModPHom n d) :
    Finset (Fin (r + 1)) ⥤ ModuleCat.{0} (Ainf p) where
  obj J := ModuleCat.of (Ainf p) (LinearMap.ker (φ.φ J))
  map {J J'} h := ModuleCat.ofHom (((TwistedMonomialFunctor r n d).map h).hom.restrict fun e he => by
    rw [LinearMap.mem_ker] at he ⊢
    have := φ.nat h.le e
    rw [he, map_zero] at this
    exact this.symm)
  map_id J := by ext1; ext x; exact congrArg (fun g => (ModuleCat.Hom.hom g) x.1) ((TwistedMonomialFunctor r n d).map_id J)
  map_comp h h' := by ext1; ext x; exact congrArg (fun g => (ModuleCat.Hom.hom g) x.1) ((TwistedMonomialFunctor r n d).map_comp h h')
theorem shiftMonomial_add {J : Finset (Fin (r + 1))} {d : ℤ} (b b' : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (hb' : b' ∈ M0 r J) :
    shM (d := d) (b + b') (add_mem hb hb') = shM b hb ∘ shM b' hb' :=
  funext fun a => Subtype.ext (by funext k; simp only [shM, Function.comp_apply, Pi.add_apply]; ring)
theorem shiftMonomial_zero {J : Finset (Fin (r + 1))} {d : ℤ} : shM (d := d) (J := J) 0 (zero_mem _) = id :=
  funext fun a => Subtype.ext (add_zero _)
def shMon (n : ℕ) (d : ℤ) (J : Finset (Fin (r + 1))) :
    Multiplicative (M0 r J) →* Module.End (Ainf p) ((TwistedMonomialFunctor (p := p) r n d).obj J) where
  toFun b := sh n d b.toAdd.1 b.toAdd.2
  map_one' := by
    refine LinearMap.ext fun e => ?_
    change Finsupp.mapDomain (shM 0 _) e = e
    rw [shiftMonomial_zero]; exact Finsupp.mapDomain_id
  map_mul' b b' := by
    refine LinearMap.ext fun e => ?_
    change Finsupp.mapDomain (shM (b.toAdd.1 + b'.toAdd.1) _) e =
      Finsupp.mapDomain (shM _ _) (Finsupp.mapDomain (shM _ _) e)
    rw [shiftMonomial_add _ _ b.toAdd.2 b'.toAdd.2]; exact Finsupp.mapDomain_comp
theorem sh_map {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (n : ℕ) (d : ℤ) (b : Fin (r + 1) → ℤ)
    (hb : b ∈ M0 r J) (e : (TwistedMonomialFunctor (p := p) r n d).obj J) :
    (TwistedMonomialFunctor r n d).map (homOfLE h) (sh n d b hb e) = sh n d b (M0_mono h hb) ((TwistedMonomialFunctor r n d).map (homOfLE h) e) := by
  let e' : ProjSpaceCech.Twist.Mon r d J →₀ (Fin n → AinfModPTeichmuller p) := e
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ e') = Finsupp.mapDomain _ (Finsupp.mapDomain _ e')
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
theorem twistModP_smul_eq_zero (n : ℕ) (d : ℤ) (J : Finset (Fin (r + 1))) (c : Ainf p) (hc : c ∈ Ideal.span {(p : Ainf p), tm (pb p)})
    (e : (TwistedMonomialFunctor (p := p) r n d).obj J) : c • e = 0 := by
  let e' : ProjSpaceCech.Twist.Mon r d J →₀ (Fin n → AinfModPTeichmuller p) := e
  change c • e' = 0
  refine Finsupp.ext fun a => funext fun i => ?_
  change c • (e' a i) = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, (Ideal.Quotient.eq_zero_iff_mem).2 hc, zero_mul]
variable {n : ℕ} {d : ℤ} {M : MonomialSystem.{u} p r}
theorem sh_ker (φ : M.TwistModPHom n d) {J : Finset (Fin (r + 1))} (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J)
    (e : (TwistedMonomialFunctor (p := p) r n d).obj J) (he : e ∈ LinearMap.ker (φ.φ J)) : sh n d b hb e ∈ LinearMap.ker (φ.φ J) := by
  rw [LinearMap.mem_ker] at he ⊢; rw [φ.mon, he, map_zero]
def kerMon (φ : M.TwistModPHom n d) (J : Finset (Fin (r + 1))) :
    Multiplicative (M0 r J) →* Module.End (Ainf p) (φ.kernelFunctor.obj J) where
  toFun b := (sh n d b.toAdd.1 b.toAdd.2).restrict fun e he => sh_ker φ _ _ e he
  map_one' := LinearMap.ext fun e => Subtype.ext (LinearMap.congr_fun ((shMon (p := p) n d J).map_one) e.1)
  map_mul' b b' := LinearMap.ext fun e => Subtype.ext (LinearMap.congr_fun ((shMon (p := p) n d J).map_mul b b') e.1)
def KerLoc (φ : M.TwistModPHom n d) : Prop := ∀ x : Fl p, nF x < 1 → ∀ {J J'} (h : J ⊆ J') {j} (hj : j ∈ J),
    (∀ y' : φ.kernelFunctor.obj J', ∃ (k : ℕ) (y : φ.kernelFunctor.obj J),
      φ.kernelFunctor.map (homOfLE h) y = tm x • kerMon φ J' (mo (k • tv j J') (nsmul_mem (transitionExponent_mem (h hj) J') k)) y') ∧
    ∀ y : φ.kernelFunctor.obj J, φ.kernelFunctor.map (homOfLE h) y = 0 →
      ∃ k : ℕ, tm x • kerMon φ J (mo (k • tv j J') (nsmul_mem (transitionExponent_mem hj J') k)) y = 0
def kernelMonomialSystem (φ : M.TwistModPHom n d) (hL : KerLoc φ) : MonomialSystem.{0} p r where
  G := φ.kernelFunctor
  mon := kerMon φ
  mon_map h b hb y := Subtype.ext (sh_map h n d b hb y.1)
  kp J y := Subtype.ext (twistModP_smul_eq_zero n d J _ (Ideal.subset_span (by simp)) y.1)
  kt J y := Subtype.ext (twistModP_smul_eq_zero n d J _ (Ideal.subset_span (by simp)) y.1)
  loc := hL
def yj (j : Fin (r + 1)) (N : ℕ) : ProjSpaceCech.Twist.Mon r (-(N : ℤ)) {j} :=
  ⟨-(N : ℤ) • Pi.single j 1, by simp [Pi.single_apply, Finset.sum_ite_eq'], fun k hk => by
    rw [ProjSpaceCech.Twist.mem_negSupp] at hk
    rw [Finset.mem_singleton]; by_contra h; simp [h] at hk⟩
end AlmostQuasiCoherent
namespace T
variable (p : ℕ) [Fact p.Prime]
def ChartSystemIsMonomial : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
  (P : FiniteMapToProjectiveSpace f r) (Q : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{u} p P), ∃ M : AlmostQuasiCoherent.MonomialSystem.{u} p r, M.G = Q.G ∧
    ∀ x, nF x < 1 → ∀ j, AlmostQuasiCoherent.Loc (ι := ι) Q x j → M.Loc x j
def Ext : Prop := ∀ (r : ℕ) (M : AlmostQuasiCoherent.MonomialSystem.{u} p r) (x : Fl p), nF x < 1 → ∀ (j : Fin (r + 1)) (g : M.G.obj {j}),
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ φ : M.TwistModPHom 1 (-(N : ℤ)), φ.φ {j} (Finsupp.single (AlmostQuasiCoherent.yj j N) 1) = tm x • g
def KernelAlmostFinite : Prop := T.IntegerRingApproximation p → ∀ (r : ℕ) (M : AlmostQuasiCoherent.MonomialSystem.{u} p r) (n : ℕ) (N : ℤ) (φ : M.TwistModPHom n N),
  ∃ hL : AlmostQuasiCoherent.KerLoc φ, ∃ k : ℕ, ∀ x, nF x < 1 → (∀ j, M.Loc x j) → ∀ j, (AlmostQuasiCoherent.kernelMonomialSystem φ hL).Loc (x ^ (k + 1)) j
def MonomialSystemAlmostFinite : Prop := ∀ (r : ℕ) (M : AlmostQuasiCoherent.MonomialSystem.{u} p r), (∀ x, nF x < 1 → ∀ j, M.Loc x j) →
  ∀ q, IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech M.G).H q)
end T
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge ProjSpaceCech
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] (r n : ℕ) (d : ℤ)
theorem twist_gen (q : ℕ) : ∃ (m : ℕ) (g : Fin m → Twist.cochain (Fin n → AinfModPTeichmuller p) r d q), (∀ k, Twist.d (Fin n → AinfModPTeichmuller p) r d q (g k) = 0) ∧
    ∀ z, Twist.d (Fin n → AinfModPTeichmuller p) r d q z = 0 → ∃ a : Fin m → (Fin n → AinfModPTeichmuller p),
      z - ∑ k, a k • g k ∈ (match q with | 0 => ⊥ | i + 1 => LinearMap.range (Twist.d (Fin n → AinfModPTeichmuller p) r d i) :
        Submodule (Fin n → AinfModPTeichmuller p) (Twist.cochain (Fin n → AinfModPTeichmuller p) r d q)) := by
  have hF := Twist.finite_cohomology (Fin n → AinfModPTeichmuller p) r d q
  cases q with
  | zero =>
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := Fin n → AinfModPTeichmuller p) (M := Twist.H (Fin n → AinfModPTeichmuller p) r d 0)
    let e : Twist.H (Fin n → AinfModPTeichmuller p) r d 0 →ₗ[(Fin n → AinfModPTeichmuller p)] LinearMap.ker (Twist.d (Fin n → AinfModPTeichmuller p) r d 0) := LinearMap.id
    refine ⟨m, fun k => (e (g k)).1, fun k => (e (g k)).2, fun z hz => ?_⟩
    have hm : (show Twist.H (Fin n → AinfModPTeichmuller p) r d 0 from ⟨z, hz⟩) ∈ Submodule.span (Fin n → AinfModPTeichmuller p) (Set.range g) := by
      rw [hg]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Fin n → AinfModPTeichmuller p)).1 hm
    refine ⟨a, ?_⟩
    have := congrArg (fun w => (e w).1) ha
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul] at this
    have hz0 : z - ↑(e ⟨z, hz⟩) = 0 := sub_self z
    rw [this, hz0]; exact Submodule.zero_mem _
  | succ i =>
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := Fin n → AinfModPTeichmuller p) (M := Twist.H (Fin n → AinfModPTeichmuller p) r d (i + 1))
    let Zk := LinearMap.ker (Twist.d (Fin n → AinfModPTeichmuller p) r d (i + 1))
    let Bk := (LinearMap.range (Twist.d (Fin n → AinfModPTeichmuller p) r d i)).comap Zk.subtype
    let e : Twist.H (Fin n → AinfModPTeichmuller p) r d (i + 1) →ₗ[(Fin n → AinfModPTeichmuller p)] Zk ⧸ Bk := LinearMap.id
    choose g' hg' using fun k => Submodule.mkQ_surjective Bk (e (g k))
    refine ⟨m, fun k => (g' k).1, fun k => (g' k).2, fun z hz => ?_⟩
    let w : Twist.H (Fin n → AinfModPTeichmuller p) r d (i + 1) := Bk.mkQ ⟨z, hz⟩
    have hm : w ∈ Submodule.span (Fin n → AinfModPTeichmuller p) (Set.range g) := by
      rw [hg]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Fin n → AinfModPTeichmuller p)).1 hm
    refine ⟨a, ?_⟩
    have h3 : Bk.mkQ (∑ k, a k • g' k) = ∑ k, a k • e (g k) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hg']
    have h4 : ∑ k, a k • e (g k) = e w := by rw [← ha, map_sum]; simp only [map_smul]
    have h5 : Submodule.Quotient.mk (p := Bk) (∑ k, a k • g' k) = Submodule.Quotient.mk ⟨z, hz⟩ := h3.trans h4
    have h6 : Zk.subtype (∑ k, a k • g' k - ⟨z, hz⟩) ∈ LinearMap.range (Twist.d (Fin n → AinfModPTeichmuller p) r d i) :=
      (Submodule.Quotient.eq Bk).1 h5
    rw [map_sub, map_sum] at h6
    simp only [map_smul, Submodule.coe_subtype] at h6
    rw [← neg_mem_iff, neg_sub]; exact h6
theorem Rn_eq (a : (Fin n → AinfModPTeichmuller p)) : a = ∑ l : Fin n, (Ideal.Quotient.mk_surjective (a l)).choose • (Pi.single l 1 : (Fin n → AinfModPTeichmuller p)) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun l _ hl => by rw [Pi.smul_apply, Pi.single_eq_of_ne' hl, smul_zero])
    (fun h => (h (Finset.mem_univ _)).elim), Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]
  exact (Ideal.Quotient.mk_surjective (a i)).choose_spec.symm
theorem cech_twistModP_finite (q : ℕ) : Module.Finite (Ainf p) ((orderedCech (TwistedMonomialFunctor (p := p) r n d)).H q) := by
  classical
  obtain ⟨m, g, hg, hgen⟩ := twist_gen (p := p) r n d q
  have hd : ∀ i (x : (orderedCech (TwistedMonomialFunctor (p := p) r n d)).X i), (orderedCech _).d i x = Twist.d (Fin n → AinfModPTeichmuller p) r d i x :=
    fun i x => cech_d_eq r n d i x
  let G' : Fin m × Fin n → (orderedCech (TwistedMonomialFunctor (p := p) r n d)).Z q := fun kl =>
    ⟨(Pi.single kl.2 (1 : AinfModPTeichmuller p) : (Fin n → AinfModPTeichmuller p)) • g kl.1, by
      change (orderedCech _).d q _ = 0; exact (hd q _).trans (by rw [map_smul, hg, smul_zero]; rfl)⟩
  let f := Fintype.linearCombination (Ainf p) (fun kl => (orderedCech (TwistedMonomialFunctor (p := p) r n d)).cl q (G' kl))
  refine Module.Finite.of_surjective f fun h => ?_
  obtain ⟨z, rfl⟩ := (orderedCech (TwistedMonomialFunctor (p := p) r n d)).cl_surj q h
  obtain ⟨a, ha⟩ := hgen z.1 (by rw [← hd]; exact z.2)
  let c : Fin m × Fin n → Ainf p := fun kl => (Ideal.Quotient.mk_surjective (a kl.1 kl.2)).choose
  refine ⟨c, ?_⟩
  rw [Fintype.linearCombination_apply, eq_comm, ← sub_eq_zero]
  simp only [← map_smul, ← map_sum, ← map_sub]
  rw [Cx.cl_eq_zero]
  have e1 : (((∑ kl, c kl • G' kl : (orderedCech (TwistedMonomialFunctor (p := p) r n d)).Z q) : (orderedCech (TwistedMonomialFunctor (p := p) r n d)).X q) :
      Twist.cochain (Fin n → AinfModPTeichmuller p) r d q) = ∑ k, a k • g k := by
    rw [Submodule.coe_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Rn_eq n (a k), Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.coe_smul, smul_assoc]; rfl
  rw [Submodule.coe_sub, e1]
  cases q with
  | zero => exact ha
  | succ i => obtain ⟨y, hy⟩ := ha; exact ⟨y, (hd i y).trans hy⟩
theorem isAlmostFinitelyGenerated_cechO_ET (q : ℕ) : IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech (TwistedMonomialFunctor (p := p) r n d)).H q) := by
  have := cech_twistModP_finite (p := p) r n d q
  exact fun _ _ => ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top⟩
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PerfectRingCohomology
namespace ProjectiveMonomialSystems
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]

def TransitionZPow (t : ι → ι → A) (j k : ι) (n : ℤ) : A :=
  if 0 ≤ n then t j k ^ n.toNat else t k j ^ (-n).toNat

def yb (t : ι → ι → A) (j : ι) (b : ι → ℤ) : A := ∏ k, TransitionZPow t j k (b k)

structure Coc (t : ι → ι → A) (J : Finset ι) : Prop where
  one : ∀ j ∈ J, t j j = 1
  mul : ∀ j ∈ J, ∀ k ∈ J, ∀ l, t j l = t j k * t k l

variable {t : ι → ι → A} {J : Finset ι} {j k : ι}

theorem Coc.inv (h : Coc t J) (hj : j ∈ J) (hk : k ∈ J) : t j k * t k j = 1 := by
  rw [← h.mul j hj k hk j, h.one j hj]

def Coc.U (h : Coc t J) (hj : j ∈ J) (hk : k ∈ J) : Aˣ := ⟨t j k, t k j, h.inv hj hk, h.inv hk hj⟩

theorem Fp_nat (t : ι → ι → A) (j k : ι) (m : ℕ) : TransitionZPow t j k m = t j k ^ m := by
  simp [TransitionZPow]

theorem Fp_zero (t : ι → ι → A) (j k : ι) : TransitionZPow t j k 0 = 1 := by simp [TransitionZPow]

theorem Fp_neg (t : ι → ι → A) (j k : ι) (m : ℕ) (hm : 0 < m) : TransitionZPow t j k (-(m : ℤ)) = t k j ^ m := by
  have : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
  rw [TransitionZPow, if_neg this]; simp

theorem Fp_unit (h : Coc t J) (hj : j ∈ J) (hk : k ∈ J) (n : ℤ) :
    TransitionZPow t j k n = ((h.U hj hk ^ n : Aˣ) : A) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Fp_nat, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [Fp_neg _ _ _ _ (by omega), zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

theorem Fp_add (h : Coc t J) (hj : j ∈ J) {a b : ℤ} (hk : k ∈ J ∨ (0 ≤ a ∧ 0 ≤ b)) :
    TransitionZPow t j k (a + b) = TransitionZPow t j k a * TransitionZPow t j k b := by
  rcases hk with hk | ⟨ha, hb⟩
  · rw [Fp_unit h hj hk, Fp_unit h hj hk, Fp_unit h hj hk, zpow_add, Units.val_mul]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [← Nat.cast_add, Fp_nat, Fp_nat, Fp_nat, pow_add]

theorem yb_zero_eq_one (t : ι → ι → A) (j : ι) : yb t j 0 = 1 := by
  simp [yb, Fp_zero]

theorem yb_add_eq_mul (h : Coc t J) (hj : j ∈ J) {a b : ι → ℤ} (ha : ∀ k, k ∉ J → 0 ≤ a k)
    (hb : ∀ k, k ∉ J → 0 ≤ b k) : yb t j (a + b) = yb t j a * yb t j b := by
  simp only [yb, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun k _ => Fp_add h hj ?_
  by_cases hk : k ∈ J
  · exact Or.inl hk
  · exact Or.inr ⟨ha k hk, hb k hk⟩

theorem zpow_sum' {G : Type*} [CommGroup G] (U : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ k ∈ s, U ^ f k = U ^ ∑ k ∈ s, f k := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

theorem Fp_chart (h : Coc t J) {j' : ι} (hj : j ∈ J) (hj' : j' ∈ J) {n : ℤ} (hk : k ∈ J ∨ 0 ≤ n) :
    TransitionZPow t j k n = ((h.U hj hj' ^ n : Aˣ) : A) * TransitionZPow t j' k n := by
  rcases hk with hk | hn
  · rw [Fp_unit h hj hk, Fp_unit h hj' hk, ← Units.val_mul, ← mul_zpow]
    congr 2
    exact Units.ext (h.mul j hj j' hj' k)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Fp_nat, Fp_nat, zpow_natCast, Units.val_pow_eq_pow_val, ← mul_pow]
    congr 1
    exact h.mul j hj j' hj' k

theorem yb_eq_yb_of_sum_eq_zero (h : Coc t J) {j' : ι} (hj : j ∈ J) (hj' : j' ∈ J) {b : ι → ℤ} (hs : ∑ k, b k = 0)
    (hb : ∀ k, k ∉ J → 0 ≤ b k) : yb t j b = yb t j' b := by
  have : ∀ k ∈ Finset.univ, TransitionZPow t j k (b k) = ((h.U hj hj' ^ b k : Aˣ) : A) * TransitionZPow t j' k (b k) := fun k _ =>
    Fp_chart h hj hj' (by by_cases hk : k ∈ J; exacts [Or.inl hk, Or.inr (hb k hk)])
  rw [yb, Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← Units.coe_prod, zpow_sum', hs]
  simp [yb]

theorem yb_single_sub_single (h : Coc t J) (hj : j ∈ J) (k : ι) :
    yb t j (Pi.single k 1 - Pi.single j 1) = t j k := by
  by_cases hk : k = j
  · subst hk; simp [yb_zero_eq_one, h.one k hj]
  have hjj : ∀ n, TransitionZPow t j j n = 1 := fun n => by
    rw [TransitionZPow]; split_ifs <;> simp [h.one j hj]
  rw [yb, Finset.prod_eq_single k]
  · simp [Pi.single_apply, Ne.symm hk, hk, TransitionZPow]
  · intro l _ hl
    by_cases hlj : l = j
    · subst hlj; exact hjj _
    · simp [Pi.single_apply, hl, hlj, Fp_zero]
  · simp

theorem map_chartMonomial₂ {t' : ι → ι → B} (f : A →+* B) (h1 : ∀ k, f (t j k) = t' j k)
    (h2 : ∀ k ∈ J, f (t k j) = t' k j) {b : ι → ℤ} (hb : ∀ k, k ∉ J → 0 ≤ b k) :
    f (yb t j b) = yb t' j b := by
  rw [yb, yb, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [TransitionZPow, TransitionZPow]
  split_ifs with hn
  · rw [map_pow, h1]
  · rw [map_pow, h2 k (by_contra fun hk => hn (hb k hk))]

noncomputable def mW (t : ι → ι → A) (J : Finset ι) (b : ι → ℤ) : A :=
  if h : J.Nonempty then yb t h.choose b else 1

theorem degreeZeroMonomial_eq_chartMonomial (h : Coc t J) (hj : j ∈ J) {b : ι → ℤ} (hs : ∑ k, b k = 0) (hb : ∀ k, k ∉ J → 0 ≤ b k) :
    mW t J b = yb t j b := by
  have hn : J.Nonempty := ⟨j, hj⟩
  rw [mW, dif_pos hn]
  exact yb_eq_yb_of_sum_eq_zero h hn.choose_spec hj hs hb

theorem degreeZeroMonomial_zero (t : ι → ι → A) (J : Finset ι) : mW t J 0 = 1 := by
  rw [mW]; split_ifs <;> simp [yb_zero_eq_one]

theorem mW_add_eq_mul (h : Coc t J) {a b : ι → ℤ} (hs : ∑ k, a k = 0) (hs' : ∑ k, b k = 0)
    (ha : ∀ k, k ∉ J → 0 ≤ a k) (hb : ∀ k, k ∉ J → 0 ≤ b k) : mW t J (a + b) = mW t J a * mW t J b := by
  by_cases hn : J.Nonempty
  · simp only [mW, dif_pos hn]
    exact yb_add_eq_mul h hn.choose_spec ha hb
  · simp [mW, dif_neg hn]

end ProjectiveMonomialSystems
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura AlgebraicGeometry
universe u
namespace PerfectRingCohomology
noncomputable section
namespace ProjectiveMonomialSystems
variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} (P : FiniteMapToProjectiveSpace f r)

def tA (J : Finset (Fin (r + 1))) (j k : Fin (r + 1)) : P.W J := if h : j ∈ J then P.coordinateRatio h k else 0

theorem tA_eq_tJ_of_mem {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (h : j ∈ J) (k : Fin (r + 1)) :
    tA P J j k = P.coordinateRatio h k := dif_pos h

theorem transition_functions_cocycle (J : Finset (Fin (r + 1))) : Coc (tA P J) J where
  one j hj := by rw [tA_eq_tJ_of_mem P hj, FiniteMapToProjectiveSpace.coordinateRatio, P.one, map_one]
  mul j hj k hk l := by
    rw [tA_eq_tJ_of_mem P hj, tA_eq_tJ_of_mem P hj, tA_eq_tJ_of_mem P hk]
    exact P.coc j k l (P.ChartIntersection J) (P.UJ_le_U_of_mem hj) (P.UJ_le_U_of_mem hk)

theorem restrict_coordinateRatio {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') {j : Fin (r + 1)} (hj : j ∈ J) (k : Fin (r + 1)) :
    P.ρ h (tA P J j k) = tA P J' j k := by
  rw [tA_eq_tJ_of_mem P hj, tA_eq_tJ_of_mem P (h hj)]
  exact T.res_res f _ _ _

def mH (J : Finset (Fin (r + 1))) : Multiplicative (AlmostQuasiCoherent.M0 r J) →* P.W J where
  toFun b := mW (tA P J) J b.toAdd.1
  map_one' := degreeZeroMonomial_zero _ _
  map_mul' a b := mW_add_eq_mul (transition_functions_cocycle P J) a.toAdd.2.1 b.toAdd.2.1 a.toAdd.2.2 b.toAdd.2.2

theorem mH_mo_eq_mW_tA (J : Finset (Fin (r + 1))) (b) (hb : b ∈ AlmostQuasiCoherent.M0 r J) :
    mH P J (AlmostQuasiCoherent.mo b hb) = mW (tA P J) J b := rfl

theorem M0_empty {b : Fin (r + 1) → ℤ} (hb : b ∈ AlmostQuasiCoherent.M0 r ∅) : b = 0 := by
  have h : ∀ k ∈ Finset.univ, 0 ≤ b k := fun k _ => hb.2 k (Finset.notMem_empty k)
  exact funext fun k => (Finset.sum_eq_zero_iff_of_nonneg h).1 hb.1 k (Finset.mem_univ k)

theorem restrict_monomialHom {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (b) (hb : b ∈ AlmostQuasiCoherent.M0 r J) :
    P.ρ h (mH P J (AlmostQuasiCoherent.mo b hb)) = mH P J' (AlmostQuasiCoherent.mo b (AlmostQuasiCoherent.M0_mono h hb)) := by
  rw [mH_mo_eq_mW_tA, mH_mo_eq_mW_tA]
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · obtain rfl := M0_empty hb
    rw [degreeZeroMonomial_zero, degreeZeroMonomial_zero, map_one]
  · rw [degreeZeroMonomial_eq_chartMonomial (transition_functions_cocycle P J) hj hb.1 hb.2, degreeZeroMonomial_eq_chartMonomial (transition_functions_cocycle P J') (h hj) hb.1 (AlmostQuasiCoherent.M0_mono h hb).2]
    exact map_chartMonomial₂ (P.ρ h).toRingHom (restrict_coordinateRatio P h hj) (fun k hk => restrict_coordinateRatio P h hk j) hb.2

theorem mH_mo_ek_eq_tJ {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (k : Fin (r + 1)) :
    mH P J (AlmostQuasiCoherent.mo (AlmostQuasiCoherent.ek j k) (AlmostQuasiCoherent.coordinateExponent_mem hj k)) = P.coordinateRatio hj k := by
  have hb := AlmostQuasiCoherent.coordinateExponent_mem hj k
  rw [mH_mo_eq_mW_tA, degreeZeroMonomial_eq_chartMonomial (transition_functions_cocycle P J) hj hb.1 hb.2, AlmostQuasiCoherent.ek, yb_single_sub_single (transition_functions_cocycle P J) hj, tA_eq_tJ_of_mem P hj]

theorem mH_mo_tv_eq_prod_tJ {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (J' : Finset (Fin (r + 1))) :
    mH P J (AlmostQuasiCoherent.mo (AlmostQuasiCoherent.tv j J') (AlmostQuasiCoherent.transitionExponent_mem hj J')) = ∏ k ∈ J', P.coordinateRatio hj k := by
  induction J' using Finset.induction with
  | empty =>
    have : AlmostQuasiCoherent.mo (AlmostQuasiCoherent.tv j ∅) (AlmostQuasiCoherent.transitionExponent_mem hj ∅) = 1 := rfl
    rw [this, map_one, Finset.prod_empty]
  | insert a s ha ih =>
    have : AlmostQuasiCoherent.mo (AlmostQuasiCoherent.tv j (insert a s)) (AlmostQuasiCoherent.transitionExponent_mem hj _) =
        AlmostQuasiCoherent.mo (AlmostQuasiCoherent.ek j a) (AlmostQuasiCoherent.coordinateExponent_mem hj a) * AlmostQuasiCoherent.mo (AlmostQuasiCoherent.tv j s) (AlmostQuasiCoherent.transitionExponent_mem hj s) := by
      refine Multiplicative.toAdd.injective (Subtype.ext ?_)
      exact Finset.sum_insert ha
    rw [this, map_mul, mH_mo_ek_eq_tJ, ih, Finset.prod_insert ha]

theorem mH_mo_nsmul_tv_eq_prod_tJ_pow {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (J' : Finset (Fin (r + 1))) (n : ℕ) :
    mH P J (AlmostQuasiCoherent.mo (n • AlmostQuasiCoherent.tv j J') (nsmul_mem (AlmostQuasiCoherent.transitionExponent_mem hj J') n)) = (∏ k ∈ J', P.coordinateRatio hj k) ^ n := by
  have : AlmostQuasiCoherent.mo (n • AlmostQuasiCoherent.tv j J') (nsmul_mem (AlmostQuasiCoherent.transitionExponent_mem hj J') n) = AlmostQuasiCoherent.mo (AlmostQuasiCoherent.tv j J') (AlmostQuasiCoherent.transitionExponent_mem hj J') ^ n := rfl
  rw [this, map_pow, mH_mo_tv_eq_prod_tJ]

variable {p : ℕ} [Fact p.Prime] {P}

def toMonomialSystem (Q : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{u} p P) : AlmostQuasiCoherent.MonomialSystem.{u} p r where
  G := Q.G
  mon J := (Q.act J : P.W J →* Module.End (Ainf p) (Q.G.obj J)).comp (mH P J)
  mon_map {J J'} h b hb y := by
    change Q.G.map (homOfLE h) (Q.act J (mH P J (AlmostQuasiCoherent.mo b hb)) y) =
      Q.act J' (mH P J' (AlmostQuasiCoherent.mo b (AlmostQuasiCoherent.M0_mono h hb))) (Q.G.map (homOfLE h) y)
    rw [Q.act_map, restrict_monomialHom]
  kp := Q.kp
  kt := Q.kt
  loc x hx {J J'} h {j} hj := by
    obtain ⟨h1, h2⟩ := Q.loc x hx h hj
    refine ⟨fun y' => ?_, fun y hy => ?_⟩
    · obtain ⟨n, y, e⟩ := h1 y'
      refine ⟨n, y, e.trans ?_⟩
      change _ = tm x • Q.act J' (mH P J' _) y'
      rw [mH_mo_nsmul_tv_eq_prod_tJ_pow P (h hj), ← map_pow]
      have : P.ρ h (∏ k ∈ J', P.coordinateRatio hj k) = ∏ k ∈ J', P.coordinateRatio (h hj) k := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← tA_eq_tJ_of_mem P hj, ← tA_eq_tJ_of_mem P (h hj)]; exact restrict_coordinateRatio P h hj k
      rw [map_pow, this]
    · obtain ⟨n, e⟩ := h2 y hy
      refine ⟨n, ?_⟩
      change tm x • Q.act J (mH P J _) y = 0
      rw [mH_mo_nsmul_tv_eq_prod_tJ_pow P hj]; exact e

theorem toMonomialSystem_mon (Q : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{u} p P) (J) (b) (hb : b ∈ AlmostQuasiCoherent.M0 r J) (y : Q.G.obj J) :
    (toMonomialSystem Q).mon J (AlmostQuasiCoherent.mo b hb) y = Q.act J (mH P J (AlmostQuasiCoherent.mo b hb)) y := rfl

end ProjectiveMonomialSystems
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura AlgebraicGeometry
open scoped TensorProduct
universe u
set_option linter.style.haveILetI false
namespace PerfectRingCohomology
noncomputable section
namespace ProjectiveMonomialSystems
section fin
variable {R₀ W O σ : Type*} [CommRing R₀] [CommRing W] [CommRing O] [Algebra R₀ W] [Algebra R₀ O]

def phi (s : σ → W) : MvPolynomial σ O →+* W ⊗[R₀] O :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : O →ₐ[R₀] W ⊗[R₀] O).toRingHom
    (fun k => s k ⊗ₜ[R₀] (1 : O))

theorem phi_C (s : σ → W) (a : O) :
    phi (R₀ := R₀) s (MvPolynomial.C a) = (1 : W) ⊗ₜ[R₀] a := by
  simp [phi]

theorem phi_X (s : σ → W) (k : σ) :
    phi (R₀ := R₀) (O := O) s (MvPolynomial.X k) = s k ⊗ₜ[R₀] (1 : O) := by
  simp [phi]

theorem phi_map (s : σ → W) (a : MvPolynomial σ R₀) :
    phi (R₀ := R₀) (O := O) s (MvPolynomial.map (algebraMap R₀ O) a) =
      MvPolynomial.aeval s a ⊗ₜ[R₀] (1 : O) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, phi_C, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, TensorProduct.add_tmul]
  | mul_X a k ha =>
    rw [map_mul, map_mul, ha, MvPolynomial.map_X, phi_X, map_mul, MvPolynomial.aeval_X,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem phi_finite (s : σ → W) (h : (MvPolynomial.aeval (R := R₀) s).toRingHom.Finite) :
    (phi (R₀ := R₀) (O := O) s).Finite := by
  classical
  letI := (MvPolynomial.aeval (R := R₀) s).toRingHom.toAlgebra
  letI := (phi (R₀ := R₀) (O := O) s).toAlgebra
  have h' : Module.Finite (MvPolynomial σ R₀) W := h
  obtain ⟨S, hS⟩ := h'.fg_top
  refine ⟨⟨S.image (fun w => w ⊗ₜ[R₀] (1 : O)), ?_⟩⟩
  have key : ∀ w : W, w ⊗ₜ[R₀] (1 : O) ∈
      Submodule.span (MvPolynomial σ O) (↑(S.image (fun w => w ⊗ₜ[R₀] (1 : O))) : Set (W ⊗[R₀] O)) := by
    intro w
    have hw : w ∈ Submodule.span (MvPolynomial σ R₀) (↑S : Set W) := hS ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
    | smul a x _ hx =>
      have : (a • x) ⊗ₜ[R₀] (1 : O) = (MvPolynomial.map (algebraMap R₀ O) a) • (x ⊗ₜ[R₀] (1 : O)) := by
        change (MvPolynomial.aeval s a * x) ⊗ₜ[R₀] (1 : O) =
          phi (R₀ := R₀) (O := O) s (MvPolynomial.map (algebraMap R₀ O) a) * (x ⊗ₜ[R₀] (1 : O))
        rw [phi_map, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul w o =>
    have : w ⊗ₜ[R₀] o = (MvPolynomial.C o : MvPolynomial σ O) • (w ⊗ₜ[R₀] (1 : O)) := by
      change _ = phi (R₀ := R₀) (O := O) s (MvPolynomial.C o) * (w ⊗ₜ[R₀] (1 : O))
      rw [phi_C, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (key w)
end fin

theorem tens_congr {O F C : Type*} [CommRing O] [AddCommGroup F] [AddCommGroup C] [Module O C]
    (m1 m2 : Module O F) (e : m1 = m2) {n : ℕ} (y : Fin n → F) (c : Fin n → C)
    (h : letI := m1; ∑ i, y i ⊗ₜ[O] c i = (0 : F ⊗[O] C)) :
    letI := m2; ∑ i, y i ⊗ₜ[O] c i = (0 : F ⊗[O] C) := by
  subst e; exact h

variable {R₀ : Type} [CommRing R₀] {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ} {P : FiniteMapToProjectiveSpace f r}

theorem res_surj {U V : X.Opens} (h : V ≤ U) (e : V = U) : Function.Surjective (Sec.res f h) := by
  subst e; exact fun a => ⟨a, T.res_self f h a⟩

theorem coordinateRatio_aeval_finite (P : FiniteMapToProjectiveSpace f r) (j : Fin (r + 1)) :
    (MvPolynomial.aeval (R := R₀) (P.coordinateRatio (Finset.mem_singleton_self j))).toRingHom.Finite := by
  have e : (MvPolynomial.aeval (R := R₀) (P.coordinateRatio (Finset.mem_singleton_self j))).toRingHom =
      (Sec.res f (P.UJ_le_U_of_mem (Finset.mem_singleton_self j))).toRingHom.comp
        (MvPolynomial.aeval (R := R₀) (P.t j)).toRingHom := by
    have := MvPolynomial.comp_aeval (R := R₀) (P.t j) (Sec.res f (P.UJ_le_U_of_mem (Finset.mem_singleton_self j)))
    exact (congrArg AlgHom.toRingHom this).symm
  rw [e]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (res_surj _ (by simp [FiniteMapToProjectiveSpace.ChartIntersection]))) (P.fin j)

variable {p : ℕ} [Fact p.Prime] {ι : R₀ →+* PadicComplexIntegers₃ p}

theorem loc_of (Q : AlmostQuasiCoherent.AlmostQuasiCoherentSystem.{u} p P) (x : Fl p) (j : Fin (r + 1)) (h : AlmostQuasiCoherent.Loc (ι := ι) Q x j) :
    (toMonomialSystem Q).Loc x j := by
  obtain ⟨L, hfd, hL, h⟩ := h
  letI : Algebra R₀ (AlmostQuasiCoherent.IntegerSubring p L) := (ι.codRestrict _ hL).toAlgebra
  obtain ⟨F, iF, iM, hfin, u, hu1, hu2, hu3, hu4⟩ := h
  let φ := phi (R₀ := R₀) (O := AlmostQuasiCoherent.IntegerSubring p L) (P.coordinateRatio (Finset.mem_singleton_self j))
  letI iP : Module (MvPolynomial (Fin (r + 1)) (AlmostQuasiCoherent.IntegerSubring p L)) F := Module.compHom F φ
  refine ⟨L, hfd, F, iF, iP, ?_, u, ?_, ?_, hu3, ?_⟩
  · letI := φ.toAlgebra
    have h1 : Module.Finite (MvPolynomial (Fin (r + 1)) (AlmostQuasiCoherent.IntegerSubring p L)) (P.W {j} ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) :=
      phi_finite _ (coordinateRatio_aeval_finite P j)
    haveI : IsScalarTower (MvPolynomial (Fin (r + 1)) (AlmostQuasiCoherent.IntegerSubring p L)) (P.W {j} ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) F :=
      ⟨fun a b y => by
        change (φ a * b) • y = φ a • (b • y)
        rw [mul_smul]⟩
    exact Module.Finite.trans (P.W {j} ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) F
  · intro k y
    change u (φ (MvPolynomial.X k) • y) =
      Q.act {j} (mH P {j} (AlmostQuasiCoherent.mo (AlmostQuasiCoherent.ek j k) (AlmostQuasiCoherent.coordinateExponent_mem (Finset.mem_singleton_self j) k))) (u y)
    rw [mH_mo_ek_eq_tJ, phi_X]
    exact hu1 _ y
  · intro s b y hb
    change u (φ (MvPolynomial.C s) • y) = _
    rw [phi_C]
    exact hu2 s b y hb
  · intro n y b hb
    refine tens_congr _ _ ?_ y _ (hu4 n y b hb)
    refine Module.ext' _ _ fun s y => ?_
    change (Algebra.TensorProduct.includeRight : AlmostQuasiCoherent.IntegerSubring p L →ₐ[R₀] P.W {j} ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L).toRingHom s • y =
      φ (MvPolynomial.C s) • y
    rw [phi_C]; rfl

end ProjectiveMonomialSystems
namespace T
variable (p : ℕ) [Fact p.Prime]
theorem chart_system_is_monomial : ChartSystemIsMonomial.{u} p := by
  intro R₀ _ ι X f r P Q
  exact ⟨ProjectiveMonomialSystems.toMonomialSystem Q, rfl, fun x _ j h => ProjectiveMonomialSystems.loc_of Q x j h⟩
end T
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge ProjSpaceCech
universe u
namespace PerfectRingCohomology
noncomputable section
namespace SectionExtension
open AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} (M : MonomialSystem.{u} p r)

def rs {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') : M.G.obj J →ₗ[Ainf p] M.G.obj J' :=
  (M.G.map (homOfLE h)).hom
theorem restrict_restrict_monomialSystem {J J' J'' : Finset (Fin (r + 1))} (h : J ⊆ J') (h' : J' ⊆ J'') (y : M.G.obj J) :
    rs M h' (rs M h y) = rs M (h.trans h') y := by
  have e : M.G.map (homOfLE (h.trans h')) = M.G.map (homOfLE h) ≫ M.G.map (homOfLE h') := by
    rw [← M.G.map_comp]; exact congrArg _ (Subsingleton.elim _ _)
  simp only [rs, e]; rfl
theorem restrict_self_monomialSystem {J : Finset (Fin (r + 1))} (h : J ⊆ J) (y : M.G.obj J) : rs M h y = y := by
  have e : M.G.map (homOfLE h) = 𝟙 _ := by
    rw [← M.G.map_id]; exact congrArg _ (Subsingleton.elim _ _)
  simp only [rs, e]; rfl
def mn (J : Finset (Fin (r + 1))) (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) : M.G.obj J →ₗ[Ainf p] M.G.obj J :=
  M.mon J (mo b hb)
theorem monomialAction_add {J : Finset (Fin (r + 1))} {b b' c : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J) (hb' : b' ∈ M0 r J)
    (hc : c ∈ M0 r J) (h : c = b + b') (y : M.G.obj J) : mn M J c hc y = mn M J b hb (mn M J b' hb' y) := by
  subst h
  have e : (mo (b + b') hc : Multiplicative (M0 r J)) = mo b hb * mo b' hb' := rfl
  simp only [mn, e, map_mul]; rfl
theorem monomialAction_zero {J : Finset (Fin (r + 1))} {b : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J) (h : b = 0) (y : M.G.obj J) :
    mn M J b hb y = y := by
  subst h
  have e : (mo 0 hb : Multiplicative (M0 r J)) = 1 := rfl
  simp only [mn, e, map_one]; rfl
theorem rs_mn_eq_mn_rs {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (y : M.G.obj J) :
    rs M h (mn M J b hb y) = mn M J' b (M0_mono h hb) (rs M h y) := M.mon_map h b hb y

variable {N : ℕ}
theorem ex_mem {J : Finset (Fin (r + 1))} (a : Twist.Mon r (-(N : ℤ)) J) {k : Fin (r + 1)} (hk : k ∈ J) :
    a.1 + N • (Pi.single k 1 : Fin (r + 1) → ℤ) ∈ M0 r J := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := a.2.1
    simp [Finset.sum_add_distrib, this, Pi.single_apply]
  · have h1 : 0 ≤ a.1 i := not_lt.1 fun h => hi (a.2.2 ((Twist.mem_negSupp r).2 h))
    have h2 : i ≠ k := fun e => hi (e ▸ hk)
    simp [h2, h1]
theorem mon_ne (hN : 0 < N) {J : Finset (Fin (r + 1))} (a : Twist.Mon r (-(N : ℤ)) J) : ∃ k, k ∈ J := by
  by_contra h
  push Not at h
  have h1 : 0 ≤ ∑ i, a.1 i :=
    Finset.sum_nonneg fun i _ => not_lt.1 fun hi => h i (a.2.2 ((Twist.mem_negSupp r).2 hi))
  rw [a.2.1] at h1
  omega
def Coc (N : ℕ) (s : ∀ k, M.G.obj {k}) : Prop := ∀ (J : Finset (Fin (r + 1))) (k l : Fin (r + 1)) (hk : k ∈ J)
  (hl : l ∈ J), rs M (Finset.singleton_subset_iff.2 hl) (s l) =
    mn M J (N • ek l k) (nsmul_mem (coordinateExponent_mem hl k) N) (rs M (Finset.singleton_subset_iff.2 hk) (s k))
variable {M}
theorem val_aux {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J : Finset (Fin (r + 1))} (a : Twist.Mon r (-(N : ℤ)) J)
    {k l : Fin (r + 1)} (hk : k ∈ J) (hl : l ∈ J) :
    mn M J _ (ex_mem a hl) (rs M (Finset.singleton_subset_iff.2 hl) (s l)) =
      mn M J _ (ex_mem a hk) (rs M (Finset.singleton_subset_iff.2 hk) (s k)) := by
  rw [hs J k l hk hl]
  refine (monomialAction_add M _ _ _ ?_ _).symm
  simp only [ek]; module
variable (M)
def val (hN : 0 < N) (s : ∀ k, M.G.obj {k}) {J : Finset (Fin (r + 1))} (a : Twist.Mon r (-(N : ℤ)) J) : M.G.obj J :=
  mn M J _ (ex_mem a (mon_ne hN a).choose_spec)
    (rs M (Finset.singleton_subset_iff.2 (mon_ne hN a).choose_spec) (s (mon_ne hN a).choose))
variable {M}
theorem val_eq (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J : Finset (Fin (r + 1))}
    (a : Twist.Mon r (-(N : ℤ)) J) {k : Fin (r + 1)} (hk : k ∈ J) :
    val M hN s a = mn M J _ (ex_mem a hk) (rs M (Finset.singleton_subset_iff.2 hk) (s k)) :=
  val_aux hs a hk (mon_ne hN a).choose_spec
theorem val_map (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J J' : Finset (Fin (r + 1))} (h : J ⊆ J')
    (a : Twist.Mon r (-(N : ℤ)) J) : rs M h (val M hN s a) = val M hN s (Twist.Mon.incl r _ h a) := by
  obtain ⟨k, hk⟩ := mon_ne hN a
  rw [val_eq hN hs a hk, val_eq hN hs _ (h hk), rs_mn_eq_mn_rs, restrict_restrict_monomialSystem]
  rfl
theorem val_sh (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J : Finset (Fin (r + 1))}
    (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (a : Twist.Mon r (-(N : ℤ)) J) :
    val M hN s (shM b hb a) = mn M J b hb (val M hN s a) := by
  obtain ⟨k, hk⟩ := mon_ne hN a
  rw [val_eq hN hs a hk, val_eq hN hs _ hk]
  refine monomialAction_add M _ _ _ ?_ _
  simp only [shM]; abel

def cf {A : Type*} [AddCommGroup A] [Module (Ainf p) A] (hp : ∀ y : A, (p : Ainf p) • y = 0)
    (ht : ∀ y : A, tm (pb p) • y = 0) (v : A) : (Fin 1 → AinfModPTeichmuller p) →ₗ[Ainf p] A :=
  (Submodule.liftQ (Ideal.span {(p : Ainf p), tm (pb p)}) (LinearMap.toSpanSingleton (Ainf p) A v) (by
    refine (Ideal.span_le (I := LinearMap.ker (LinearMap.toSpanSingleton (Ainf p) A v))).2 ?_
    rintro c (rfl | rfl)
    · exact hp v
    · exact ht v)) ∘ₗ LinearMap.proj 0
theorem coeffSmul_mk {A : Type*} [AddCommGroup A] [Module (Ainf p) A] (hp : ∀ y : A, (p : Ainf p) • y = 0)
    (ht : ∀ y : A, tm (pb p) • y = 0) (v : A) (c : Fin 1 → AinfModPTeichmuller p) (c' : Ainf p)
    (h : c 0 = Ideal.Quotient.mk _ c') : cf hp ht v c = c' • v := by
  simp only [cf, LinearMap.comp_apply, LinearMap.proj_apply, h]
  exact (Submodule.liftQ_apply _ _ _).trans (LinearMap.toSpanSingleton_apply _ _ _ _)
theorem linearMap_cf_eq_cf_map {A B : Type*} [AddCommGroup A] [Module (Ainf p) A] [AddCommGroup B] [Module (Ainf p) B]
    (hp : ∀ y : A, (p : Ainf p) • y = 0) (ht : ∀ y : A, tm (pb p) • y = 0)
    (hp' : ∀ y : B, (p : Ainf p) • y = 0) (ht' : ∀ y : B, tm (pb p) • y = 0)
    (f : A →ₗ[Ainf p] B) (v : A) (c : Fin 1 → AinfModPTeichmuller p) : f (cf hp ht v c) = cf hp' ht' (f v) c := by
  obtain ⟨c', h⟩ := Ideal.Quotient.mk_surjective (c 0)
  rw [coeffSmul_mk _ _ _ c c' h.symm, coeffSmul_mk _ _ _ c c' h.symm, map_smul]
variable (M)
def phi (hN : 0 < N) (s : ∀ k, M.G.obj {k}) (J : Finset (Fin (r + 1))) :
    Twist.Sec (Fin 1 → AinfModPTeichmuller p) r (-(N : ℤ)) J →ₗ[Ainf p] M.G.obj J :=
  Finsupp.lsum ℕ fun a => cf (M.kp J) (M.kt J) (val M hN s a)
variable {M}
theorem phi_single (hN : 0 < N) (s : ∀ k, M.G.obj {k}) (J : Finset (Fin (r + 1))) (a : Twist.Mon r (-(N : ℤ)) J)
    (c : Fin 1 → AinfModPTeichmuller p) : phi M hN s J (Finsupp.single a c) = cf (M.kp J) (M.kt J) (val M hN s a) c := by
  simp [phi]
theorem phi_nat (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J J' : Finset (Fin (r + 1))} (h : J ⊆ J')
    (e : Twist.Sec (Fin 1 → AinfModPTeichmuller p) r (-(N : ℤ)) J) :
    rs M h (phi M hN s J e) = phi M hN s J' (Finsupp.mapDomain (Twist.Mon.incl r _ h) e) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, Finsupp.mapDomain_add, map_add]
  | single a c =>
    rw [Finsupp.mapDomain_single, phi_single, phi_single, ← val_map hN hs h]
    exact linearMap_cf_eq_cf_map _ _ _ _ _ _ _
theorem phi_sh (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) {J : Finset (Fin (r + 1))}
    (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (e : Twist.Sec (Fin 1 → AinfModPTeichmuller p) r (-(N : ℤ)) J) :
    phi M hN s J (Finsupp.mapDomain (shM b hb) e) = mn M J b hb (phi M hN s J e) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single a c =>
    rw [Finsupp.mapDomain_single, phi_single, phi_single, val_sh hN hs]
    exact (linearMap_cf_eq_cf_map _ _ _ _ _ _ _).symm
def hom (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) : M.TwistModPHom 1 (-(N : ℤ)) where
  φ J := phi M hN s J
  nat h e := phi_nat hN hs h e
  mon _ b hb e := phi_sh hN hs b hb e
theorem hom_single_generator (hN : 0 < N) {s : ∀ k, M.G.obj {k}} (hs : Coc M N s) (k : Fin (r + 1)) :
    (hom hN hs).φ {k} (Finsupp.single (yj k N) 1) = s k := by
  refine (phi_single hN s {k} (yj k N) 1).trans ?_
  rw [coeffSmul_mk _ _ _ _ 1 (by simp), one_smul, val_eq hN hs _ (Finset.mem_singleton_self k), restrict_self_monomialSystem, monomialAction_zero]
  simp [yj]
end SectionExtension
end
end PerfectRingCohomology
end
section

open PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace FiniteLevelApproximation
variable {p : ℕ} [Fact p.Prime]

theorem mem_intermediateIntegers_iff {L : IntermediateField ℚ_[p] (Qp p)} {x : PadicComplexIntegers₃ p} :
    x ∈ AlmostQuasiCoherent.IntegerSubring p L ↔ ∃ y ∈ L, (x : ℂ_[p]) = ((y : Qp p) : ℂ_[p]) := Iff.rfl

def toIntegerSubring₂ (L : IntermediateField ℚ_[p] (Qp p)) : OE L →+* AlmostQuasiCoherent.IntegerSubring p L where
  toFun y := ⟨⟨((y : Qp p) : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact y.2.2)⟩,
    (y : Qp p), y.2.1, rfl⟩
  map_one' := Subtype.ext (Subtype.ext (by push_cast; rfl))
  map_mul' a b := Subtype.ext (Subtype.ext (by push_cast; rfl))
  map_zero' := Subtype.ext (Subtype.ext (by push_cast; rfl))
  map_add' a b := Subtype.ext (Subtype.ext (by push_cast; rfl))

theorem toOL_bijective (L : IntermediateField ℚ_[p] (Qp p)) : Function.Bijective (toIntegerSubring₂ L) := by
  constructor
  · intro a b h
    have h1 : (((a : Qp p)) : ℂ_[p]) = ((b : Qp p) : ℂ_[p]) := congrArg (fun z : AlmostQuasiCoherent.IntegerSubring p L => ((z : PadicComplexIntegers₃ p) : ℂ_[p])) h
    exact Subtype.ext (UniformSpace.Completion.coe_injective _ h1)
  · rintro ⟨x, y, hy, e⟩
    have h1 : ‖y‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends, ← e]; exact nOC x
    exact ⟨⟨y, hy, h1⟩, Subtype.ext (Subtype.ext e.symm)⟩

theorem noeth (L : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] L] :
    IsNoetherianRing (AlmostQuasiCoherent.IntegerSubring p L) :=
  haveI : IsNoetherianRing (OE L) := IsNoetherianRing.of_finite ℤ_[p] (OE L)
  isNoetherianRing_of_ringEquiv (OE L) (RingEquiv.ofBijective (toIntegerSubring₂ L) (toOL_bijective L))

instance (L : IntermediateField ℚ_[p] (Qp p)) : ValuationRing (AlmostQuasiCoherent.IntegerSubring p L) := by
  refine (ValuationRing.iff_dvd_total (R := AlmostQuasiCoherent.IntegerSubring p L)).2 ⟨?_⟩
  have key : ∀ a b : AlmostQuasiCoherent.IntegerSubring p L, ‖((a : PadicComplexIntegers₃ p) : ℂ_[p])‖ ≤ ‖((b : PadicComplexIntegers₃ p) : ℂ_[p])‖ → b ∣ a ∨ a ∣ b := by
    intro a b h
    by_cases hb : b = 0
    · subst hb; exact Or.inr (dvd_zero a)
    obtain ⟨u, hu, ea⟩ := a.2
    obtain ⟨v, hv, eb⟩ := b.2
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hb (Subtype.ext (Subtype.ext (by simpa using eb)))
    rw [ea, eb, PadicComplex.norm_extends, PadicComplex.norm_extends] at h
    have hw : ‖u / v‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 hv0)]; exact h
    refine Or.inl ⟨toIntegerSubring₂ L ⟨u / v, div_mem hu hv, hw⟩, Subtype.ext (Subtype.ext ?_)⟩
    change ((a : PadicComplexIntegers₃ p) : ℂ_[p]) = ((b : PadicComplexIntegers₃ p) : ℂ_[p]) * ((u / v : Qp p) : ℂ_[p])
    rw [ea, eb, ← UniformSpace.Completion.coe_mul, mul_div_cancel₀ _ hv0]
  intro a b
  rcases le_total ‖((a : PadicComplexIntegers₃ p) : ℂ_[p])‖ ‖((b : PadicComplexIntegers₃ p) : ℂ_[p])‖ with h | h
  · exact (key a b h).symm
  · exact key b a h

theorem flat (L : IntermediateField ℚ_[p] (Qp p)) : Module.Flat (AlmostQuasiCoherent.IntegerSubring p L) (PadicComplexIntegers₃ p) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  refine ⟨fun r hr x y h => ?_⟩
  have hr0 : (r : PadicComplexIntegers₃ p) ≠ 0 := fun h0 => hr.ne_zero (Subtype.ext h0)
  exact mul_left_cancel₀ hr0 h

theorem approx (o : PadicComplexIntegers₃ p) : ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧
    ∃ y ∈ AlmostQuasiCoherent.IntegerSubring p L, o - y ∈ Ideal.span {(p : PadicComplexIntegers₃ p)} := by
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_norm_sub_lt (o : ℂ_[p]) (norm_p_padicComplex_pos (p := p))
  have hb1 : ‖(b : ℂ_[p])‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (o : ℂ_[p]) ((b : ℂ_[p]) - o)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h.trans (max_le (nOC o) (hb.le.trans norm_p_lt.le))
  let L := IntermediateField.adjoin ℚ_[p] {b}
  have hL : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  refine ⟨L, hL, ⟨(b : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 hb1⟩,
    ⟨b, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩, Ideal.mem_span_singleton.2 ?_⟩
  have hp0 : (p : ℂ_[p]) ≠ 0 := norm_pos_iff.1 norm_p_padicComplex_pos
  refine ⟨⟨((o : ℂ_[p]) - b) / p, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, div_le_one norm_p_padicComplex_pos]; exact hb.le
  · push_cast
    exact (mul_div_cancel₀ _ hp0).symm

theorem almost_finiteness_aux_statement : T.IntegerRingApproximation p :=
  ⟨fun L _ => noeth L, fun L _ => flat L, approx⟩

end FiniteLevelApproximation
end
end PerfectRingCohomology
end

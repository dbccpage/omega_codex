import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.MeasureUniqueness
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc algHom)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open Kron (IsTest IsDist)
open MC (𝕆 Ints)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] [NeZero N]
  {Λ Λ' A A' ι : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CommRing A] [Algebra Λ A]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [CommRing A'] [Algebra Λ' A'] {φ₀ : Λ →+* Λ'} [IsLocalHom φ₀] {φ : A →+* A'}
  [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ'] [Algebra (Witt p) Λ']
  {τ : 𝔰.Twist Λ A} {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} {Y : Set (Mat K N N)}

theorem isPre_map (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x)) (witt : ∀ w : Witt p, φ₀ (algebraMap _ _ w) = algebraMap _ _ w)
    {τ' : 𝔰.Twist Λ' A'} (e : ∀ v u, φ (τ.ψ (𝔰.X.inc v u)) = τ'.ψ (𝔰.X.inc v u)) (h : τ.IsPre c) {c'} (h' : τ'.IsPre c') (r)
    (t : IsTest (dom p 𝔰.j K N) Y) : φ (c r Y) = c' r Y :=
  ext_box 𝔰 (m := fun Y => φ (c r Y)) ((h.dist r trivial).map φ.toAddMonoidHom) (h'.dist r trivial) t fun Y U a b =>
    familySum_unique (familySum_congr (familySum_map comm (h.box r Y U a b)) fun α => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, comm, witt, map_prod]
      exact congrArg _ (Finset.prod_congr rfl fun v _ => map_boundaryMeasure (F v) 𝔰.s (χ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom)
        (χ' := τ'.ψ.comp (𝔰.X.inc v).toMonoidHom) comm witt (τ.unit v) (τ'.unit v) (e v) (b v) _)) (h'.box r Y U a b)

theorem exists_steps {X : Type} [TopologicalSpace X] {f : X → A} (h : IsSch .univ f) : ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set X) (a : ι → A),
    (∀ i, IsTest .univ (U i)) ∧ ∀ x, f x = ∑ i, if x ∈ U i then a i else 0 := by
  refine ⟨h.finite.toFinset.erase 0, inferInstance, fun a => f ⁻¹' {a.1}, Subtype.val, fun a => h.fibre (Finset.ne_of_mem_erase a.2), fun x => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [Finset.sum_coe_sort _ fun a => if f x = a then a else 0]
  simp

theorem integ_steps {X : Type} [TopologicalSpace X] [T2Space X] {O : Set X} {m : Set X → A} (d : IsDist O m) [Fintype ι] {U : ι → Set X} (a : ι → A)
    (t : ∀ i, IsTest O (U i)) {f : X → A} (e : ∀ x, f x = ∑ i, if x ∈ U i then a i else 0) : integ m f = ∑ i, a i * m (U i) := by
  rw [funext e, integ_sum d fun i _ => .ite (t i) _]
  exact Finset.sum_congr rfl fun i _ => (integ_ite d.empty _ _).trans (mul_comm _ _)

theorem isPre_integ_pur_sum_prod (h : τ.IsPre c) (r) (t : IsTest (dom p 𝔰.j K N) Y) {f : ∀ v, GL (Fin N) (𝒦 v) → A} (hf : ∀ v, IsSch .univ (f v)) :
    FSum Λ (fun α => algebraMap _ Λ (𝔰.J N r Y α) • ∏ v, integ (bm (F v) 𝔰.s (τ.𝔟 v) (τ.ψ.comp (𝔰.X.inc v).toMonoidHom) (poleAt v α)) (f v))
      (integ (c r) (sliceTimesWildFunctions 𝔰 Y f)) := by
  choose ι _ U a u e using fun v => exists_steps (hf v)
  rw [integ_steps (h.dist r trivial) (fun i : ∀ v, ι v => ∏ v, a v (i v)) fun i => isTest_box 𝔰 t fun v => u v (i v)]
  · refine familySum_congr (familySum_finset_sum (fun i : ∀ v, ι v => familySum_mul_left (h.box r Y _ t fun v => u v (i v)) (∏ v, a v (i v))) _) fun α => ?_
    simp only [fun v => integ_steps (isDist_boundaryMeasure (F v) 𝔰.s (χ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom) (τ.unit v) (poleAt v α)) (a v) (u v) (e v),
      Fintype.prod_sum, Finset.smul_sum, mul_smul_comm, Finset.prod_mul_distrib]
    rfl
  · intro y
    obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
    · by_cases m : sl p y ∈ Y <;> simp [pur_mk_eq_ite_prod, mk_box, m, e, Fintype.prod_sum, Fintype.prod_ite_zero]
    · simp [pur_eq_zero_of_not_isUnit 𝔰 n, box_not 𝔰 n]

theorem ringHom_comp_pur (φ : A →+* A') (f : ∀ v, GL (Fin N) (𝒦 v) → A) : φ ∘ sliceTimesWildFunctions 𝔰 Y f = sliceTimesWildFunctions 𝔰 Y fun v => φ ∘ f v := by
  funext y
  obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
  · simp [pur_mk_eq_ite_prod, apply_ite φ]
  · simp [pur_eq_zero_of_not_isUnit 𝔰 n]

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation

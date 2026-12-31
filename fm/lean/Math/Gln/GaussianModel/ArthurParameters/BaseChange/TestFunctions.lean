import Gln.GaussianModel.ArthurParameters.BaseChange.Convolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology DoubleCoset
open scoped InnerProductSpace CompactlySupported Pointwise ENNReal NNReal

theorem commute_proj {Γ H : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : Γ →* H ≃ₗᵢ[ℂ] H} {I : Subgroup Γ}
    {B : H →L[ℂ] H} (c : ∀ k ∈ I, Commute (op π k) B) : Commute (proj π I) B := ContinuousLinearMap.ext fun x => by
  have c (k m y) : π k (B y) = B (π k y) := congr($(c k m) y)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun k m => (c k m _).trans (congrArg B (proj_mem π I x k m))) fun y m =>
    ((congrArg (⟪·, y⟫_ℂ) (B.map_sub _ _).symm).trans (B.adjoint_inner_right ..).symm).trans (Submodule.starProjection_inner_eq_zero x _ fun k h => ?_)
  refine ext_inner_right ℂ fun z => ?_
  rw [inner_rep, B.adjoint_inner_left, ← c _ (inv_mem h), ← inner_rep, m k h, B.adjoint_inner_left]

variable (A R : Type) {H : Type} [Group A] [TopologicalSpace A] [Group R] [TopologicalSpace R]

structure Level where
  real : A →* R
  inc : R →* A
  continuous_real : Continuous real
  continuous_inc : Continuous inc
  real_inc (r) : real (inc r) = r
  commute {g} : real g = 1 → ∀ r, Commute g (inc r)
  L : Subgroup A
  isOpen : IsOpen (L : Set A)
  inc_mem (r) : inc r ∈ L
  isCompact : IsCompact ((L ⊓ real.ker : Subgroup A) : Set A)

attribute [fun_prop] Level.continuous_real Level.continuous_inc
attribute [simp] Level.real_inc

namespace Level
variable {A R} (S : Level A R)

def K : Subgroup A := S.L ⊓ S.real.ker

instance : CompactSpace S.K := isCompact_iff_compactSpace.1 S.isCompact

theorem split {g} (m : g ∈ S.L) : ∃ k ∈ S.K, ∃ r, k * S.inc r = g :=
  ⟨g * (S.inc (S.real g))⁻¹, ⟨S.L.mul_mem m (inv_mem (S.inc_mem _)), by simp⟩, _, inv_mul_cancel_right ..⟩

variable {S} in
theorem real_eq_one {k} (m : k ∈ S.K) : S.real k = 1 := m.2

def cell (a : A) : Set A := doubleCoset a S.L S.L
def index (a : A) : ℕ := (ConjAct.toConjAct a • S.L).relIndex S.L

theorem mul_mem_cell {a g l} (m : l ∈ S.L) : l * g ∈ S.cell a ↔ g ∈ S.cell a := by
  have {g l} (m : l ∈ S.L) (h : g ∈ S.cell a) : l * g ∈ S.cell a :=
    let ⟨_, p, _, q, e⟩ := mem_doubleCoset.1 h; mem_doubleCoset.2 ⟨_, mul_mem m p, _, q, by simp [e, mul_assoc]⟩
  exact ⟨fun h => by simpa using this (inv_mem m) h, this m⟩

@[simp] theorem cell_one : S.cell 1 = S.L := by simp [cell, doubleCoset]
@[simp] theorem index_one : S.index 1 = 1 := by simp [index]

theorem mem_product {a g Z} (e : S.real a = 1) (m : g ∈ S.cell a) (h : S.real g ∈ Z) : g ∈ S.inc '' Z * (S.K * {a} * S.K) := by
  obtain ⟨_, p, _, q, rfl⟩ := mem_doubleCoset.1 m
  obtain ⟨⟨k, hk, r, rfl⟩, l, hl, s, rfl⟩ := And.intro (S.split p) (S.split q)
  refine ⟨_, ⟨_, h, rfl⟩, _, Set.mul_mem_mul (Set.mul_mem_mul hk rfl) hl, ?_⟩
  simp [real_eq_one hk, real_eq_one hl, e, mul_assoc, (S.commute hl.2 s).eq, (S.commute e s).left_comm, (S.commute hk.2 _).left_comm]

variable [IsTopologicalGroup A] [IsTopologicalGroup R] [T2Space A]

theorem isClopen_cell (a) : IsClopen (S.cell a) := by
  have : IsLocallyConstant (· ∈ S.cell a) := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually_mem (S.isOpen.mem_nhds S.L.one_mem)).mono fun h m => by simpa using S.mul_mem_cell (g := g) m
  simpa using this.isClopen_fiber True

theorem isCompact_preimage {Z} (k : IsCompact Z) : IsCompact (S.real ⁻¹' Z ∩ S.L) := by
  convert (k.image S.continuous_inc).mul S.isCompact
  refine subset_antisymm (fun g m => by simpa [K, -Subgroup.coe_inf] using S.mem_product (Z := Z) (map_one _) (by simpa using m.2) m.1) ?_
  rintro _ ⟨_, ⟨r, m, rfl⟩, k, h, rfl⟩
  exact ⟨by simpa [real_eq_one h], mul_mem (S.inc_mem r) h.1⟩

instance (a : A) : Finite (S.L ⧸ (ConjAct.toConjAct a • S.L).subgroupOf S.L) := by
  have := QuotientGroup.discreteTopology (N := (ConjAct.toConjAct a • S.L).subgroupOf S.L) (by
    convert S.isOpen.preimage (f := fun g : S.L => a⁻¹ * g * a) (by fun_prop)
    ext; simp [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def])
  have : CompactSpace (S.K : Set A) := inferInstanceAs (CompactSpace S.K)
  refine Set.finite_univ_iff.1 ((isCompact_range (QuotientGroup.continuous_mk.comp (continuous_inclusion (s := (S.K : Set A)) (t := S.L) fun _ m => m.1))).finite_of_discrete.subset
    (QuotientGroup.forall_mk.2 fun g _ => ?_))
  obtain ⟨k, m, r, e⟩ := S.split g.2
  refine ⟨⟨k, m⟩, QuotientGroup.eq.2 ⟨S.inc ((S.real a)⁻¹ * r * S.real a), S.inc_mem _, ?_⟩⟩
  change a * _ * a⁻¹ = k⁻¹ * g
  simpa [← e, mul_assoc] using (S.commute (g := a * (S.inc (S.real a))⁻¹) (by simp) r).mul_inv_cancel

theorem index_ne_zero (a) : S.index a ≠ 0 := Subgroup.index_ne_zero_of_finite

theorem exists_cosets (a) : ∃ k : Fin (S.index a) → A, (∀ q, k q ∈ S.K) ∧ ∀ g ∈ S.cell a, ∃! q, (k q * a)⁻¹ * g ∈ S.L := by
  let ε := Finite.equivFin (S.L ⧸ (ConjAct.toConjAct a • S.L).subgroupOf S.L)
  choose k m r e using fun q => S.split (ε.symm q).out.2
  refine ⟨k, m, fun g h => ?_⟩
  obtain ⟨x, p, y, q, rfl⟩ := mem_doubleCoset.1 h
  refine (existsUnique_congr fun i => ?_).1 (ε.symm.bijective.existsUnique (QuotientGroup.mk ⟨x, p⟩))
  rw [← (ε.symm i).out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← S.L.mul_mem_cancel_right q,
    ← S.L.mul_mem_cancel_left (S.inc_mem ((S.real a)⁻¹ * r i * S.real a))]
  have := (S.commute (g := S.inc (S.real a) * a⁻¹) (by simp) (r i)⁻¹).left_comm
  simp only [mul_assoc, map_inv] at this
  simp [ConjAct.smul_def, ← e, mul_assoc, this]

variable [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A] [SecondCountableTopology A] (ν : Measure A) [ν.IsHaarMeasure]
  [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]

def push : Measure R := (ν.restrict S.L).map S.real

theorem push_apply {s} (m : MeasurableSet s) : S.push ν s = ν (S.real ⁻¹' s ∩ S.L) := by
  rw [push, Measure.map_apply S.continuous_real.measurable m, Measure.restrict_apply' S.isOpen.measurableSet]

instance : (S.push ν).IsHaarMeasure where
  lt_top_of_isCompact _ k := S.push_apply ν k.measurableSet ▸ (S.isCompact_preimage k).measure_lt_top
  open_pos _ o := fun ⟨r, m⟩ => S.push_apply ν o.measurableSet ▸ ((o.preimage S.continuous_real).inter S.isOpen).measure_ne_zero ν ⟨S.inc r, by simpa, S.inc_mem r⟩
  map_mul_left_eq_self r := Measure.ext fun s m => by
    rw [Measure.map_apply (by fun_prop) m, push_apply _ _ m, push_apply _ _ (m.preimage (by fun_prop)), eq_comm, ← measure_preimage_mul ν (S.inc r)]
    congr 1; ext; simp [S.L.mul_mem_cancel_left (S.inc_mem r)]

instance [ν.IsMulRightInvariant] : (S.push ν).IsMulRightInvariant := ⟨fun r => Measure.ext fun s m => by
  rw [Measure.map_apply (by fun_prop) m, push_apply _ _ m, push_apply _ _ (m.preimage (by fun_prop)), eq_comm, ← measure_preimage_mul_right ν (S.inc r)]
  congr 1; ext; simp [S.L.mul_mem_cancel_right (S.inc_mem r)]⟩

variable (ρ : Measure R) [ρ.IsHaarMeasure]

def scale : ℝ≥0 := ρ.haarScalarFactor (S.push ν)

theorem scale_push : S.scale ν ρ • (ν.restrict S.L).map S.real = ρ := (ρ.isMulLeftInvariant_eq_smul (S.push ν)).symm

theorem lintegral_cosets [ν.IsMulRightInvariant] {J : Type} [Countable J] (g : J → A) (inj : ∀ i j, g i * (g j)⁻¹ ∈ S.L → i = j) {F : A → ℝ≥0∞} (m : Measurable F)
    (inv : ∀ k ∈ S.K, ∀ x, F (k * x) = F x) (cover : ∀ x, F x ≠ 0 → ∃ j, x * (g j)⁻¹ ∈ S.L) :
    S.scale ν ρ * ∫⁻ x, F x ∂ν = ∑' j, ∫⁻ r, F (S.inc r * g j) ∂ρ := by
  rw [← setLIntegral_eq_of_support_subset (s := ⋃ j, (· * (g j)⁻¹) ⁻¹' S.L) fun x ne => Set.mem_iUnion.2 (cover x ne),
    lintegral_iUnion (fun _ => S.isOpen.measurableSet.preimage (by fun_prop)) fun i j ne => Set.disjoint_left.2 fun x p q =>
      ne (inj i j (by simpa [mul_assoc] using S.L.mul_mem (inv_mem p) q)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  conv_rhs => rw [← S.scale_push ν ρ]
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop),
    ← (measurePreserving_mul_right ν (g j)).setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight _)]
  simp only [Set.preimage_preimage, mul_inv_cancel_right]
  refine congrArg _ (setLIntegral_congr_fun S.isOpen.measurableSet fun x h => ?_)
  obtain ⟨k, m, r, rfl⟩ := S.split h
  simp [mul_assoc, inv k m, real_eq_one m]

def test (a : A) (ψ : C_c(R, ℝ)) : C_c(A, ℝ) where
  toFun := (S.cell a).indicator fun g => S.scale ν ρ * ψ (S.real g)
  continuous_toFun := (S.isClopen_cell a).continuous_indicator (by fun_prop)
  hasCompactSupport' := by
    refine .of_support_subset_isCompact ((S.isCompact.mul (isCompact_singleton (x := a))).mul
      (S.isCompact_preimage (IsCompact.smul (S.real a)⁻¹ ψ.hasCompactSupport))) fun g ne => ?_
    obtain ⟨m, ne⟩ := Set.indicator_apply_ne_zero.1 ne
    obtain ⟨k, mem, h⟩ := S.exists_cosets a
    obtain ⟨q, h, -⟩ := h g m
    exact ⟨_, Set.mul_mem_mul (mem q) rfl, _, ⟨⟨_, subset_tsupport ψ (right_ne_zero_of_mul ne), by simp [real_eq_one (mem q)]⟩, h⟩, mul_inv_cancel_left ..⟩

theorem test_apply (a ψ g) : S.test ν ρ a ψ g = (S.cell a).indicator (fun g => S.scale ν ρ * ψ (S.real g)) g := rfl

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →* H ≃ₗᵢ[ℂ] H) [IsCont π] (ψ : C_c(R, ℝ))

instance : IsCont (π.comp S.inc) := .comp π S.continuous_inc

theorem commute_op {g} (e : S.real g = 1) : Commute (op π g) (conv (π.comp S.inc) ρ ψ) := commute_conv _ _ _ fun r x => congr($((S.commute e r).map π) x)

def smooth : H →L[ℂ] H := conv (π.comp S.inc) ρ ψ * proj π S.K

theorem smooth_eq : S.smooth ρ π ψ = proj π S.K * conv (π.comp S.inc) ρ ψ := (commute_proj (I := S.K) fun _ m => S.commute_op ρ π ψ m.2).symm

open Classical in
theorem conv_test_one [ν.IsMulRightInvariant] : conv π ν (S.test ν ρ 1 ψ) = S.smooth ρ π ψ := ContinuousLinearMap.ext fun x => by
  have inv (k) (m : k ∈ S.K) (x) : conv π ν (S.test ν ρ 1 ψ) (π k x) = conv π ν (S.test ν ρ 1 ψ) x := by
    rw [eq_comm, conv_apply, ← integral_mul_right_eq_self _ k]
    simp [conv_apply, test_apply, Set.indicator_apply, S.L.mul_mem_cancel_right m.1, real_eq_one m]
  trans conv π ν (S.test ν ρ 1 ψ) (proj π S.K x)
  · generalize conv π ν _ = B at inv
    refine ext_inner_left ℂ fun y => ?_
    rw [← B.adjoint_inner_left, ← B.adjoint_inner_left, ← inner_proj, proj_eq_self.2 fun k m => ext_inner_right ℂ fun z => ?_]
    rw [inner_rep, B.adjoint_inner_left, inv _ (inv_mem m), B.adjoint_inner_left]
  change ∫ g, _ ∂ν = ∫ r, ψ r • π (S.inc r) (proj π S.K x) ∂ρ
  conv_rhs => rw [← S.scale_push ν ρ]
  rw [integral_smul_nnreal_measure, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), NNReal.smul_def, ← integral_smul,
    ← integral_indicator S.isOpen.measurableSet]
  congr with g
  by_cases m : g ∈ S.L <;> simp [test_apply, m]
  obtain ⟨k, h, r, rfl⟩ := S.split m
  simp [(S.commute h.2 r).eq, real_eq_one h, proj_mem π S.K x k h, mul_smul]

open Classical in
theorem conv_test [ν.IsMulRightInvariant] {a} (e : S.real a = 1) : conv π ν (S.test ν ρ a ψ) = (S.index a : ℂ) • (proj π S.K * op π a * S.smooth ρ π ψ) := by
  ext x
  obtain ⟨k, m, cover⟩ := S.exists_cosets a
  have sum (g) : S.test ν ρ a ψ g = ∑ q, S.test ν ρ 1 ψ ((k q * a)⁻¹ * g) := by
    simp only [test_apply, cell_one, Set.indicator_apply, map_mul, map_inv, e, real_eq_one (m _), inv_one, one_mul]
    split_ifs with h
    · obtain ⟨q, h, only⟩ := cover g h
      exact ((Fintype.sum_eq_single q fun p ne => ite_eq_right (mt (only p) ne)).trans (ite_eq_left h)).symm
    exact (Finset.sum_eq_zero fun q _ => ite_eq_right fun l => h (mem_doubleCoset.2 ⟨_, (m q).1, _, l, by group⟩)).symm
  have : conv π ν (S.test ν ρ a ψ) x = ∑ q, π (k q * a) (conv π ν (S.test ν ρ 1 ψ) x) := by
    simp only [rep_conv]
    simp only [conv_apply, sum, Finset.sum_smul]
    exact integral_finsetSum _ fun q _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) ((S.test ν ρ 1 ψ).2.comp_homeomorph (.mulLeft _)).smul_right
  rw [← proj_eq_self (π := π) (I := S.K) (x := conv π ν _ x) |>.2 fun l h => ?_, this, conv_test_one]
  · simp [proj_rep (m _), Nat.cast_smul_eq_nsmul]
  rw [rep_conv]
  simp [conv_apply, test_apply, Set.indicator_apply, S.mul_mem_cell (inv_mem h.1), real_eq_one h]

end Level
end ArthurParameters.Change

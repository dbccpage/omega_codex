import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f f' f₀ : (J → ℂ) → ℂ} {a x y z : J → ℂ}

variable (L) in
def tor : AddSubgroup (J → ℂ) := ⟨⟨⟨tors L, add_mem_tors⟩, mem_tors (zero_mem _)⟩, neg_mem_tors⟩

variable (L) in
def two : AddSubgroup (J → ℂ) where
  carrier := {x | ∃ e : ℕ, 2 ^ e • x ∈ L}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨e, h⟩ => ⟨e, by rw [smul_neg]; exact neg_mem h⟩
  add_mem' := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e' + e, by
    rw [pow_add, smul_add, mul_smul, mul_comm, mul_smul]; exact add_mem (nsmul_mem h _) (nsmul_mem h' _)⟩

theorem two_le : two L ≤ tor L := fun _ ⟨e, h⟩ => ⟨2 ^ e, by positivity, h⟩
theorem le_two (h : a ∈ L) : a ∈ two L := ⟨0, by simpa⟩
theorem le_tor (h : a ∈ L) : a ∈ tor L := mem_tors h

theorem tor_div (hx : x ∈ tor L) {n : ℕ} (hn : n ≠ 0) : ∃ y ∈ tor L, n • y = x := by
  have e : n • (n : ℂ)⁻¹ • x = x := by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (by simpa)]
  obtain ⟨m, hm, h⟩ := hx
  exact ⟨_, ⟨m * n, by positivity, by rwa [mul_smul, e]⟩, e⟩

theorem two_div (hx : x ∈ two L) (e : ℕ) : ∃ y ∈ two L, 2 ^ e • y = x := by
  obtain ⟨y, -, rfl⟩ := tor_div (two_le hx) (pow_ne_zero e two_ne_zero)
  obtain ⟨m, h⟩ := hx
  exact ⟨y, ⟨m + e, by rwa [pow_add, mul_smul]⟩, rfl⟩

theorem finite_image (h : IsLat L) {A : Type} (u : (J → ℂ) → A) (hu : ∀ x ∈ tor L, ∀ a ∈ L, u (x + a) = u x) {n : ℕ} (hn : n ≠ 0) :
    (u '' {x | n • x ∈ L}).Finite := by
  obtain ⟨r, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h.fg
  refine ((finite_Icc (0 : Fin r → ℤ) fun _ => n).image fun c => u ((n : ℂ)⁻¹ • ∑ i, c i • b i)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  refine ⟨fun i => c i % n, ⟨fun i => Int.emod_nonneg _ (by omega), fun i => (Int.emod_lt_of_pos _ (by omega)).le⟩, ?_⟩
  rw [← hu x ⟨n, hn, hx⟩ _ ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun i => -(c i / n), rfl⟩)]
  refine congrArg u ?_
  rw [inv_smul_eq_iff₀ (by simpa), Nat.cast_smul_eq_nsmul, smul_add, ← e, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.emod_def]; module

def nv (H : Matrix J J ℂ) : ((J → ℂ) → ℂ) →ₗ[ℂ] (J → ℂ) → ℂ :=
  ⟨⟨normalisedValue H, fun _ _ => funext fun _ => normalizedValue_add_apply⟩, fun c _ => funext fun _ => normalisedValue_smul c⟩

@[simp] theorem normalisedValueMap_apply : nv H f = normalisedValue H f := rfl

theorem normalisedValueMap_injective (H : Matrix J J ℂ) : Function.Injective (nv H) := fun _ _ e =>
  funext fun z => mul_left_cancel₀ (Complex.exp_ne_zero _) (congrFun e z)

theorem normalizedValue_eq_zero_iff_apply : normalisedValue H f x = 0 ↔ f x = 0 := by simp [normalisedValue]

variable (L H) in
def N : Submodule ℂ ((J → ℂ) → ℂ) := (theta L H).map (nv H)

theorem N_mul : f ∈ N L H → f' ∈ N L H' → f * f' ∈ N L (H + H') := by
  rintro ⟨a, h, rfl⟩ ⟨b, h', rfl⟩; exact ⟨_, mul_mem_theta h h', funext fun _ => normalisedValue_mul⟩

theorem N_pow (h : f ∈ N L H) (m : ℕ) : f ^ m ∈ N L (m • H) := by
  obtain ⟨a, h, rfl⟩ := h; exact ⟨_, pow_mem_theta h m, funext fun _ => normalisedValue_pow m⟩

theorem N_comp (h : f ∈ N L H) (A : Matrix J J ℂ) (hA : ∀ a ∈ L, A *ᵥ a ∈ L) : (fun z => f (A *ᵥ z)) ∈ N L (pullbackHermitianForm A H) := by
  obtain ⟨a, h, rfl⟩ := h; exact ⟨_, comp_mem_theta h A hA, funext (normalizedValue_comp_mulVec A)⟩

theorem N_neg (h : f ∈ N L H) : (fun z => f (-z)) ∈ N L H := by
  classical simpa [pullbackHermitianForm, neg_mulVec] using N_comp h (-1) (by simp [neg_mulVec])

theorem N_period (h : IsPol L H) (hf : f ∈ N L H) (ha : a ∈ L) (x) : f x = phase H x a * f (x + a) := by
  obtain ⟨θ, m, rfl⟩ := hf; rw [normalisedValueMap_apply, ← normalizedValue_shift h.pos.1, m.2 a ha]

theorem N_ratio (h : IsPol L H) (hf : f ∈ N L H) (hf' : f' ∈ N L H) (ha : x - y ∈ L) : f x / f' x = f y / f' y := by
  rw [N_period h hf ha y, N_period h hf' ha y, add_sub_cancel, phase, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem N_left (hf : f ∈ N L H) (hf' : f' ∈ N L H) (y) : (fun x => f (x + y) * f' (x - y)) ∈ N L (2 • H) := by
  obtain ⟨θ, m, rfl⟩ := hf; obtain ⟨θ', m', rfl⟩ := hf'
  refine ⟨Complex.exp (-(π * herm H y y)) • fun x => θ (x + y) * θ' (x - y), Submodule.smul_mem _ _ ⟨fun z => ?_, fun a ha => ?_⟩, ?_⟩
  · exact ((m.1 _).comp (f := (· + y)) (by fun_prop)).mul ((m'.1 _).comp (f := (· - y)) (by fun_prop))
  · ext z
    rw [← congrFun (m.2 a ha) (z + y), ← congrFun (m'.2 a ha) (z - y)]
    simp only [shift_apply, herm_nsmul, sub_eq_add_neg, herm_add_left, herm_neg_left, add_right_comm z a]
    rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
  · ext z
    simp only [normalisedValueMap_apply, normalisedValue, Pi.smul_apply, smul_eq_mul, herm_nsmul, sub_eq_add_neg, herm_add_left, herm_neg_left, herm_add_right,
      herm_neg_right]
    rw [mul_mul_mul_comm, ← mul_assoc (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

theorem N_right (hf : f ∈ N L H) (hf' : f' ∈ N L H) (x) : (fun y => f (x + y) * f' (x - y)) ∈ N L (2 • H) := by
  simpa only [neg_sub, add_comm x] using N_left hf (N_neg hf') x

theorem N_basis (h : IsPol L H) : ∃ (r : ℕ) (x : Fin r → J → ℂ) (b : Fin r → (J → ℂ) → ℂ),
    (∀ i, x i ∈ two L) ∧ (∀ i, b i ∈ N L H) ∧ ∀ f ∈ N L H, ∀ z, f z = ∑ i, f (x i) * b i z := by
  obtain ⟨r, x, b, m, -, e⟩ := h.tensor
  refine ⟨r, x, fun i => nv H (b i), fun i => (m i).1, fun i => ⟨_, (m i).2, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩ z
  conv_lhs => rw [e θ hθ]
  simp only [map_sum, map_smul, Finset.sum_apply]; rfl

theorem N_ne (h : IsPol L H) (z) : ∃ f ∈ N L H, f z ≠ 0 :=
  let ⟨θ, m, e⟩ := h.exists_ne_zero z; ⟨_, ⟨θ, m, rfl⟩, mt normalizedValue_eq_zero_iff_apply.1 e⟩

theorem N_generic (h : IsPol L H) : ∃ f ∈ N L H, ∀ z ∈ tor L, f z ≠ 0 := by
  obtain ⟨r, x, b, -, m, e⟩ := N_basis h
  have := h.lat.discrete
  have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have k (z) : ∀ᵐ c : Fin r → ℂ, ∑ i, c i * b i z ≠ 0 := by
    refine MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.Measure.addHaar_submodule _
      ((LinearMap.ker (Fintype.linearCombination ℂ (b · z))).restrictScalars ℝ) fun t => ?_)
    obtain ⟨f, hf, n⟩ := N_ne h z
    exact n ((e f hf z).trans (Submodule.eq_top_iff'.1 t fun i => f (x i)))
  obtain ⟨c, hc⟩ := (MeasureTheory.ae_all_iff.2 fun a : ℕ × L => k ((a.1 : ℂ)⁻¹ • a.2.1)).exists
  refine ⟨∑ i, c i • b i, sum_mem fun i _ => Submodule.smul_mem _ _ (m i), fun z ⟨n, hn, hz⟩ => ?_⟩
  have := hc (n, ⟨_, hz⟩); dsimp only at this
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by simpa)] at this; simpa

end ArtinSoluble.Z.K.Good

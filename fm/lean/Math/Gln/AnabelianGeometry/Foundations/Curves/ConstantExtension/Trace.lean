import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.DeepCommutantLattices
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K}

theorem constantExtension_finite_base (hX : X.IsValidConstantExtension) : Finite ka := by
  have := hX.1
  exact Finite.of_injective _ (algebraMap ka X.kb).injective

theorem two_le_card_constantField (hX : X.IsValidConstantExtension) : 2 ≤ Nat.card ka := by
  have := constantExtension_finite_base hX
  exact Finite.one_lt_card

theorem one_le_extensionDegree (hX : X.IsValidConstantExtension) : 1 ≤ X.n := by
  have := hX.1
  rw [← hX.2.2.2.1]; exact Module.finrank_pos

theorem card_constants_eq_card_pow (hX : X.IsValidConstantExtension) : Nat.card X.kb = Nat.card ka ^ X.n := by
  have := hX.1
  rw [← hX.2.2.2.1, Module.natCard_eq_pow_finrank (K := ka)]

theorem const_pow_card_pow_degree_eq_self (hX : X.IsValidConstantExtension) (c : X.kb) : c ^ Nat.card ka ^ X.n = c := by
  have := hX.1
  have := Fintype.ofFinite X.kb
  rw [← card_constants_eq_card_pow hX, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem exists_dual_powerSum_coefficients (hX : X.IsValidConstantExtension) : ∃ (s : Finset X.kb) (e : X.kb → X.kb), ∀ j < X.n,
    ∑ d ∈ s, e d * d ^ Nat.card ka ^ j = if j = 0 then 1 else 0 := by
  have := hX.1
  have := Fintype.ofFinite X.kb
  have hq := two_le_card_constantField hX
  refine ⟨Finset.univ.map ⟨Units.val, Units.val_injective⟩, fun d => -d⁻¹, fun j hj => ?_⟩
  have h1 : 1 ≤ Nat.card ka ^ j := Nat.one_le_pow _ _ (by omega)
  have : ∀ d : X.kbˣ, -(d : X.kb)⁻¹ * d ^ Nat.card ka ^ j = -(d : X.kb) ^ (Nat.card ka ^ j - 1) := fun d => by
    rw [pow_sub₀ _ d.ne_zero h1]; ring
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, this, Finset.sum_neg_distrib]
  rw [FiniteField.sum_pow_units, ← Nat.card_eq_fintype_card, card_constants_eq_card_pow hX]
  by_cases h : j = 0
  · simp [h]
  · have h2 : Nat.card ka ^ j < Nat.card ka ^ X.n := Nat.pow_lt_pow_right (by omega) hj
    have h3 : 1 < Nat.card ka ^ j := Nat.one_lt_pow h (by omega)
    rw [if_neg h, if_neg (fun h => by have := Nat.le_of_dvd (by omega) h; omega), neg_zero]

section
variable {M : Type} [AddCommGroup M] [Module X.kb M] (ps : M →+ M)

theorem iterate_smul_of_frobenius_semilinear (h : ∀ (c : X.kb) v, ps (c • v) = c ^ Nat.card ka • ps v) (j : ℕ) (c : X.kb) (v : M) :
    ps^[j] (c • v) = c ^ Nat.card ka ^ j • ps^[j] v := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, ← pow_mul, pow_succ]

theorem mem_of_sum_iterate_smul_mem (hX : X.IsValidConstantExtension) (h : ∀ (c : X.kb) v, ps (c • v) = c ^ Nat.card ka • ps v) (W : Submodule X.kb M) (v : M)
    (hW : ∀ d : X.kb, ∑ j ∈ Finset.range X.n, ps^[j] (d • v) ∈ W) : v ∈ W := by
  obtain ⟨s, e, he⟩ := exists_dual_powerSum_coefficients hX
  have : v = ∑ d ∈ s, e d • ∑ j ∈ Finset.range X.n, ps^[j] (d • v) := by
    simp only [Finset.smul_sum, iterate_smul_of_frobenius_semilinear ps h, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · rw [← Finset.sum_smul, he 0 (one_le_extensionDegree hX)]; simp
    · intro j hj h0; rw [← Finset.sum_smul, he j (Finset.mem_range.1 hj), if_neg h0, zero_smul]
    · intro h; exact absurd (Finset.mem_range.2 (one_le_extensionDegree hX)) h
  rw [this]
  exact W.sum_mem fun d _ => W.smul_mem _ (hW d)

omit [Module X.kb M] in
theorem map_sum_iterate_of_periodic (n : ℕ) (v : M) (h : ps^[n] v = v) :
    ps (∑ j ∈ Finset.range n, ps^[j] v) = ∑ j ∈ Finset.range n, ps^[j] v := by
  have h1 := Finset.sum_range_succ (fun j => ps^[j] v) n
  rw [Finset.sum_range_succ', h] at h1
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h1
  rw [map_sum]; exact add_right_cancel h1
end

theorem theta_smul₂ (hX : X.IsValidConstantExtension) (c : X.kb) (a : X.L) : X.θ (c • a) = c ^ Nat.card ka • X.θ a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hX.2.2.2.2.2.1, map_pow]

theorem theta_pow_smul (hX : X.IsValidConstantExtension) (j : ℕ) (c : X.kb) (a : X.L) : (X.θ ^ j) (c • a) = c ^ Nat.card ka ^ j • (X.θ ^ j) a := by
  rw [AlgEquiv.coe_pow]
  exact iterate_smul_of_frobenius_semilinear (X.θ : X.L →+ X.L) (theta_smul₂ hX) j c a

theorem mem_span_range_algebraMap (hX : X.IsValidConstantExtension) (a : X.L) : a ∈ Submodule.span X.kb (Set.range (algebraMap K X.L)) := by
  have h : a ∈ Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) := by rw [hX.2.2.2.2.2.2]; trivial
  have e : Submodule.span X.kb (Set.range (algebraMap K X.L)) = (Algebra.adjoin X.kb (Set.range (algebraMap K X.L))).toSubmodule := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg _ (congrArg SetLike.coe (Submonoid.closure_eq (MonoidHom.mrange (algebraMap K X.L)))).symm
  rw [e]
  show a ∈ Algebra.adjoin X.kb _
  induction h using Algebra.adjoin_induction with
  | mem a h => obtain ⟨c, rfl⟩ := h; exact Subalgebra.algebraMap_mem _ _
  | algebraMap c => exact Algebra.subset_adjoin ⟨c, rfl⟩
  | add a b _ _ h h' => exact add_mem h h'
  | mul a b _ _ h h' => exact mul_mem h h'

theorem frobenius_pow_degree_eq_one (hX : X.IsValidConstantExtension) : X.θ ^ X.n = 1 := by
  ext a
  induction mem_span_range_algebraMap hX a using Submodule.span_induction with
  | mem a h => obtain ⟨c, rfl⟩ := h; simp only [AlgEquiv.commutes]
  | zero => simp only [map_zero]
  | add a b _ _ h h' => simp only [map_add, h, h']
  | smul c a _ h => rw [theta_pow_smul hX, h, const_pow_card_pow_degree_eq_self hX]; rfl

theorem orderOf_frobenius_eq_degree (hX : X.IsValidConstantExtension) : orderOf X.θ = X.n := by
  refine (orderOf_eq_iff (one_le_extensionDegree hX)).2 ⟨frobenius_pow_degree_eq_one hX, fun j hj h0 h => ?_⟩
  obtain ⟨s, e, he⟩ := exists_dual_powerSum_coefficients hX
  have : ∀ d : X.kb, d ^ Nat.card ka ^ j = d := fun d => (algebraMap X.kb X.L).injective (by
    have := theta_pow_smul hX j d 1
    rw [h] at this
    simpa [Algebra.smul_def] using this.symm)
  have h1 := he j hj
  have h2 := he 0 (one_le_extensionDegree hX)
  simp only [this, if_neg h0.ne'] at h1
  simp [h1] at h2

def ConstantExtensionTrace (X : Ce ka K) : X.L →+ X.L where
  toFun a := ∑ j ∈ Finset.range X.n, (X.θ ^ j) a
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' a b := by simp only [map_add, Finset.sum_add_distrib]

theorem constantExtensionTrace_eq_sum (a : X.L) : ConstantExtensionTrace X a = ∑ j ∈ Finset.range X.n, (X.θ ^ j) a := rfl

theorem constantExtensionTrace_smul_algebraMap (hX : X.IsValidConstantExtension) (c : X.kb) (y : K) :
    ConstantExtensionTrace X (c • algebraMap K X.L y) = algebraMap K X.L (Algebra.trace ka X.kb c • y) := by
  have := hX.1
  have := constantExtension_finite_base hX
  simp only [constantExtensionTrace_eq_sum, theta_pow_smul hX, AlgEquiv.commutes]
  rw [← Finset.sum_smul, ← hX.2.2.2.1, ← FiniteField.algebraMap_trace_eq_sum_pow, Algebra.smul_def, Algebra.smul_def,
    hX.2.2.2.2.1, map_mul]

theorem trace_smul_mem_range_algebraMap (hX : X.IsValidConstantExtension) (a : X.L) (c : X.kb) : ConstantExtensionTrace X (c • a) ∈ (algebraMap K X.L).range := by
  induction mem_span_range_algebraMap hX a using Submodule.span_induction generalizing c with
  | mem a h => obtain ⟨y, rfl⟩ := h; exact ⟨_, (constantExtensionTrace_smul_algebraMap hX c y).symm⟩
  | zero => simp only [smul_zero, map_zero, zero_mem]
  | add a b _ _ h h' => rw [smul_add, map_add]; exact add_mem (h c) (h' c)
  | smul c' a _ h => rw [smul_smul]; exact h _

theorem mem_of_constantExtensionTrace_smul_mem (hX : X.IsValidConstantExtension) (W : Submodule X.kb X.L) (v : X.L) (hW : ∀ d : X.kb, ConstantExtensionTrace X (d • v) ∈ W) : v ∈ W :=
  mem_of_sum_iterate_smul_mem (X.θ : X.L →+ X.L) hX (theta_smul₂ hX) W v fun d => by
    have := hW d
    simp only [constantExtensionTrace_eq_sum, AlgEquiv.coe_pow] at this
    exact this

theorem mem_range_of_frobenius_fixed₂ (hX : X.IsValidConstantExtension) (a : X.L) (h : X.θ a = a) : a ∈ (algebraMap K X.L).range := by
  obtain ⟨c, hc⟩ := exists_trace_eq_one_constantField hX
  have := trace_smul_mem_range_algebraMap hX a c
  have h2 : ∀ j, (X.θ ^ j) a = a := fun j => by rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed h j
  simp only [constantExtensionTrace_eq_sum, theta_pow_smul hX, h2] at this
  rwa [← Finset.sum_smul, hc, one_smul] at this

theorem eq_zero_of_trace_mul_eq_zero₂ (hX : X.IsValidConstantExtension) (c : X.kb) (h : ∀ d, Algebra.trace ka X.kb (d * c) = 0) : c = 0 := by
  have := hX.1
  have := constantExtension_finite_base hX
  by_contra h0
  obtain ⟨e, he⟩ := Algebra.trace_surjective ka X.kb 1
  have := h (e * c⁻¹)
  rw [inv_mul_cancel_right₀ h0, he] at this
  exact one_ne_zero this

theorem constantExtensionTrace_smul_sum (hX : X.IsValidConstantExtension) {I : Type} (s : Finset I) (c : I → X.kb) (b : I → K) (d : X.kb) :
    ConstantExtensionTrace X (d • ∑ i ∈ s, c i • algebraMap K X.L (b i)) = algebraMap K X.L (∑ i ∈ s, Algebra.trace ka X.kb (d * c i) • b i) := by
  simp only [Finset.smul_sum, map_sum, smul_smul, constantExtensionTrace_smul_algebraMap hX]

theorem linearIndependent_algebraMap_constant_extension (hX : X.IsValidConstantExtension) (I : Type) (b : I → K) (h : LinearIndependent ka b) :
    LinearIndependent X.kb fun i => algebraMap K X.L (b i) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  refine eq_zero_of_trace_mul_eq_zero₂ hX _ fun d => h s (fun i => Algebra.trace ka X.kb (d * c i)) ((algebraMap K X.L).injective ?_) i hi
  rw [← constantExtensionTrace_smul_sum hX, hc, smul_zero, map_zero, map_zero]

theorem trivial_extension_ok (hX : X.IsValidConstantExtension) : (one ka K).IsValidConstantExtension := by
  have := constantExtension_finite_base hX
  have := Fintype.ofFinite ka
  refine ⟨constantExtension_finite_base hX, hX.2.1, hX.2.1, Module.finrank_self ka, fun c => rfl, fun c => ?_, ?_⟩
  · show algebraMap ka K c = algebraMap ka K c ^ _
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · exact eq_top_iff.2 fun a _ => Subalgebra.algebraMap_mem (R := K) (A := K) _ a
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

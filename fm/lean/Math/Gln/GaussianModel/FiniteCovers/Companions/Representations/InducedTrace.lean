import Gln.GaussianModel.FiniteCovers.Companions.Representations.WeilNumbers
import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Positions
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Characters

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
open GaussianFoundations GaussianFoundations.SlidingFunctions Filter Topology Polynomial
open Systems hiding translates
open Packets (cofiniteFrobeniusFilter eventually_frobs periodic)
open Join (size WeilAt)
open scoped ComplexConjugate

variable {Z : Flow} (R : Rep Z) {z : Z} {E : Subfield ℂ} {α : ℂ}

scoped instance : R.H.1.FiniteIndex := have := Automorphic.Curve.finite_cosets (H := R.H.1) R.H.isOpen; R.H.1.finiteIndex_of_finite_quotient

def character : Z → ℂ := char (Packets.matrices (H := R.H.1) R.ρ)

def doubled (z : Z) : ℂ := induce R.H.1 ⊤ (character R) z + conj (induce R.H.1 ⊤ (character R) z)

def realTrace (z : Z) : ℝ := size R.a z * (doubled R z).re

theorem isChar_character : IsChar R.H.1 (character R) := isChar_char _

theorem isChar_doubled : IsChar ⊤ (doubled R) := have c := (isChar_character R).induce le_top; c.add (c.map conj)

theorem tr_eq (z) : R.tr z = size R.a z * character R z := by
  by_cases m : z ∈ R.H
  · rw [Join.tr_of_mem R m, character, char_of_mem _ m]; rfl
  · rw [Join.tr_of_notMem R m, (isChar_character R).eq_zero m, mul_zero]

theorem character_bounded : character R ∈ Packets.bounded Z := by
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, R.d, fun z => ?_⟩ <;> by_cases m : z ∈ R.H
  · exact (R.H.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, m⟩)).1
      (R.ρ.continuous.subtype_val.matrix_trace.congr fun g => (char_coe (H := R.H.1) (fun g => (R.ρ g).1) g).symm).continuousAt
  · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset (R.H.isClosed.compl_mem_nhds m) fun _ => char_of_notMem _)
  · rw [character, char_of_mem _ m]
    exact (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (R.ρ _).2 i i).trans (by simp)
  · simp [(isChar_character R).eq_zero m]

theorem doubled_bounded : doubled R ∈ Packets.bounded Z :=
  have b : induce R.H.1 ⊤ (character R) ∈ Packets.bounded Z := sum_mem fun _ _ => Packets.bounded_translate (character_bounded R) _ _
  add_mem b ⟨b.1.star, by simpa using b.2⟩

theorem periodic_of_isChar {H : Subgroup Z} [H.FiniteIndex] {φ} (c : IsChar H φ) (b : φ ∈ Packets.bounded Z) : φ ∈ periodic Z :=
  ⟨b, (Characters.finrank_translates c le_top (relIndex_ne_zero H ⊤)).1⟩

theorem doubled_periodic : doubled R ∈ periodic Z := periodic_of_isChar (isChar_doubled R) (doubled_bounded R)

theorem restrict_periodic : unit R.H.1 * doubled R ∈ periodic Z := by
  obtain ⟨cont, C, le⟩ := doubled_bounded R
  refine periodic_of_isChar ((isChar_doubled R).restrict le_top) ⟨(R.H.isClopen.continuous_indicator continuous_one).mul cont, C, fun z => .trans ?_ (le z)⟩
  by_cases m : z ∈ R.H.1 <;> simp [m]

theorem mem_pieces_restrict [Products Z] {ψ} (m : ψ ∈ pieces R.H.1 (character R)) : ψ ∈ pieces R.H.1 (unit R.H.1 * doubled R) := by
  have c := (isChar_character R).induce le_top
  rw [show doubled R = induce R.H.1 ⊤ (character R) + fun z => conj (induce R.H.1 ⊤ (character R) z) from rfl, mul_add,
    (c.restrict le_top).pieces_add ((c.map conj).restrict le_top), (isChar_character R).pieces_bind (H' := R.H.1) (fun x => unit R.H.1 * induce R.H.1 ⊤ x)
      (fun x y => by ext; simp [induce_apply, Finset.sum_add_distrib, mul_add]) fun _ c => (c.induce le_top).restrict le_top]
  exact Multiset.mem_add.2 (.inl (Multiset.mem_bind.2 ⟨ψ, m, (isIrr_of_mem m).mem_restrict_induce le_top⟩))

theorem coe_realTrace (z) : realTrace R z = size R.a z * doubled R z := by
  rw [realTrace, doubled, Complex.add_conj, Complex.ofReal_re, Complex.ofReal_mul]

theorem realTrace_eq (z) : realTrace R z = ∑ g ∈ reps R.H.1 ⊤, 2 * (R.tr (g⁻¹ * z * g)).re := by
  simp only [realTrace, doubled, Complex.add_conj, Complex.ofReal_re, induce_apply, Complex.re_sum, Finset.mul_sum, tr_eq, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun g _ => by rw [← Join.size_conj g⁻¹ z, inv_inv, mul_left_comm]

theorem size_mul (a) (x y : Z) : size a (x * y) = size a x * size a y := Packets.size_mul (w := a) y

theorem character_real (z t) : character R (z * Z.real t) = character R z := by
  have i : Z.real t ∈ R.H := Cells.real_mem (H := R.H.1) R.H.isOpen t
  by_cases m : z ∈ R.H
  · rw [character, char_of_mem _ m, char_of_mem _ (mul_mem m i)]
    exact congrArg (·.1.trace) ((map_mul R.ρ ⟨z, m⟩ ⟨_, i⟩).trans (by rw [R.ρ_real, mul_one]))
  · rw [(isChar_character R).eq_zero m, (isChar_character R).eq_zero (mt (mul_mem_cancel_right i).1 m)]

theorem finite_realTrace : FiniteDimensional ℝ (translates (realTrace R)) := by
  have := (doubled_periodic R).2
  have := FiniteDimensional.complexToReal (Systems.translates ⊤ (doubled R))
  let l : Systems.translates ⊤ (doubled R) →ₗ[ℝ] Z → ℝ := ⟨⟨fun φ z => size R.a z * (φ.1 z).re, fun _ _ => by ext; simp [mul_add]⟩,
    fun _ _ => by ext; simp [mul_left_comm]⟩
  refine Submodule.finiteDimensional_of_le (S₂ := l.range) (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_))
  exact ⟨size R.a g • ⟨_, translate_mem _ (Subgroup.mem_top g)⟩, by ext; simp [l, realTrace, size_mul, mul_assoc]⟩

open scoped Matrix.Norms.L2Operator in
theorem obeys_tr (m : z ∈ R.H) {Q : ℤ[X]} (h : ∀ α ∈ (R.Θ z).charpoly.roots, aeval α Q = 0) : Obeys R.tr z Q := fun x => by
  by_cases i : x ∈ R.H
  swap; exact Finset.sum_eq_zero fun n _ => by rw [Join.tr_of_notMem R (mt (mul_mem_cancel_right (pow_mem m n)).1 i), mul_zero]
  have : IsStarNormal (R.Θ z) := by rw [Join.theta_of_mem R m]; infer_instance
  have zero : aeval (R.Θ z) Q = 0 := by
    rw [← aeval_map_algebraMap ℂ, ← cfc_polynomial (R := ℂ) _ (R.Θ z), ← cfc_zero ℂ (R.Θ z)]
    exact cfc_congr fun α s => (eval_map_algebraMap ..).trans (h α ((mem_roots (Matrix.charpoly_monic _).ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 s)))
  have (n : ℕ) : R.Θ (x * z ^ n) = R.Θ x * R.Θ z ^ n := by
    rw [← Join.theta_pow R m, Join.theta_of_mem R i, Join.theta_of_mem R (pow_mem m n), Join.theta_of_mem R (mul_mem i (pow_mem m n)), smul_mul_smul_comm,
      size_mul, Complex.ofReal_mul, ← Submonoid.coe_mul, ← map_mul]; rfl
  simpa only [aeval_eq_sum_range, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul, ← this, zsmul_eq_mul _ (α := ℂ), mul_zero, Matrix.trace_zero, Rep.tr]
    using congrArg (fun A => (R.Θ x * A).trace) zero

variable {R}

theorem isWeilNumber (h : WeilAt R E z) (m : z ∈ R.H) (i : α ∈ (R.Θ z).charpoly.roots) : IsWeilNumber (size R.a z) α :=
  ⟨(h.2 α i).1, Join.norm_root R m i ▸ (h.2 α i).2⟩

theorem card_roots : (R.Θ z).charpoly.roots.card = R.d := by simp [IsAlgClosed.card_roots_eq_natDegree]

theorem small_tr (h : WeilAt R E z) (σ : ℂ →+* ℂ) : IsIntegral ℤ (σ (R.tr z)) ∧ ‖σ (R.tr z)‖ ≤ R.d * size R.a z := by
  by_cases m : z ∈ R.H
  swap; rw [Join.tr_of_notMem R m, map_zero, norm_zero, size]; exact ⟨isIntegral_zero, by positivity⟩
  rw [Rep.tr, Matrix.trace_eq_sum_roots_charpoly]
  refine ⟨(IsIntegral.multiset_sum fun α i => (h.2 α i).1).map σ.toIntAlgHom, ?_⟩
  grw [map_multiset_sum, norm_multiset_sum_le, Multiset.map_map, Function.comp_def,
    Multiset.map_congr (g := fun _ => size R.a z) rfl fun α i => (isWeilNumber h m i).norm_map σ]
  simp [card_roots]

theorem natDegree_root [NumberField E] (h : ∀ n > 0, WeilAt R E (z ^ (n : ℕ))) (m : z ∈ R.H) (i : α ∈ (R.Θ z).charpoly.roots) :
    (minpoly ℚ α).natDegree ≤ Module.finrank ℚ E * R.d := by
  refine (natDegree_minpoly_le (E := E) (Matrix.charpoly_monic _)
    (Traces.coeff_mem (F := E.toSubring) (Matrix.charpoly_monic _) (Traces.esymm_mem (F := E) fun n => ?_)) i).trans (by simp)
  obtain rfl | pos := n.eq_zero_or_pos
  · simp
  · exact (congrArg (· ∈ E) (Join.tr_pow R m n)).mp (h n pos).1

variable (R E) in
theorem exists_obeys [NumberField E] : ∃ r, ∀ (p : Nat.Primes) z, Z.pos z = Real.log p → (∀ g, ∀ n > 0, WeilAt R E ((g⁻¹ * z * g) ^ (n : ℕ))) →
    ∃ Q, IsWeilPoly r R.a p Q ∧ Obeys (realTrace R) z Q := by
  classical
  obtain ⟨m, pos, mem⟩ : ∃ m > 0, ∀ z : Z, z ^ (m : ℕ) ∈ R.H :=
    ⟨R.H.1.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun z => R.H.1.normalCore_le (Subgroup.pow_index_mem _ z)⟩
  refine ⟨(reps R.H.1 ⊤).card * R.d * (Module.finrank ℚ E * R.d) * m, fun p z e h => ?_⟩
  obtain ⟨Q, weil, zero⟩ := exists_weilPoly (a := R.a) ((reps R.H.1 ⊤).biUnion fun g => (R.Θ ((g⁻¹ * z * g) ^ m)).charpoly.roots.toFinset) pos p.2.pos fun α i => by
    obtain ⟨g, -, i⟩ := Finset.mem_biUnion.1 i
    rw [Multiset.mem_toFinset] at i
    rw [← Join.size_eq (z := g⁻¹ * z * g) (Nat.cast_pos.2 p.2.pos) (by simpa), ← Join.size_pow]
    exact ⟨isWeilNumber (h g m pos) (mem _) i, natDegree_root (E := E) (fun n l => pow_mul (g⁻¹ * z * g) m n ▸ h g _ (mul_pos pos l)) (mem _) i⟩
  refine ⟨_, { weil with natDegree_le := ?_ }, fun x => ?_⟩
  · grw [weil.natDegree_le, Finset.card_biUnion_le_card_mul _ _ R.d fun _ _ => (Multiset.toFinset_card_le _).trans card_roots.le]
  rw [sum_expand]
  simp only [realTrace_eq, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun g i => ?_)
  have e (n : ℕ) : g⁻¹ * x * g * ((g⁻¹ * z * g) ^ m) ^ n = g⁻¹ * (x * z ^ (m * n)) * g := by
    rw [← pow_mul, show (g⁻¹ * z * g) ^ (m * n) = g⁻¹ * z ^ (m * n) * g by simpa using conj_pow (a := g⁻¹) (b := z)]; group
  simpa [e, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg Complex.re
    (obeys_tr R (mem _) (fun α j => zero α (Finset.mem_biUnion.2 ⟨g, i, Multiset.mem_toFinset.2 j⟩)) (g⁻¹ * x * g))

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : Tower D Z}

theorem small_realTrace {F : Subfield ℝ} (re : ∀ x ∈ E, x.re ∈ F) (h : ∀ g, WeilAt R E (g⁻¹ * z * g)) :
    Rigid.Small F (↑((reps R.H.1 ⊤).card * (2 * R.d)) * size R.a z) (realTrace R z) := by
  rw [realTrace_eq]
  refine ⟨sum_mem fun g _ => mul_mem (ofNat_mem F 2) (re _ (h g).1), .sum _ fun g _ => ?_, fun σ => ?_⟩
  · rw [← isIntegral_algebraMap_iff (B := ℂ), Complex.coe_algebraMap, ← Complex.add_conj]
    exact (small_tr (h g) (.id ℂ)).1.add (small_tr (h g) conj).1
  simp only [Complex.ofReal_sum, ← Complex.add_conj, map_sum, map_add]
  exact (norm_sum_le_of_le _ fun g _ => norm_add_le_of_le (small_tr (h g) σ).2 (small_tr (h g) (σ.comp conj)).2).trans_eq (by simp [size]; ring)

theorem exists_weilFunction [NumberField E] (h : ∀ᶠ z in cofiniteFrobeniusFilter T, ∀ n > 0, WeilAt R E (z ^ (n : ℕ))) : ∃ F r, IsWeilFunction T F r R.a (realTrace R) := by
  obtain ⟨F, field, re⟩ := exists_real_field E
  obtain ⟨r, poly⟩ := exists_obeys R E
  replace h : ∀ᶠ p in cofinite, ∀ z, T.InClass p z → ∀ g, ∀ n > 0, WeilAt R E ((g⁻¹ * z * g) ^ (n : ℕ)) :=
    (eventually_frobs.1 h).mono fun p h z c g => h _ (by simpa using Packets.inClass_conj c g⁻¹)
  have cls (g z) : realTrace R (g * z * g⁻¹) = realTrace R z := by
    rw [realTrace, Join.size_conj, ← (isChar_doubled R).mem_classes.2 g⁻¹ trivial, inv_mul_cancel_left, realTrace]
  refine ⟨F, max r ((reps R.H.1 ⊤).card * (2 * R.d)), field, (Packets.continuous_size (w := R.a)).mul (Complex.continuous_re.comp (doubled_bounded R).1), cls,
    fun z t => ?_, finite_realTrace R, h.mono fun p h z c n pos => ?_, ?_⟩
  · have (g : Z) : g⁻¹ * (z * Z.real t) * g = g⁻¹ * z * g * Z.real t := by simp only [mul_assoc, Z.real_comm]
    simp only [realTrace, doubled, induce_apply, this, character_real, size_mul]
    simp only [size, Z.pos_real]; ring_nf
  · refine (small_realTrace re fun g => (show (g⁻¹ * z * g) ^ n = g⁻¹ * z ^ n * g by simpa using conj_pow (a := g⁻¹) (b := z)) ▸ h z c g n pos).mono ?_
    rw [Join.size_pow, Join.size_eq (Nat.cast_pos.2 p.2.pos) (Packets.pos_of_inClass c), pow_mul]
    gcongr; exact le_max_right ..
  filter_upwards [h, Packets.unramified T (doubled_periodic R)] with p h un
  obtain ⟨Q, weil, obeys⟩ := poly p _ (T.pos_cls p) (h _ ⟨1, by simp⟩)
  refine ⟨Q, { weil with natDegree_le := le_max_of_le_left weil.2 }, fun z c x => .trans (Finset.sum_congr rfl fun i _ => ?_) (obeys (c.choose⁻¹ * x * c.choose))⟩
  have := T.normal p
  replace un : T.inertia p ≤ kernel (realTrace R) := fun u m z => by simp [realTrace, un m z, size, T.pos_inertia p u m]
  rw [← cls c.choose (_ * T.cls p ^ i), eq_of_mk_eq un]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, ← QuotientGroup.eq.2 c.choose_spec, ← QuotientGroup.mk_pow, conj_pow]
  simp [mul_assoc]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Reps

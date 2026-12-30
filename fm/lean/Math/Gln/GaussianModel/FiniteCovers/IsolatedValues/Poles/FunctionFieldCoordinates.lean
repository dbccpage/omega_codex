import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Defs
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace FiniteCoverTheory.Isolation.Poles
open Set Module Polynomial
variable {K : Type} [Field K] {k : Subfield K}

theorem dim_range {M ι : Type} [AddCommMonoid M] [Module k M] [Fintype ι] (b : Basis ι k M) (T : M →ₗ[k] K) : DimLE T.range (Fintype.card ι) := by
  rw [T.range_eq_map, ← b.span_eq, Submodule.map_span, ← range_comp]
  exact ⟨.span_of_finite k (finite_range _), mod_cast finrank_range_le_card _⟩

structure Frame (k : Subfield K) where
  x : K
  transcendental : Transcendental k x
  N : ℕ
  b : Fin N → K
  independent (F : Fin N → k[X]) : ∑ i, aeval x (F i) * b i = 0 → F = 0

namespace Frame
variable (B : Frame k) {g : K} {P Q D : k[X]} {F : Fin B.N → k[X]} {i j n : ℕ}

def val : (Fin B.N → k[X]) →ₗ[k] K := ∑ i, LinearMap.mulRight k (B.b i) ∘ₗ (aeval B.x).toLinearMap ∘ₗ .proj i

theorem val_apply (F) : B.val F = ∑ i, aeval B.x (F i) * B.b i := by simp [val]

theorem val_smul (P : k[X]) (F) : B.val (P • F) = aeval B.x P * B.val F := by simp [val_apply, Finset.mul_sum, mul_assoc]

theorem val_injective : Function.Injective B.val := (injective_iff_map_eq_zero _).2 fun F h => B.independent F (B.val_apply F ▸ h)

def ideal (g : K) : Ideal k[X] where
  carrier := {Q | ∃ F, B.val F = aeval B.x Q * g}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F + G, by simp [a, b, add_mul]⟩
  smul_mem' := fun P _ ⟨F, a⟩ => ⟨P • F, by simp [val_smul, a, mul_assoc]⟩

def den (g : K) : k[X] := Submodule.IsPrincipal.generator (B.ideal g)

theorem den_dvd : B.den g ∣ Q ↔ ∃ F, B.val F = aeval B.x Q * g := (Submodule.IsPrincipal.mem_iff_generator_dvd (B.ideal g)).symm

def Proper (g : K) : Prop := ∃ Q : k[X], Q ≠ 0 ∧ ∃ F, B.val F = aeval B.x Q * g ∧ ∀ i, (F i).degree ≤ Q.degree

def polys (n : ℕ) (P : k[X]) : Submodule k K := (degreeLT k n ⊓ (Ideal.span {P}).restrictScalars k).map (aeval B.x).toLinearMap

def space (n : ℕ) : Submodule k K := (B.val ∘ₗ (degreeLT k n).subtype.compLeft (Fin B.N)).range

theorem mem_polys : g ∈ B.polys n P ↔ ∃ Q : k[X], (Q.degree < n ∧ P ∣ Q) ∧ aeval B.x Q = g := by
  simp [polys, mem_degreeLT, Ideal.mem_span_singleton]

instance : FiniteDimensional k (B.polys n P) :=
  have : FiniteDimensional k ((degreeLT k n).map (aeval B.x).toLinearMap) := Module.Finite.map ..
  Submodule.finiteDimensional_of_le (Submodule.map_mono inf_le_left)

@[simp] theorem finrank_polys (n) : finrank k (B.polys n 1) = n := by
  rw [polys, Ideal.span_singleton_one, Submodule.restrictScalars_top, inf_top_eq,
    ← (Submodule.equivMapOfInjective _ (transcendental_iff_injective.1 B.transcendental) _).finrank_eq, finrank_eq_card_basis (degreeLT.basis k n), Fintype.card_fin]

theorem polys_le (h : P ∣ Q) : B.polys n Q ≤ B.polys n P := fun _ m =>
  B.mem_polys.2 ((B.mem_polys.1 m).imp fun _ => .imp_left (.imp_right h.trans))

theorem polys_eq_bot (h : n ≤ P.natDegree) : B.polys n P = ⊥ := eq_bot_iff.2 fun _ m => by
  obtain ⟨Q, ⟨l, d⟩, rfl⟩ := B.mem_polys.1 m
  by_cases e : Q = 0
  · simp [e]
  exact absurd ((natDegree_lt_iff_degree_lt e).2 l) (h.trans (natDegree_le_of_dvd d e)).not_gt

theorem dim_space (n) : DimLE (B.space n) ((B.N + 1 : ℕ) * n) := by
  have := dim_range (Pi.basis fun _ : Fin B.N => degreeLT.basis k n) (B.val ∘ₗ (degreeLT k n).subtype.compLeft (Fin B.N))
  exact ⟨this.1, this.2.trans (by simp [add_mul])⟩

theorem eq_zero_of_mem {y} (l : n ≤ (B.den g).natDegree) (m : y ∈ B.polys n 1) (h : y * g ∈ B.space n) : y = 0 := by
  obtain ⟨Q, ⟨d, -⟩, rfl⟩ := B.mem_polys.1 m
  obtain ⟨F, e⟩ := h
  exact (B.polys_eq_bot l).le (B.mem_polys.2 ⟨Q, ⟨d, B.den_dvd.2 ⟨_, e⟩⟩, rfl⟩)

def deep (P D : k[X]) (j : ℕ) : Submodule k K where
  carrier := {w | ∃ E F, IsRelPrime E P ∧ aeval B.x P ^ j * B.val F = aeval B.x (D * E) * w}
  zero_mem' := ⟨1, 0, isRelPrime_one_left, by simp⟩
  add_mem' := fun ⟨E, F, c, a⟩ ⟨E', F', c', a'⟩ => ⟨E * E', E' • F + E • F', c.mul_left c', by
    simp only [map_add, map_mul, val_smul] at *; linear_combination aeval B.x E' * a + aeval B.x E * a'⟩
  smul_mem' := fun t _ ⟨E, F, c, a⟩ => ⟨E, t • F, c, by rw [map_smul, mul_smul_comm, a, mul_smul_comm]⟩

theorem mem_deep {y} (h : PartDvd P (B.den g) (D * P ^ i)) (m : y ∈ B.polys n (P ^ (j + i))) : y * g ∈ B.deep P D j := by
  obtain ⟨_, ⟨-, Q, rfl⟩, rfl⟩ := B.mem_polys.1 m
  obtain ⟨E, c, d⟩ := h
  obtain ⟨F, e⟩ := B.den_dvd.1 d
  exact ⟨E, Q • F, c, by simp only [val_smul, e, map_mul, map_pow]; ring⟩

theorem of_mem_deep {y} (ne : D ≠ 0) (ne' : P ≠ 0) (h : PartDvd P (D * P) (B.den g)) (m : y ∈ B.polys n (P ^ j)) (d : y * g ∈ B.deep P D j) :
    y ∈ B.polys n (P ^ (j + 1)) := by
  obtain ⟨_, ⟨l, Q, rfl⟩, rfl⟩ := B.mem_polys.1 m
  obtain ⟨E, F, c, e⟩ := d
  obtain ⟨E', c', h⟩ := h
  have z : aeval B.x P ^ j ≠ 0 := pow_ne_zero _ fun e => B.transcendental ⟨P, ne', e⟩
  have : B.den g ∣ D * (E * Q) := B.den_dvd.2 ⟨F, mul_left_cancel₀ z (by simp only [e, map_mul, map_pow]; ring)⟩
  have := h.trans (mul_dvd_mul_right this E')
  rw [mul_assoc, mul_dvd_mul_iff_left ne] at this
  exact B.mem_polys.2 ⟨_, ⟨l, mul_dvd_mul_left _ (c.symm.dvd_of_dvd_mul_left (c'.symm.dvd_of_dvd_mul_right this))⟩, rfl⟩

variable {B}

theorem Proper.den_ne (h : B.Proper g) : B.den g ≠ 0 :=
  let ⟨_, ne, F, e, _⟩ := h
  ne_zero_of_dvd_ne_zero ne (B.den_dvd.2 ⟨F, e⟩)

theorem Proper.mem_space (h : B.Proper g) (d : B.den g ∣ P) (l : P.degree < n) : aeval B.x P * g ∈ B.space n := by
  obtain ⟨Q, ne, F, e, le⟩ := h
  obtain ⟨G, e'⟩ := B.den_dvd.1 d
  have : Q • G = P • F := B.val_injective (by simp only [val_smul, e, e']; ring)
  refine ⟨fun i => ⟨G i, mem_degreeLT.2 (lt_of_le_of_lt ?_ l)⟩, e'⟩
  refine WithBot.le_of_add_le_add_left (degree_ne_bot.2 ne) ?_
  rw [← degree_mul, show Q * G i = P * F i from congrFun this i, degree_mul, add_comm]
  exact add_le_add (le i) le_rfl

theorem Proper.nearly [Algebra ℝ K] {g : ℝ} (h : B.Proper (algebraMap ℝ K g)) (n) :
    Nearly g (B.polys n 1) (B.space n) (B.den (algebraMap ℝ K g)).natDegree := by
  set D := B.den (algebraMap ℝ K g)
  refine ⟨(B.polys D.natDegree 1).map (.mulRight k (algebraMap ℝ K g)), ⟨inferInstance, mod_cast (Submodule.finrank_map_le ..).trans (by simp)⟩, fun _ m => ?_⟩
  obtain ⟨Q, ⟨l, -⟩, rfl⟩ := B.mem_polys.1 m
  refine Submodule.mem_sup.2 ⟨_, h.mem_space (P := Q - Q % D) ⟨Q / D, ?_⟩ ?_, _, ⟨_, B.mem_polys.2 ⟨Q % D, ⟨?_, one_dvd _⟩, rfl⟩, rfl⟩, ?_⟩
  · linear_combination -EuclideanDomain.div_add_mod Q D
  · exact (degree_sub_le ..).trans_lt (max_lt l (lt_of_le_of_lt (mod_def (p := Q) ▸ degree_modByMonic_le_left) l))
  · exact (degree_mod_lt Q h.den_ne).trans_le degree_le_natDegree
  · simp [Algebra.smul_def]; ring

end Frame

theorem exists_basis {F : Type} [Field F] [Algebra F K] (U : Submodule F K) [FiniteDimensional F U] :
    ∃ (N : ℕ) (b : Fin N → K), LinearIndependent F b ∧ ∀ g ∈ U, ∃ c : Fin N → F, ∑ i, c i • b i = g :=
  let b := finBasis F U
  ⟨_, U.subtype ∘ b, b.linearIndependent.map' _ U.ker_subtype, fun g m =>
    ⟨b.repr ⟨g, m⟩, by simpa only [map_sum, map_smul] using! congrArg U.subtype (b.sum_repr ⟨g, m⟩)⟩⟩

open IntermediateField in
theorem exists_frame [Uncountable k] {x : K} (t : Transcendental k x) (U : Submodule k⟮x⟯ K) [FiniteDimensional k⟮x⟯ U] {G : Set K} (count : G.Countable)
    (sub : G ⊆ U) : ∃ B : Frame k, ∀ g ∈ G, B.Proper g := by
  classical
  obtain ⟨N, b, free, span⟩ := exists_basis U
  have frac (y : k⟮x⟯) : ∃ P Q : k[X], Q ≠ 0 ∧ aeval x P = aeval x Q * y := by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff k _).1 y.2
    by_cases z : aeval x Q = 0
    exacts [⟨0, 1, by simp [e, z]⟩, ⟨P, Q, by rintro rfl; simp at z, by rw [e]; field_simp⟩]
  have coords (g : G) : ∃ (Q : k[X]) (F : Fin N → k[X]), Q ≠ 0 ∧ ∑ i, aeval x (F i) * b i = aeval x Q * g := by
    obtain ⟨c, sum⟩ := span g (sub g.2)
    choose P Q ne e using fun i => frac (c i)
    refine ⟨∏ i, Q i, fun i => (∏ j ∈ Finset.univ.erase i, Q j) * P i, Finset.prod_ne_zero_iff.2 fun i _ => ne i, ?_⟩
    have : ∑ i, (c i : K) * b i = g := sum
    conv_rhs => rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [← Finset.prod_erase_mul _ Q m, map_mul, map_mul, e]; ring
  choose Q F ne e using coords
  have := count.to_subtype
  obtain ⟨c, root⟩ : ∃ c, ∀ g, ¬(Q g).IsRoot c := by
    by_contra! h
    exact not_countable_univ ((countable_iUnion fun g => (finite_setOfPred_isRoot (ne g)).countable).mono fun c _ => mem_iUnion.2 (h c))
  have t' : Transcendental k (x - c) := fun h => t (sub_add_cancel x c ▸ h.add (isAlgebraic_algebraMap c))
  have z : x - c ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have t'' : Transcendental k (x - c)⁻¹ := mt IsAlgebraic.inv_iff.1 t'
  let y : k⟮x⟯ := (AdjoinSimple.gen k x - algebraMap k _ c)⁻¹
  refine ⟨⟨(x - c)⁻¹, t'', N, b, fun F h => funext fun i => transcendental_iff.1 t'' _ ?_⟩, fun g m => ?_⟩
  · have e (P : k[X]) : aeval (x - c)⁻¹ P = (aeval y P : k⟮x⟯) := IntermediateField.aeval_coe _ y P
    simp only [e] at h ⊢
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.1 free (fun i => aeval y (F i)) h i)
  lift g to G using m
  obtain ⟨n, lQ, lF⟩ := ((Filter.eventually_ge_atTop (Q g).natDegree).and (Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (F g i).natDegree)).exists
  have top : (reflect n (taylor c (Q g))).coeff n ≠ 0 := by simpa using root g
  have flip {P : k[X]} (l : P.natDegree ≤ n) : aeval (x - c)⁻¹ (reflect n (taylor c P)) = ((x - c) ^ n)⁻¹ * aeval x P := by
    let := invertibleOfNonzero z
    have := eval₂_reflect_mul_pow (algebraMap k K) (x - c) n (taylor c P) (by simpa)
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at this
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ z), mul_comm, this, taylor_apply, aeval_comp, map_add, aeval_X, aeval_C]
    exact congrArg (aeval · P) (sub_add_cancel ..)
  refine ⟨reflect n (taylor c (Q g)), fun e => top (by rw [e]; rfl), fun i => reflect n (taylor c (F g i)), ?_, fun i => ?_⟩
  · refine (Frame.val_apply ..).trans ?_
    simp only [flip lQ, flip (lF _), mul_assoc, ← e, Finset.mul_sum]
  · exact (degree_le_of_natDegree_le (natDegree_reflect_le.trans (by simpa using lF i))).trans (le_degree_of_ne_zero top)

end FiniteCoverTheory.Isolation.Poles

import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.PartialIdeles
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzNormEulerProduct

variable {K : Type} [Field K] [NumberField K]

theorem prod_norm (x : 𝓞 K) : ∏ σ : K →+* ℂ, ‖σ x‖ = (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← norm_prod]
  have e : ∏ σ : K →+* ℂ, σ x = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := by
    rw [Algebra.norm_eq_prod_embeddings]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun σ => rfl
  rw [e, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, Int.cast_abs]

theorem inv_le_pow (x : 𝓞 K) (hx : x ≠ 0) {B : ℝ} (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) (σ : K →+* ℂ) :
    ‖σ x‖⁻¹ ≤ B ^ (Fintype.card (K →+* ℂ) - 1) := by
  have pos : 0 < ‖σ x‖ := norm_pos_iff.2 ((map_ne_zero σ).2 (by exact_mod_cast hx))
  have one : (1 : ℝ) ≤ ∏ τ : K →+* ℂ, ‖τ x‖ := by
    rw [prod_norm, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)] at one
  refine ((inv_le_iff_one_le_mul₀' pos).2 one).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => h τ).trans ?_
  simp [Finset.card_erase_of_mem]

set_option maxHeartbeats 400000 in
variable (K) in
theorem exists_gen : ∃ (h : ℕ) (C : ℝ), 1 ≤ h ∧ 1 ≤ C ∧ ∀ v : FinitePlaceType K, ∃ α : 𝓞 K, α ≠ 0 ∧
    Ideal.span {α} = v.asIdeal ^ h ∧ ∀ σ : K →+* ℂ, ‖σ α‖ ≤ C * (nrm K v : ℝ) ^ h := by
  let b := RingOfIntegers.basis K
  obtain ⟨c₀, hc₀, hb⟩ : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ σ : K →+* ℂ, ∑ i, ‖σ (b i : K)‖ ≤ c₀ := by
    obtain ⟨c, hc⟩ := Finite.exists_le fun σ : K →+* ℂ => ∑ i, ‖σ (b i : K)‖
    exact ⟨max c 1, le_max_right _ _, fun σ => (hc σ).trans (le_max_left _ _)⟩
  let d := Module.finrank ℚ K
  obtain ⟨N, hN⟩ := exists_nat_ge (c₀ ^ d)
  have hfin : {J : Ideal (𝓞 K) | J.absNorm ≤ N}.Finite := Ideal.finite_setOfPred_absNorm_le N
  obtain ⟨g, hg⟩ : ∃ g : Ideal (𝓞 K) → 𝓞 K, ∀ J : Ideal (𝓞 K), J.IsPrincipal → Ideal.span {g J} = J :=
    ⟨fun J => if h : J.IsPrincipal then Classical.choose h.principal else 1,
      fun J h => by simp only [dif_pos h]; exact (Classical.choose_spec h.principal).symm⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, ∀ J ∈ {J : Ideal (𝓞 K) | J.absNorm ≤ N}, ∀ σ : K →+* ℂ, ‖σ (g J)‖⁻¹ ≤ G₀ := by
    obtain ⟨G₀, h⟩ := ((hfin.prod (Set.finite_univ (α := K →+* ℂ))).image fun q => ‖q.2 (g q.1 : K)‖⁻¹).bddAbove
    exact ⟨G₀, fun J m σ => h ⟨(J, σ), ⟨m, trivial⟩, rfl⟩⟩
  refine ⟨classNumber K, max (c₀ * G₀) 1, Fintype.card_pos, le_max_right _ _, fun v => ?_⟩
  set I := v.asIdeal ^ classNumber K with hI
  have I0 : I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have Ip : I.IsPrincipal := by
    have : (⟨I, mem_nonZeroDivisors_of_ne_zero I0⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ classNumber K := Subtype.ext rfl
    refine (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero I0)).1 ?_
    rw [this, map_pow]
    exact pow_card_eq_one
  obtain ⟨α₀, e₀⟩ := Ip.principal
  have e₁ : Ideal.span {α₀} = I := e₀.symm
  set n := I.absNorm with hn
  have n0 : n ≠ 0 := by simpa [hn, Ideal.absNorm_eq_zero_iff] using I0
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, m ^ d ≤ n ∧ n < (m + 1) ^ d := by
    have ex : ∃ m, n < (m + 1) ^ d := ⟨n, n.lt_succ_self.trans_le (Nat.le_self_pow hd _)⟩
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
    · simp [z, hd]
    · have := Nat.find_min ex (Nat.sub_lt z one_pos)
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.find ex from z)] at this
      exact not_lt.1 this
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I I0
  have : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have cardI : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  obtain ⟨f, f', ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun f : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (m + 1) => Ideal.Quotient.mk I (∑ i, ((f i : ℕ) : ℤ) • b i)) (by
      rw [Fintype.card_fun, Fintype.card_fin, cardI, ← Nat.card_eq_fintype_card]
      exact (show Nat.card (𝓞 K ⧸ I) = n from (Ideal.absNorm_apply I).symm).trans_lt m2)
  let x : 𝓞 K := ∑ i, (((f i : ℕ) : ℤ) - (f' i : ℕ)) • b i
  have xI : x ∈ I := by
    rw [Ideal.Quotient.eq, ← Finset.sum_sub_distrib] at eq
    simpa only [x, sub_smul] using eq
  have x0 : x ≠ 0 := fun e => ne (funext fun i => Fin.ext (by
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ e i
    omega))
  have xb (σ : K →+* ℂ) : ‖σ x‖ ≤ c₀ * m := by
    rw [show σ x = (σ.comp (algebraMap (𝓞 K) K)) x from rfl, map_sum]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun i => (m : ℝ) * ‖σ (b i : K)‖) fun i _ => ?_)
      (by rw [← Finset.mul_sum, mul_comm c₀]; exact mul_le_mul_of_nonneg_left (hb σ) (Nat.cast_nonneg m)))
    rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := (f i).is_lt
    have h2 := (f' i).is_lt
    have : |((f i : ℕ) : ℤ) - (f' i : ℕ)| ≤ (m : ℤ) := by rw [abs_le]; omega
    exact_mod_cast this
  have α0 : α₀ ≠ 0 := fun z => I0 (by rw [e₀, z]; simp)
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.1 (show x ∈ Ideal.span {α₀} by rw [e₁]; exact xI)
  have β0 : β ≠ 0 := fun z => x0 (by rw [hβ, z, mul_zero])
  have cardσ : Fintype.card (K →+* ℂ) = d := Embeddings.card K ℂ
  have small : (Ideal.span {β}).absNorm ≤ N := by
    have a : ((Ideal.span {x}).absNorm : ℝ) ≤ c₀ ^ d * n := by
      rw [← prod_norm]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => xb σ).trans ?_
      rw [Finset.prod_const, Finset.card_univ, cardσ, mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast m1) (by positivity)
    rw [hβ, ← Ideal.span_singleton_mul_span_singleton, map_mul, e₁, ← hn, Nat.cast_mul,
      mul_comm (c₀ ^ d)] at a
    exact_mod_cast (le_of_mul_le_mul_left a (by exact_mod_cast n0.bot_lt)).trans hN
  obtain ⟨u, hu⟩ : Associated (g (Ideal.span {β})) β := by
    rw [← Ideal.span_singleton_eq_span_singleton]
    exact hg _ ⟨⟨β, rfl⟩⟩
  refine ⟨α₀ * u, mul_ne_zero α0 u.ne_zero, ?_, fun σ => ?_⟩
  · rw [Ideal.span_singleton_mul_right_unit u.isUnit]; exact e₁
  have g0 : σ (g (Ideal.span {β})) ≠ 0 := by
    refine (map_ne_zero σ).2 (RingOfIntegers.coe_ne_zero_iff.2 fun z => β0 ?_)
    rw [← hu, z, zero_mul]
  have e : σ x = σ ((α₀ * u : 𝓞 K) : K) * σ (g (Ideal.span {β})) := by
    have ex : x = α₀ * u * g (Ideal.span {β}) := hβ.trans ((congrArg (α₀ * ·) hu.symm).trans (by ring))
    exact (congrArg (fun z : 𝓞 K => σ (z : K)) ex).trans (by simp [map_mul])
  have := xb σ
  rw [e, norm_mul, ← le_div_iff₀ (norm_pos_iff.2 g0)] at this
  refine this.trans ?_
  have hm : (m : ℝ) ≤ (nrm K v : ℝ) ^ classNumber K := by
    have : m ≤ n := (Nat.le_self_pow hd m).trans m1
    calc (m : ℝ) ≤ n := by exact_mod_cast this
      _ = _ := by rw [hn, hI, map_pow, Nat.cast_pow]; rfl
  have hgσ := hG₀ _ small σ
  rw [div_eq_mul_inv, mul_right_comm]
  calc c₀ * ‖σ (g (Ideal.span {β}) : K)‖⁻¹ * (m : ℝ) ≤ max (c₀ * G₀) 1 * m :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hgσ (by linarith)).trans (le_max_left _ _)) (Nat.cast_nonneg m)
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (zero_le_one.trans (le_max_right _ _))

end ArtinAllFieldsLemmas.KatzNormEulerProduct

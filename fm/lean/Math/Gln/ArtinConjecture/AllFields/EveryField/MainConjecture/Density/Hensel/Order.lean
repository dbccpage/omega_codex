import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Hensel.Newton
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.HenselNewtonIteration
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open MvPowerSeries (X C constantCoeff pderiv)
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

theorem p_mem {S : Type} [CommRing S] [IsLocalRing S] (q : MvPowerSeries σ ℤ_[p] →+* S) [IsLocalHom q] : (p : S) ∈ maximalIdeal S := fun u => by
  rw [← map_natCast q p] at u
  have := isUnit_of_map_unit q _ u
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast] at this
  exact PadicInt.prime_p.not_isUnit this

theorem der_eq {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (q : MvPowerSeries σ ℤ_[p] →+* S) [IsLocalHom q]
    {d : MvPowerSeries σ ℤ_[p] →+ S} (h : Flag.Der q d) (g : MvPowerSeries σ ℤ_[p]) :
    d g = ∑ i, q (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] i g) * d (X i) := by
  classical
  have dC : ∀ r : ℤ_[p], d (C r) = 0 := fun r => Ideal.mem_bot.1 <| closed ⊥ fun e => Ideal.mem_sup_right <| by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e r)
    have : r = ((r.appr e : ℕ) : ℤ_[p]) + ((p ^ e : ℕ) : ℤ_[p]) * a := by push_cast; linear_combination -ha
    rw [this, map_add, map_mul, map_natCast, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow,
      ← nsmul_one, map_nsmul, h.one, smul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (p_mem q) e)
  let E : MvPowerSeries σ ℤ_[p] →+ S := AddMonoidHom.mk' (fun g => d g - ∑ i, q (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] i g) * d (X i)) fun a b => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  refine sub_eq_zero.1 (Ideal.mem_bot.1 (closed ⊥ (x := E g) fun e => Ideal.mem_sup_right ?_))
  refine adic_induction E (fun e => maximalIdeal S ^ e) (by simp) (fun c => by simp [E, dC]) (fun e ih i g => ?_) e g
  have qX : q (X i) ∈ maximalIdeal S := fun u => by
    simpa [MvPowerSeries.isUnit_iff_constantCoeff] using isUnit_of_map_unit q _ u
  have key : E (g * X i) = q (X i) * E g := by
    have : ∀ j, q (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] j (g * X i)) * d (X j) = q (X i) * (q (CompatibilityTheory.MvPowerSeries.pderiv ℤ_[p] j g) * d (X j)) + (if j = i then q g * d (X i) else 0) := fun j => by
      rw [Derivation.leibniz, MvPowerSeries.pderiv_X, smul_eq_mul, smul_eq_mul]
      rcases eq_or_ne j i with rfl | ne
      · simp; ring
      · simp [ne, Ne.symm ne]; ring
    simp only [E, AddMonoidHom.mk'_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, h g (X i)]
    ring
  rw [key, pow_succ']
  exact Ideal.mul_mem_mul qX (ih g)

theorem right_inverse {O : Type} [CommRing O] [IsDomain O] {κ : Type} [Fintype κ] [DecidableEq κ] (J : Matrix κ σ O) (h : ∀ a : κ → O, Matrix.vecMul a J = 0 → a = 0) :
    ∃ (P : Matrix σ κ O) (c : O), c ≠ 0 ∧ J * P = c • 1 := by
  classical
  have inj := IsFractionRing.injective O (FractionRing O)
  let f : (κ → FractionRing O) →ₗ[FractionRing O] (σ → FractionRing O) := Matrix.vecMulLinear (J.map (algebraMap O (FractionRing O)))
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) a
    choose a' ha' using hb
    have z : a' = 0 := h a' <| funext fun i => inj <| by
      have e := congrFun ha i
      simp only [f, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at e
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, ha', Pi.zero_apply, map_zero, Algebra.smul_def, mul_assoc, ← Finset.mul_sum, e, mul_zero]
    funext k
    have := ha' k
    rw [z, Pi.zero_apply, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at this
    exact this.resolve_left ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective ker
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) fun x : σ × κ => g (Pi.single x.1 1) x.2
  choose P hP using hb
  refine ⟨.of fun i k => P (i, k), b, nonZeroDivisors.coe_ne_zero b, Matrix.ext fun k l => inj ?_⟩
  have e : f (Pi.single k 1) = ∑ i, algebraMap O (FractionRing O) (J k i) • (Pi.single i 1 : σ → FractionRing O) := by
    ext i; simp [f, Pi.single_apply, Algebra.smul_def]
  have e' := congrFun (LinearMap.congr_fun hg (Pi.single k 1)) l
  simp only [LinearMap.comp_apply, e, map_sum, map_smul, LinearMap.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e'
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, hP, Algebra.smul_def, Matrix.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _, ← Finset.mul_sum, e', Pi.single_apply, Matrix.one_apply]
  rcases eq_or_ne k l with rfl | ne
  · simp
  · simp [ne, ne.symm]

variable {O : Type} [CommRing O] [IsCNL O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]

theorem pow_le_span (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsCNL O] [IsDomain O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {c : O} (hc : c ≠ 0) : ∃ N, maximalIdeal O ^ N ≤ Ideal.span {c} := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, pr⟩ => (eq_maximalIdeal ?_).ge
  have ne : P.comap (algebraMap ℤ_[p] O) ≠ ⊥ :=
    CompatibilityTheory.Ideal.comap_ne_bot_of_integral_mem hc (hP (Ideal.mem_span_singleton_self c)) (IsIntegral.of_finite ℤ_[p] c)
  exact CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (Ideal.IsPrime.isMaximal (Ideal.comap_isPrime _ _) ne)

theorem diagonal {α : Type} [Nonempty α] (P : ℕ → ℕ → α → Prop) (mono : ∀ e e' m v, e ≤ e' → P e' m v → P e m v)
    (h : ∀ e, ∀ᶠ m in NatHyperfilter, ∃ v, P e m v) : ∃ v : ℕ → α, ∀ e, ∀ᶠ m in NatHyperfilter, P e m (v m) := by
  classical
  let E := fun m => Nat.findGreatest (fun e => ∃ v, P e m v) m
  refine ⟨fun m => Classical.epsilon (P (E m) m), fun e => ?_⟩
  have big : ∀ᶠ m : ℕ in NatHyperfilter, e ≤ m := hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop e)
  filter_upwards [h e, big] with m hm le
  exact mono _ _ _ _ (Nat.le_findGreatest le hm) (Classical.epsilon_spec (Nat.findGreatest_spec (P := fun e => ∃ v, P e m v) le hm))

end ArtinAllFields.EF.MC.ParallelDensity.HenselNewtonIteration

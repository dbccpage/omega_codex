import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.Representation
import Mathlib.RingTheory.MvPowerSeries.Expand

noncomputable section
namespace ProPGrothendieck.SO.F
open Matrix MvPowerSeries ProPGrothendieck.IR MvPowerSeries.WithPiTopology
theorem t0_ord {I J R : Type} [CommRing R] [Fintype J] [DecidableEq J] {A : J → J → MvPowerSeries I R} {m : ℕ} (h : ((of fun i j => constantCoeff (A i j)) - 1) ^ m = 0) (k : ℕ) (v) (i) :
    ((k / m : ℕ) : ℕ∞) ≤ (((of A - 1) ^ k *ᵥ v) i).order := by
  have z : ∀ i j, 1 ≤ (((of A - 1) ^ m) i j).order := fun i j => one_le_order_iff_constCoeff_eq_zero.2 (by
    have := map_pow (constantCoeff (σ := I) (R := R)).mapMatrix (of A - 1) m
    rw [map_sub, map_one] at this
    exact congrFun (congrFun (this.trans h) i) j)
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, ← mulVec_mulVec]
  generalize k / m = q
  induction q generalizing i with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, add_comm]
    exact r1_sum fun l => (add_le_add (z i l) (ih l)).trans le_order_mul
variable {p : ℕ} [Fact p.Prime] {I : Type} (K : Type) [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] {N : Type} [Group N] [TopologicalSpace N]
theorem t0_rep {U J : Type} [Monoid U] [TopologicalSpace U] [Fintype J] [DecidableEq J] (x : J → U) (Z : Submodule (MvPowerSeries I ℤ_[p]) (U → MvPowerSeries I ℤ_[p])) (cz : ∀ c ∈ Z, Continuous c) (g : N →* Monoid.End U)
    (cg : Continuous fun z : N × U => g z.1 z.2) (zk : ∀ n, ∀ c ∈ Z, c ∘ g n ∈ Z) (α : U → J → MvPowerSeries I ℤ_[p]) (fx : ∀ c ∈ Z, ∀ y, c y = ∑ j, α y j * c (x j)) {m₀ : ℕ} (m0 : m₀ ≠ 0) (i₀ : I)
    (c1 : ∀ n, ((of fun i j => constantCoeff (α (g n (x i)) j)) - 1) ^ m₀ = 0) :
    ∃ (r : ℕ) (ρ : N →* Matrix (Fin r) (Fin r) K) (d : K) (a : N → ℕ → Matrix _ _ (MvPowerSeries I ℚ_[p])), d ≠ 0 ∧ (∀ n k, d • (ρ n - 1) ^ k = (a n k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a n k i j).order) ∧ (∀ k, Continuous (a · k)) ∧
      ∀ n k, (ρ n - 1) ^ k = 0 ↔ ∀ c ∈ Z, (fun d => d ∘ g n - d)^[k] c = 0 := by
  let φ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℚ_[p] := (MvPowerSeries.map PadicInt.Coe.ringHom).comp (expand m₀ m0).toRingHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (show Continuous fun f : MvPowerSeries I ℤ_[p] => coeff d (expand m₀ m0 f) by
    by_cases h : ∀ i, m₀ ∣ d i
    · obtain ⟨e, rfl⟩ : ∃ e, m₀ • e = d := ⟨d.mapRange (· / m₀) (by simp), by ext i; simp [Nat.mul_div_cancel' (h i)]⟩
      simp only [coeff_expand_smul]; exact continuous_coeff ℤ_[p] e
    · obtain ⟨i, h⟩ := not_forall.1 h
      simp only [coeff_expand_of_not_dvd _ m0 _ h]; exact continuous_const)
  let ι := (algebraMap _ K).comp φ
  have inj : Function.Injective ι := (IsFractionRing.injective _ K).comp fun f f' e => MvPowerSeries.ext fun d => by
    rw [← coeff_expand_smul m₀ m0, ← coeff_expand_smul m₀ m0 f']; exact Subtype.ext (congrArg (coeff (m₀ • d)) e)
  obtain ⟨r, f, f1, f2, f3⟩ : ∃ (r : ℕ) (f : Fin r → J → K), (∀ i, f i ∈ (fun c => ι ∘ c ∘ x) '' Z) ∧ Submodule.span K (Set.range f) = Submodule.span K ((fun c => ι ∘ c ∘ x) '' Z) ∧ LinearIndependent K f :=
    ⟨_, Submodule.exists_fun_fin_finrank_span_eq K _⟩
  choose c cZ cs using f1
  obtain rfl : f = fun i => ι ∘ c i ∘ x := (funext cs).symm
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination K _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 f3.fintypeLinearCombination_injective)
  replace hπ : ∀ v : Fin r → K, π (∑ i, v i • ι ∘ c i ∘ x) = v := LinearMap.congr_fun hπ
  have ex : ∀ b ∈ Z, ∑ i, π (ι ∘ b ∘ x) i • ι ∘ c i ∘ x = ι ∘ b ∘ x := fun b m => by
    obtain ⟨v, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (f2.ge (Submodule.subset_span ⟨b, m, rfl⟩))
    rw [← show _ = ι ∘ b ∘ x from e, hπ]
  have fj n : ∀ b ∈ Z, ι ∘ (b ∘ g n) ∘ x = (of fun i j => ι (α (g n (x i)) j)).mulVecLin (ι ∘ b ∘ x) := fun b m => funext fun i => by
    simp only [Function.comp_apply, fx b m (g n (x i)), map_sum, map_mul]
    rfl
  let M (n : N) : Matrix (Fin r) (Fin r) K := of fun i => π (ι ∘ (c i ∘ g n) ∘ x)
  have hM n : ∀ b ∈ Z, π (ι ∘ (b ∘ g n) ∘ x) = π (ι ∘ b ∘ x) ᵥ* M n := fun b m => by
    rw [fj n b m, vecMul_eq_sum]
    conv_lhs => rw [← ex b m]
    simp only [map_sum, map_smul, ← fj n _ (cZ _)]
    rfl
  have rw' (A : Matrix _ (Fin r) K) i : A i = π (ι ∘ c i ∘ x) ᵥ* A := by
    rw [show π (ι ∘ c i ∘ x) = Pi.single i 1 by simpa [Pi.single_apply] using hπ (Pi.single i 1), single_one_vecMul]; rfl
  clear_value M
  let ρ : N →* Matrix _ _ K := ⟨⟨M, funext fun i => by rw [rw' (M 1), rw' 1, ← hM _ _ (cZ i), map_one, vecMul_one]; rfl⟩, fun n m => funext fun i => by
    dsimp only
    rw [rw' (M _), rw' (M n * _), ← vecMul_vecMul, ← hM _ _ (cZ i), ← hM _ _ (cZ i), ← hM _ _ (zk n _ (cZ i)), map_mul]
    rfl⟩
  let T (n : N) (c : U → MvPowerSeries I ℤ_[p]) := c ∘ g n - c
  have hT n c (m : c ∈ Z) (k : ℕ) : (T n)^[k] c ∈ Z ∧ π (ι ∘ (T n)^[k] c ∘ x) = π (ι ∘ c ∘ x) ᵥ* (M n - 1) ^ k ∧ (T n)^[k] c ∘ x = ((of fun i j => α (g n (x i)) j) - 1) ^ k *ᵥ (c ∘ x) := by
    induction k with
    | zero => exact ⟨m, by simp, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← vecMul_vecMul, ← ih.2.1, vecMul_sub, vecMul_one, ← hM _ _ ih.1, ← map_sub, pow_succ', ← mulVec_mulVec, ← ih.2.2, sub_mulVec, one_mulVec]
      generalize (T n)^[k] c = b at ih
      exact ⟨sub_mem (zk n _ ih.1) ih.1, congrArg π (funext fun i => map_sub ι _ _), funext fun i => congrArg (· - _) (fx b ih.1 _)⟩
  have od n c (m : c ∈ Z) (k : ℕ) i : k ≤ (φ (X i₀ * (T n)^[k] c (x i))).order := by
    refine le_trans ?_ (le_order_map PadicInt.Coe.ringHom (φ := expand m₀ m0 (X i₀ * (T n)^[k] c (x i))))
    have := (add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X i₀)) (t0_ord (c1 n) k (c ∘ x) i)).trans le_order_mul
    rw [← (hT n c m k).2.2] at this
    refine le_trans ?_ ((nsmul_le_nsmul_right this m₀).trans (order_expand m₀ m0 _).ge)
    rw [nsmul_eq_mul]
    exact_mod_cast (by rw [add_comm]; exact (Nat.lt_mul_div_succ k m0.bot_lt).le : k ≤ m₀ * (1 + k / m₀))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries I ℚ_[p])) fun z : _ × _ => π (Pi.single z.1 1) z.2
  choose P hP using hd
  refine ⟨r, ρ, algebraMap _ K d.1 * ι (X i₀), fun n k => of fun i l => ∑ m, P (m, l) * φ (X i₀ * (T n)^[k] (c i) (x m)), mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2)
    ((map_ne_zero_iff _ inj).2 fun e => by simpa using congrArg (coeff (.single i₀ 1)) e), fun n k => ⟨?_, fun i l => r1_sum fun m =>
    ((od n _ (cZ i) k m).trans le_add_self).trans le_order_mul⟩, fun k => continuous_matrix fun i l => ?_, fun n k => ⟨fun o b m => funext fun y => ?_, fun o => funext fun i => ?_⟩⟩
  · ext i l
    rw [Matrix.smul_apply, show ρ n = M n from rfl, rw' ((M n - 1) ^ k), ← (hT n _ (cZ i) k).2.1, LinearMap.pi_apply_eq_sum_univ]
    simp only [map_apply, of_apply, map_sum, map_mul, hP, Algebra.smul_def, Finset.sum_apply, Finset.mul_sum, Function.comp_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (fun j => if m = j then 1 else 0) = Pi.single m (1 : K) from funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp [ι]
    ring
  · have : Continuous fun z : N × U => (T z.1)^[k] (c i) z.2 := by
      induction k with
      | zero => exact (cz _ (cZ i)).comp continuous_snd
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (ih.comp (continuous_fst.prodMk cg)).sub ih
    simp only [of_apply]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (cφ.comp (continuous_const.mul (this.comp (Continuous.prodMk_left (x m)))))
  · obtain ⟨h1, h2, -⟩ := hT n b m k
    have := ex _ h1
    rw [h2, show (M n - 1) ^ k = 0 from o, vecMul_zero] at this
    refine (fx _ h1 y).trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [inj (show ι ((T n)^[k] b (x j)) = ι 0 by simpa using (congrFun this j).symm), mul_zero]
  · rw [rw' ((ρ n - 1) ^ k), show ρ n = M n from rfl, ← (hT n _ (cZ i) k).2.1, show (T n)^[k] (c i) = 0 from o _ (cZ i), show ι ∘ (0 : U → _) ∘ x = 0 from funext fun _ => map_zero ι, map_zero]
    rfl
end ProPGrothendieck.SO.F

import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.Kronecker
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.PlaceFilter

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Matrix Purity
open Integers (PrimePlace placesOver)

theorem exists_represent (E : Subfield ℝ) [NumberField E] : ∃ C : ℕ, ∀ H ≥ (2 : ℝ), ∀ (χ : ℝ →+ UnitAddCircle) (s₀ : ℝ),
    ∃ s, |s - s₀| ≤ H ^ C ∧ ∀ g, Small E H g → dist ((s * g : ℝ) : UnitAddCircle) (χ g) ≤ H⁻¹ := by
  obtain ⟨J, _, w, c, a, co⟩ := exists_coordinates E
  obtain ⟨C, k⟩ := exists_near a
  obtain ⟨G₀, k⟩ := eventually_atTop.1 k
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (max (G₀ : ℝ) (Fintype.card J * c)) one_lt_two
  obtain ⟨l, l'⟩ := max_le_iff.1 l.le
  refine ⟨(n + 2 * 2) * C, fun H two χ s₀ => ?_⟩
  have p : 0 < H := by linarith
  obtain ⟨s, b, e⟩ := k (2 ^ n * ⌈H⌉₊ ^ 2) (le_trans (mod_cast l) (Nat.le_mul_of_pos_right _ (by positivity)))
    (χ - (QuotientAddGroup.mk' _).comp (.mulLeft s₀))
  push_cast at b e
  refine ⟨s + s₀, ?_, fun g h => ?_⟩
  · rw [add_sub_cancel_right, pow_mul, pow_add, pow_mul]
    refine b.trans ?_
    gcongr
    nlinarith [Nat.ceil_lt_add_one p.le]
  obtain ⟨m, rfl, b⟩ := co H g h
  let δ : ℝ →+ UnitAddCircle := (QuotientAddGroup.mk' _).comp (.mulLeft (s + s₀)) - χ
  have e (j) : ‖δ (w j)‖ ≤ 1 / (2 ^ n * H ^ 2) := (le_div_iff₀' (by positivity)).2 <| le_trans (by
    gcongr
    · exact Nat.le_ceil H
    · simp [δ, dist_eq_norm, add_mul, sub_sub_eq_add_sub]) (e j)
  calc _ = ‖δ (∑ j, m j • w j)‖ := by simp only [zsmul_eq_mul, dist_eq_norm]; rfl
    _ ≤ ∑ _j : J, c * H * (1 / (2 ^ n * H ^ 2)) := map_sum δ _ _ ▸ norm_sum_le_of_le _ fun j _ => map_zsmul δ _ _ ▸
      (norm_zsmul_le _ _).trans (mul_le_mul (b j) (e j) (norm_nonneg _) ((abs_nonneg _).trans (b j)))
    _ = Fintype.card J * c / 2 ^ n * H⁻¹ := by simp; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ l' (by positivity))

variable {Z : Flow}

theorem exists_frame {ι : Type} [Finite ι] {f : ι → Z → ℝ} (β : ℝ) (c : ∀ i, Continuous (f i))
    (w : ∀ i ζ t, f i (ζ * Z.real t) = Real.exp (β * t) * f i ζ)
    (d : ∀ i, FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun z ζ => f i (ζ * z)))) :
    ∃ M : Frame Z, M.β = β ∧ Function.Injective M.val ∧ (∀ i, ∃ x, M.val x = f i) ∧ ∀ l, ∃ i g, ∀ ζ, M.row (ζ * g) l = f i ζ := by
  let s := ⋃ i, Set.range fun z ζ => f i (ζ * z)
  have : FiniteDimensional ℝ (Submodule.span ℝ s) := by rw [Submodule.span_iUnion]; infer_instance
  obtain ⟨b, m, sp, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  generalize Module.finrank ℝ (Submodule.span ℝ s) = n at b
  simp only [s, Set.mem_iUnion, Set.mem_range] at m
  choose i g m using m
  let A := Fintype.linearCombination ℝ b
  have inj : Function.Injective A := ind.fintypeLinearCombination_injective
  have ex (i z) : ∃ x, A x = fun ζ => f i (ζ * z) := by
    rw [← LinearMap.mem_range, Fintype.range_linearCombination, sp]
    exact Submodule.subset_span (Set.mem_iUnion_of_mem i ⟨z, rfl⟩)
  choose x hx using ex
  have cx (i) : Continuous (x i) := (A.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 inj)).continuous_iff.2 (by
    simp only [Function.comp_def, hx]; fun_prop)
  let ρ z := of fun k l => x (i l) (z * g l) k
  have key (z y ζ) : A (ρ z *ᵥ y) ζ = A y (ζ * z) := by
    rw [show ρ z *ᵥ y = ∑ l, y l • x (i l) (z * g l) by ext; simp [ρ, mulVec, dotProduct, mul_comm]]
    simp only [map_sum, map_smul, hx]
    simp [A, Fintype.linearCombination_apply, ← m, mul_assoc]
  have ext {z N} (h : ∀ y ζ, A y (ζ * z) = A (N *ᵥ y) ζ) : ρ z = N := ext_iff_mulVec.2 fun y => inj (funext fun ζ => (key ..).trans (h ..))
  let M : Frame Z := ⟨_, ⟨⟨⟨ρ, ext (by simp)⟩, fun z z' => ext fun y ζ => by rw [← mulVec_mulVec, key, key, mul_assoc]⟩,
    continuous_matrix fun k l => (continuous_apply k).comp ((cx _).comp (continuous_mul_const _))⟩, (b · 1), β,
    fun t => ext fun y ζ => by simp [A, Fintype.linearCombination_apply, ← m, smul_mulVec, mul_assoc ζ, Z.real_comm]; simp [← mul_assoc ζ, w, Finset.mul_sum, mul_left_comm]⟩
  have e (y) : M.val y = A y := funext fun ζ => by
    rw [← one_mul ζ, ← M.val_mulVec, ← key]
    simp only [Frame.val, Frame.row, map_one, vecMul_one]
    simp [M, A, Fintype.linearCombination_apply, dotProduct, mul_comm]; rfl
  refine ⟨M, rfl, fun _ _ h => inj (by rwa [← e, ← e]), fun i => ⟨x i 1, by simp [e, hx]⟩, fun l => ⟨i l, (g l)⁻¹, fun ζ => ?_⟩⟩
  simpa [Frame.val, A, ← m] using congrFun (e (Pi.single l 1)) (ζ * (g l)⁻¹)

theorem Frame.ρ_eq_smul (M : Frame Z) (z) : M.ρ z = Real.exp (M.β * Z.pos z) • M.ρ (Z.phase z) := by
  rw [← smul_one_mul, ← M.ρ_real, ← map_mul, Z.real_mul_phase]

open scoped Matrix.Norms.Frobenius in
theorem Frame.exists_quotient (M : Frame Z) : ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∀ z, q z = 1 → M.ρ z = 1 := by
  obtain ⟨n, ρ, c, un, ker⟩ := Galois.exists_rep (G := Z.ker)
    ((show Continuous fun z : Z.ker => M.ρ z by fun_prop).tendsto' 1 1 (map_one M.ρ) (Metric.closedBall_mem_nhds 1 (inv_pos.2 two_pos)))
  obtain ⟨Z', l, f, k⟩ := FiniteCoverTheory.exists_linear (Z := Z) (n := Fin n) ⟨(ρ.comp (Zeros.toKer Z)).codRestrict _ fun z =>
    Matrix.mem_unitaryGroup_iff.2 (by simp [un, ← map_mul]), (c.comp (Zeros.continuous_toKer Z)).subtype_mk _⟩ fun t => Subtype.ext (show ρ _ = 1 by simp)
  refine ⟨Z', l, f, fun z e => ?_⟩
  obtain ⟨p, q⟩ := (k z).1 e
  have : ρ ⟨z, p⟩ = 1 := by rw [← Zeros.toKer_coe Z ⟨z, p⟩]; exact congrArg Subtype.val q
  by_contra ne
  obtain ⟨m, l⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 ne) 1
  refine (nsmul_eq_mul m (_ : ℝ) ▸ l).not_ge (Cells.mul_norm_le_of_pow fun k _ => ?_)
  simpa [dist_eq_norm] using ker (⟨z, p⟩ ^ k) (by rw [map_pow, this, one_pow])

theorem Frame.exists_linear (M : Frame Z) : ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∃ C ≥ (1 : ℝ),
    (∀ z i j, |M.ρ z i j| ≤ C * Real.exp (M.β * Z.pos z)) ∧ (∀ z i, |M.row z i| ≤ C * Real.exp (M.β * Z.pos z)) ∧
      ∀ u, |Z.pos u| ≤ 1 → ∀ i j, |(M.ρ u - 1) i j| ≤ C * dist (q u) 1 := by
  obtain ⟨Z', l, q, k⟩ := M.exists_quotient
  choose s hs using q.surjective
  have e (z) : M.ρ (s (q z)) = M.ρ z := by rw [← mul_inv_cancel_left z (s _), map_mul, k (z⁻¹ * _) (by simp [hs]), mul_one]
  obtain ⟨C, -, -, lip⟩ := Linear.lipschitz_entries ⟨⟨fun z => M.ρ (s z), by simpa using e 1⟩, q.surjective.forall₂.2 fun _ _ => by
    simp only [← map_mul q, e, map_mul M.ρ]⟩ (q.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous M.ρ).congr fun z => (e z).symm))
  obtain ⟨K, b⟩ := Z.isCompact_ker.exists_bound_of_continuousOn (f := fun z => ((fun i j => M.ρ z i j), M.row z))
    ((map_continuous M.ρ).prodMk M.continuous_row).continuousOn
  have b (z) := norm_prod_le_iff.1 (b _ (Z.pos_phase z))
  refine ⟨Z', l, q, max 1 (max K (C * Real.exp C)), by simp, fun z i j => ?_, fun z i => ?_, fun u h i j => ?_⟩
  · have : |M.ρ (Z.phase z) i j| ≤ K := ((norm_le_pi_norm (M.ρ _ i) j).trans (norm_le_pi_norm (fun i j => M.ρ _ i j) i)).trans (b z).1
    rw [M.ρ_eq_smul, Matrix.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp, mul_comm]
    gcongr; simp [this]
  · have : |M.row (Z.phase z) i| ≤ K := (norm_le_pi_norm _ i).trans (b z).2
    rw [row, M.ρ_eq_smul, vecMul_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp, mul_comm, ← row]
    gcongr; simp [this]
  · have : |(M.ρ u - 1) i j| ≤ C * Real.exp C * dist (q u) 1 := by
      have := lip 1 (q u) (q 1) (by simpa) (by simp) i j
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, e] at this
      simpa using this
    exact this.trans (by gcongr; simp)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} {M : Frame Z} {ξ : ℕ → ℝ}

theorem Frame.Reaches.add {ψ ψ'} (h : M.Reaches T ξ ψ) (k : M.Reaches T ξ ψ') (r : Tendsto ξ atTop atTop) :
    M.Reaches T ξ fun j z => ψ j z + ψ' j z := by
  obtain ⟨x, C, b, h⟩ := h
  obtain ⟨x', C', b', k⟩ := k
  refine ⟨x + x', max C C' + 1, ?_, fun B ε p => rarely_iff.2 ?_⟩
  · filter_upwards [b, b', r.eventually_ge_atTop 1] with j b b' l
    calc _ ≤ Real.exp (max C C' * ξ j) + Real.exp (max C C' * ξ j) := (norm_add_le_of_le b b').trans (by gcongr <;> simp)
      _ ≤ _ := by rw [add_one_mul, Real.exp_add, ← mul_two]; gcongr; linarith [Real.add_one_le_exp (ξ j)]
  · filter_upwards [rarely_iff.1 (h B _ (half_pos p)), rarely_iff.1 (k B _ (half_pos p))] with y a b
    simpa using dist_add_add_le_of_le (not_lt.1 a) (not_lt.1 b)

theorem IsIntegralIn.reaches {E x} (h : IsIntegralIn T E (M.val x)) (r : Tendsto ξ atTop atTop) (χ : ℕ → ℝ →+ UnitAddCircle)
    {ψ : ℕ → Z → UnitAddCircle} (e : ∀ j z, M.val x z ∈ E → IsIntegral ℤ (M.val x z) → ψ j z = χ j (M.val x z)) : M.Reaches T ξ ψ := by
  obtain ⟨_, C, h⟩ := h
  obtain ⟨K, k⟩ := exists_represent E
  have t : Tendsto (fun j => Real.exp (ξ j) ^ (C + 1)) atTop atTop := (tendsto_pow_atTop (by simp)).comp (Real.tendsto_exp_atTop.comp r)
  choose! s b k using fun j l => k (Real.exp (ξ j) ^ (C + 1)) l (χ j) 0
  refine ⟨(s · • x), ((C + 1) * (K + 1) : ℕ), ?_, fun B ε p => rarely_iff.2 ?_⟩
  · filter_upwards [t.eventually_ge_atTop 2, t.eventually_ge_atTop ‖x‖] with j l l'
    rw [Real.exp_nat_mul, pow_mul, pow_succ _ K, norm_smul]
    gcongr
    simpa using b j l
  filter_upwards [usual_range, usual_of_primes (P := fun ω => Small E (ω.1 ^ C) (M.val x (T.θ ω))) r h, usual_of_index (t.eventually_ge_atTop 2),
    usual_of_index (t.eventually_ge_atTop ε⁻¹), usual_of_index (r.eventually_ge_atTop (C * B))] with ⟨j, ω⟩ n m two l big
  rw [not_lt, e _ _ m.1 m.2, M.val_smul]
  refine (k j two _ (m.mono ?_)).trans (inv_le_of_inv_le₀ p l)
  rw [← Real.exp_log (x := ω.1) (mod_cast ω.1.2.pos), ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith [le_of_abs_le n, C.cast_nonneg (α := ℝ)]

end FiniteCoverTheory.Rigid

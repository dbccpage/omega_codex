import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Main

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {χ : Z.E →* ℤ_[p]ˣ}
theorem exists_laL_character_eq_zero_iff_isOfFinOrder (h : ∀ e, HasMultiplier₂ (Z.κ e) (χ e)) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : ∃ c : ℚ_[p], laL p ((χ e : ℤ_[p]) : ℚ_[p]) c ∧ lm p (zC p (χ e)) = algebraMap _ _ c ∧ (c = 0 ↔ IsOfFinOrder (χ e)) := by
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have t := fun (l : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous l) y => ((continuous_toAdd.comp c).tendsto _).comp (tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y)
  have t1 : Tendsto (fun k : ℕ => (χ e : ℤ_[p]) ^ p ^ k) atTop (𝓝 1) := o ▸ (tendsto_finsetSum _ fun i _ => ((t l cl _).mul (t m cm _)).sub ((t l cl _).mul (t m cm _))).congr fun k => by
    have := (h (e ^ p ^ k)).2 l m cl cm
    rw [o, mul_one, map_pow, map_pow] at this
    exact this
  obtain ⟨c, a⟩ := exists_log_of_tendsto_pow_one (p := p) (u := ((χ e : ℤ_[p]) : ℚ_[p])) (((continuous_subtype_val.tendsto _).comp t1).congr fun k => PadicInt.coe_pow ..)
  refine ⟨c, a, Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl), fun z => ?_, fun f => ?_⟩
  · obtain ⟨k, sk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
    have := sub_one_mem_of_log_mem ⊥ sk (isLog_pow a _) (by simp [z])
    rw [NonUnitalAlgebra.mem_bot, sub_eq_zero] at this
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, Units.ext (Subtype.ext (by simpa using this))⟩
  · obtain ⟨k, k0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    have := isLog_pow a k
    rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, u] at this
    simpa [k0.ne'] using tendsto_nhds_unique this log_one_eq_zero
theorem exists_flL_and_laL_smul_lineMap (d : Continuous χ) (c : Continuous ρ) {x y A B a b} (h1 : flL p (ρ x⁻¹) A) (h2 : laL p ((χ x : ℤ_[p]) : ℚ_[p]) a)
    (h3 : flL p (ρ y⁻¹) B) (h4 : laL p ((χ y : ℤ_[p]) : ℚ_[p]) b) (t : ℚ_[p]) : ∃ (r : ℚ_[p]) (z : Z.E), r ≠ 0 ∧ flL p (ρ z⁻¹) (r • (A + t • (B - A))) ∧ laL p ((χ z : ℤ_[p]) : ℚ_[p]) (r * (a + t * (b - a))) := by
  have := finiteDimensional_padic_matrix (p := p) (n := n)
  let ψ : Z.E →* ℚ_[p] := ⟨⟨fun e => ((χ e⁻¹ : ℤ_[p]) : ℚ_[p]), by simp⟩, fun u v => by simp [mul_comm]⟩
  have cv : Continuous fun e : Z.E => ((χ e⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := Units.continuous_val.comp (d.comp continuous_inv)
  obtain ⟨r, z, k, l, m⟩ := exists_isLog_smul_interpolation (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) (ψ := ψ) c
    (continuous_subtype_val.comp cv) (x := x⁻¹) (y := y⁻¹) h1 (by simpa [ψ] using h2) h3 (by simpa [ψ] using h4) t
  exact ⟨r, z⁻¹, k, by rw [inv_inv]; exact l, m⟩
theorem exists_infinite_order_weight_one (vu : CommutatorFlagStatement) (wa : FirstWeightCondition) (wb : WeightsInZeroOneTwo) (wp : WeightFunctionalExists) (t4 : F.T4) : ForallCyclotomicWeightData fun p _ _ Z _ S χ => ∀ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → ∃ s, ¬ IsOfFinOrder (χ s) ∧ OnlyWeightsMoveOn S (Z.κ s) (lm p (zC p (χ s))) {1} O := by
  intro p _ Y Z D χ w so mo O o
  obtain ⟨s, φ, f, D', le, ug, ps⟩ := wp p Y Z D χ w so mo O o
  obtain ⟨P, c, hP⟩ := exists_closed_subgroup_small_elements Z
  have sh := w.2.2.2.2.2.1
  have sm : ∀ e, e ∈ P := fun e => (hP e).2 (sh e).1
  have : CompactSpace P := isCompact_iff_compactSpace.1 c.isCompact
  have sG : Z.κ '' D ⊆ P.map Z.κ := fun _ ⟨e, _, k⟩ => ⟨e, sm e, k⟩
  have fs : ¬ IsOfFinOrder (χ s) := fun q => by
    obtain ⟨a, -, u, v⟩ := exists_laL_character_eq_zero_iff_isOfFinOrder (fun e => (sh e).2) (sh s).1
    rw [u, v.2 q, map_zero, map_zero] at f
    exact zero_ne_one f
  refine ⟨s, fs, t4 p Y (P.map Z.κ) (Z.κ '' D) _ ⟨s, sm s, rfl⟩ _ _ φ ⟨?_, P, _, _, inferInstance, this, Z.κ.comp P.subtype, (k_con Z).comp (continuous_subtype_val.prodMap continuous_id), ?_⟩ sG ?_ ?_ (sh s).2 rfl f
    (vu p Y Z D χ w so mo).1 (wa p Y Z D χ w so mo s) (wb p Y Z D χ w so mo s fs) O o D' (le.trans (Subgroup.map_mono fun e _ => sm e)) ug ps⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, sm _, k_j Z q⟩
  · rw [MonoidHom.range_comp, Subgroup.range_subtype]
  · rintro _ ⟨e, m, rfl⟩
    exact (hP e).1 m
  · rintro _ ⟨e, m, rfl⟩
    have := (sh e).2
    rwa [show χ e = 1 from w.2.2.2.1 m] at this
theorem weightsEqualOne_of (vu : CommutatorFlagStatement) (wa : FirstWeightCondition) (wb : WeightsInZeroOneTwo) (wp : WeightFunctionalExists) (t4 : F.T4) : WeightsEqualOne := by
  intro p _ Y Z D χ w so mo s fs O o
  obtain ⟨t, ft, m0⟩ := exists_infinite_order_weight_one vu wa wb wp t4 p Y Z D χ w so mo O o
  have sh := w.2.2.2.2.2.1
  have si : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => (sh e).1
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
  choose A hA using fun e => k_lm rp.1 rp.2.1 (si e)
  choose c hc using fun e => exists_laL_character_eq_zero_iff_isOfFinOrder (fun e => (sh e).2) (si e)
  obtain ⟨K, mK, q⟩ := exists_common_kernel_quotient_end (D := (D : Set Z.E)) (fun e _ => (hA e).1) fun g e m => w.2.1.conj_mem e m g
  have f1 : ∀ e v, lg (Z.κ e) (lgF φ v) = lgF φ (bc (A e⁻¹) *ᵥ v) := fun e v => by rw [← (ac e v).2 (si _), (hA _).2.1]
  have iff : ∀ x, ∀ N : End ℂ_[p] (_ ⧸ K), (∀ v, N (K.mkQ v) = K.mkQ (bc (A x⁻¹) *ᵥ v)) → ∀ T, OnlyWeightsMoveOn (Z.κ '' D) (Z.κ x) (lm p (zC p (χ x))) T O ↔ ∀ β, wcE N β → ∃ a ∈ T, β = a * algebraMap _ _ (c x) := fun x N r T => by
    have it : ∀ (β : ℂ_[p]) (j : ℕ) v, (fun f => lg (Z.κ x) f - β • f)^[j] (lgF φ v) = lgF φ ((((bc (A x⁻¹)).mulVecLin - β • (1 : End ℂ_[p] (Fin n → ℂ_[p])) : End ℂ_[p] _) ^ j) v) := fun β j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j i => exact fun v => by rw [Function.iterate_succ_apply, f1, ← map_smul, ← map_sub, i, pow_succ, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, mulVecLin_apply]
    simp only [quotient_eigenvalue_iff_exists_not_mem (B := (bc (A x⁻¹)).mulVecLin) r, ← (hc x).2.1]
    refine ⟨fun h β ⟨v, a, j, b⟩ => ?_, ?_⟩
    · rw [mK] at a
      push Not at a
      obtain ⟨e, k, a⟩ := a
      refine h _ ⟨e⁻¹, inv_mem k, rfl⟩ β _ ((ho _).2 ⟨v, rfl⟩) ⟨j, by rw [it, b, map_zero]⟩ fun y => a (eq_zero_of_scalarCombination_eq_zero φ li ?_)
      rwa [f1, inv_inv] at y
    · rintro h _ ⟨e, i, rfl⟩ β l a ⟨j, b⟩ y
      obtain ⟨v, rfl⟩ := (ho _).1 a
      exact h β ⟨v, fun d => y (by rw [f1, (mK v).1 d _ (inv_mem i), map_zero]), j, eq_zero_of_scalarCombination_eq_zero φ li ((it ..).symm.trans b)⟩
  obtain ⟨N, r⟩ := q _ _ (hA t⁻¹).1
  obtain ⟨N', r'⟩ := q _ _ (hA s⁻¹).1
  refine (iff s N' r' _).2 fun β e => ⟨1, rfl, ?_⟩
  let i := algebraMap ℚ_[p] ℂ_[p]
  have := eigenvalue_add_eq_of_weights_on_line N (N' - N) (c := i (c t)) (c' := i (c s) - i (c t)) ((map_ne_zero i).2 fun z => ft ((hc t).2.2.1 z)) (fun z a => by simpa using (iff t N r _).1 m0 z a) (fun j j0 z ⟨v, v0, a⟩ => ?_) (z := β) (by simpa using e)
  · simpa using this
  obtain ⟨u, x, u0, l1, l2⟩ := exists_flL_and_laL_smul_lineMap w.2.2.2.2.1 rp.1 (hA t⁻¹).1 (hc t).1 (hA s⁻¹).1 (hc s).1 j
  have e1 := tendsto_nhds_unique (hA x⁻¹).1 l1
  have e2 : i (c x) = i u * (i (c t) + j * (i (c s) - i (c t))) := by simp [tendsto_nhds_unique (hc x).1 l2]
  have u1 := (map_ne_zero i).2 u0
  obtain ⟨k, b, d⟩ := (iff x (i u • (N + (j : ℂ_[p]) • (N' - N))) (fun y => by
    have : bc (A x⁻¹) = i u • (bc (A t⁻¹) + (j : ℂ_[p]) • (bc (A s⁻¹) - bc (A t⁻¹))) := by rw [e1]; ext; simp [i, mul_add]
    simp only [this, smul_mulVec, add_mulVec, sub_mulVec, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, r, r']) _).1
    (wb p Y Z D χ w so mo x (fun f => mul_ne_zero u1 j0 (by rw [← e2, (hc x).2.2.2 f, map_zero])) O o) (i u * z) ⟨v, v0, by rw [LinearMap.smul_apply, a, smul_smul]⟩
  rw [e2, mul_left_comm, mul_right_inj' u1] at d
  rcases b with rfl | rfl | rfl <;> simp [d]
end ProPGrothendieck.SO.S

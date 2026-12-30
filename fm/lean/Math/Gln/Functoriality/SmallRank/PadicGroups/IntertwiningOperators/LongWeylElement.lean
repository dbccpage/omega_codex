import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
theorem transport {V G : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [MeasurableSpace V] [BorelSpace V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure V) [μ.IsAddHaarMeasure]
    {S : Subgroup G} [LocallyCompactSpace S] {ι : V → G} (hι : IsEmbedding ι)
    (ha : ∀ a b, ι (a + b) = ι a * ι b) (hS : ∀ g, g ∈ S ↔ ∃ b, ι b = g) (K : Subgroup G)
    (h1 : μ {b | ι b ∈ K} = 1) (φ : G → ℂ) :
    (Integrable (fun u : S => φ u.1) (normalizedHaar S {u | u.1 ∈ K}) ↔ Integrable (fun b => φ (ι b)) μ) ∧
    ∫ u : S, φ u.1 ∂normalizedHaar S {u | u.1 ∈ K} = ∫ b, φ (ι b) ∂μ := by
  let j : V → S := fun b => ⟨ι b, (hS _).2 ⟨b, rfl⟩⟩
  have hj : IsEmbedding j := hι.codRestrict S _
  have hs : Function.Surjective j := fun u => by
    obtain ⟨b, hb⟩ := (hS u.1).1 u.2; exact ⟨b, Subtype.ext hb⟩
  let e : V ≃ₜ S := hj.toHomeomorphOfSurjective hs
  have he : ∀ b, (e b).1 = ι b := fun b => rfl
  have me := e.toMeasurableEquiv.measurableEmbedding
  have hl : (μ.map e).IsMulLeftInvariant := ⟨fun g => by
    obtain ⟨b, rfl⟩ := hs g
    rw [Measure.map_map (measurable_const_mul _) e.measurable]
    conv_rhs => rw [← map_add_left_eq_self μ b, Measure.map_map e.measurable (measurable_const_add _)]
    congr 1; funext c; exact Subtype.ext (ha b c).symm⟩
  have hh : (μ.map e).IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μ e
      toIsMulLeftInvariant := hl
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  have : μ.map e = normalizedHaar S {u | u.1 ∈ K} := eq_normalizedHaar_of_measure_eq_one _ (by
    rw [show (μ.map e) _ = _ from me.map_apply μ _]; exact h1)
  rw [← this]
  exact ⟨me.integrable_map_iff, me.integral_map _⟩
theorem integrable_dec {X : Type} [MeasurableSpace X] (μ : Measure X) (B : ℕ → Set X)
    (hB : ∀ m, MeasurableSet (B m)) (hU : ∀ x, ∃ m, x ∈ B m) {Q ρ C : ℝ} (hQ : 0 ≤ Q) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (h1 : Q * ρ < 1) (hμ : ∀ m, μ (B m) ≤ ENNReal.ofReal (Q ^ m)) {G : X → ℂ}
    (hG : AEStronglyMeasurable G μ) (h0 : ∀ x, ‖G x‖ ≤ C) (h : ∀ x m, x ∉ B m → ‖G x‖ ≤ C * ρ ^ m) :
    Integrable G μ := by
  classical
  refine ⟨hG, ?_⟩
  have hb : ∀ x, ‖G x‖ₑ ≤ ∑' m, (B m).indicator (fun _ => ENNReal.ofReal (|C| / ρ * ρ ^ m)) x := fun x => by
    refine le_trans ?_ (ENNReal.le_tsum (Nat.find (hU x)))
    rw [Set.indicator_of_mem (Nat.find_spec (hU x)), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases e : Nat.find (hU x) with _ | k
    · refine (h0 x).trans ((le_abs_self C).trans ?_)
      rw [pow_zero, mul_one, le_div_iff₀ hρ]
      exact mul_le_of_le_one_right (abs_nonneg _) hρ1
    · refine (h x k (Nat.find_min (hU x) (by omega))).trans ?_
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
      gcongr; exact le_abs_self C
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_tsum fun m => (measurable_const.indicator (hB m)).aemeasurable]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun m => ENNReal.ofReal (|C| / ρ * (Q * ρ) ^ m))
    fun m => ?_) ?_
  · rw [lintegral_indicator_const (hB m)]
    refine (mul_le_mul_right (hμ m) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]; congr 1; ring
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((summable_geometric_of_lt_one (by positivity) h1).mul_left _)]
    exact ENNReal.ofReal_lt_top
theorem vec_int {X W : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup W] [Module ℂ W] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {B : Set X}
    (hB : IsCompact B) {ξ : X → W} (hξ : IsLocallyConstant ξ) (P : Submodule ℂ W) (hP : ∀ x, ξ x ∈ P) :
    ∃ I ∈ P, ∀ φ : W →ₗ[ℂ] ℂ, φ I = ∫ x in B, φ (ξ x) ∂μ := by
  classical
  have hf : (ξ '' B).Finite := by
    have := isCompact_iff_compactSpace.1 hB
    rw [Set.image_eq_range]
    exact (hξ.comp_continuous continuous_subtype_val).range_finite
  have := isFiniteMeasure_restrict.2 (hB.measure_lt_top (μ := μ)).ne
  have hm : ∀ w, MeasurableSet (ξ ⁻¹' {w}) := fun w => (hξ {w}).measurableSet
  refine ⟨∑ w ∈ hf.toFinset, ((μ.restrict B).real (ξ ⁻¹' {w}) : ℂ) • w, P.sum_mem fun w hw => ?_, fun φ => ?_⟩
  · obtain ⟨x, _, rfl⟩ := hf.mem_toFinset.1 hw
    exact P.smul_mem _ (hP x)
  · rw [setIntegral_congr_fun hB.measurableSet
      (g := fun x => ∑ w ∈ hf.toFinset, (ξ ⁻¹' {w}).indicator (fun _ => φ w) x) fun x hx => ?_,
      integral_finsetSum _ fun w _ => (integrable_const _).indicator (hm w), map_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_indicator_const _ (hm w), map_smul, smul_eq_mul, Complex.real_smul]
    · simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finset.sum_ite_eq, if_pos (hf.mem_toFinset.2 ⟨x, hx, rfl⟩)]
theorem fd_lim {W κ : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : κ → W →ₗ[ℂ] ℂ) (hs : ∀ w, (∀ i, φ i w = 0) → w = 0) (d : ℕ → W)
    (h : ∀ i, Tendsto (fun N => φ i (d N)) atTop (𝓝 0)) (l : W →ₗ[ℂ] ℂ) :
    Tendsto (fun N => l (d N)) atTop (𝓝 0) := by
  have : l ∈ Submodule.span ℂ (Set.range φ) := by
    rw [Submodule.span_eq_top_of_ne_zero fun z hz => ?_]; trivial
    by_contra! e; exact hz (hs z fun i => e _ ⟨i, rfl⟩)
  induction this using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ a b => simpa using a.add b
  | smul c x _ a => simpa using a.const_mul c
theorem gallery (r : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a b : Fin r → ℤ) (ha : StrictAnti a) (hb : StrictAnti b)
    (ha' : ∀ i, ε * a i < 0) (hb' : ∀ i, 0 < ε * b i) :
    ∃ (N : ℕ) (l : ℕ → Fin r → ℤ) (e : Fin N ≃ {p : Fin r × Fin r // p.1 ≤ p.2}), l 0 = a ∧ l N = b ∧
      (∀ k ≤ N, StrictAnti (l k)) ∧ ∀ k ≤ N, ∀ t : Fin N, (k ≤ t → ε * (l k (e t).1.1 + l k (e t).1.2) < 0) ∧
        ((t : ℕ) < k → 0 < ε * (l k (e t).1.1 + l k (e t).1.2)) := by
  classical
  let P := {p : Fin r × Fin r // p.1 ≤ p.2}
  let σ : P → ℤ := fun p => ε * (2 ^ (p.1.1 : ℕ) + 2 ^ (p.1.2 : ℕ))
  have key : ∀ a b c d : ℕ, a ≤ b → b < d → (2 : ℤ) ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d := fun a b c d h h' => by
    have h1 : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h
    have h2 : (2 : ℤ) ^ (b + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) h'
    have h3 : (0 : ℤ) < 2 ^ c := by positivity
    rw [pow_succ] at h2; omega
  have hσ : Function.Injective σ := fun p p' h => by
    have h := mul_left_cancel₀ (by omega) h
    have e2 : (p.1.2 : ℕ) = p'.1.2 := by
      rcases lt_trichotomy (p.1.2 : ℕ) p'.1.2 with e | e | e
      · exact absurd h (key _ _ _ _ p.2 e)
      · exact e
      · exact absurd h.symm (key _ _ _ _ p'.2 e)
    rw [e2, add_left_inj] at h
    exact Subtype.ext (Prod.ext (Fin.ext (pow_right_injective₀ (by norm_num) (by norm_num) h)) (Fin.ext e2))
  let o : LinearOrder P := LinearOrder.lift' σ hσ
  let e := @monoEquivOfFin P _ o _ rfl
  have he : ∀ s t, σ (e s) < σ (e t) ↔ s < t := fun s t => @OrderIso.lt_iff_lt _ _ _ o.toPreorder e s t
  let l : ℕ → Fin r → ℤ := fun k => if k = 0 then a else if h : k < Fintype.card P then
    fun i => ε * (2 * σ (e ⟨k, h⟩) - 1) - 4 * 2 ^ (i : ℕ) else b
  by_cases hN : Fintype.card P = 0
  · have : IsEmpty (Fin r) := ⟨fun i => (Fintype.card_eq_zero_iff.1 hN).false ⟨(i, i), le_rfl⟩⟩
    exact ⟨_, l, e.toEquiv, by simp [l], Subsingleton.elim _ _, fun _ _ i => isEmptyElim i,
      fun _ _ t => isEmptyElim (e t).1.1⟩
  refine ⟨_, l, e.toEquiv, by simp [l], by simp [l, hN], fun k hk => ?_, fun k hk t => ?_⟩
  · simp only [l]; split_ifs
    · exact ha
    · exact fun i j h => sub_lt_sub_left (by gcongr; exacts [by norm_num, h]) _
    · exact hb
  · simp only [l]; split_ifs with h0 h1
    · exact ⟨fun _ => by have := ha' (e.toEquiv t).1.1; have := ha' (e.toEquiv t).1.2; simp only [mul_add]; omega,
        fun h => by omega⟩
    · have e1 : ε * (ε * (2 * σ (e ⟨k, h1⟩) - 1) - 4 * 2 ^ ((e t).1.1 : ℕ) +
          (ε * (2 * σ (e ⟨k, h1⟩) - 1) - 4 * 2 ^ ((e t).1.2 : ℕ))) = 4 * (σ (e ⟨k, h1⟩) - σ (e t)) - 2 := by
        rcases hε with rfl | rfl <;> simp only [σ] <;> ring
      have e2 := he t ⟨k, h1⟩
      simp only [Fin.lt_def] at e2
      exact ⟨fun h => e1.trans_lt (by omega), fun h => lt_of_lt_of_eq (by omega) e1.symm⟩
    · exact ⟨fun h => by have := t.2; omega, fun _ => by
        have := hb' (e.toEquiv t).1.1; have := hb' (e.toEquiv t).1.2; simp only [mul_add]; omega⟩
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
variable (n v) in
def π0 : Sp n (Fv F v) := mS (Jn n _) * wSp n _
def ι (du : Bool) (b : Sym n (Fv F v)) : Sp n (Fv F v) := if du then nS b else (π0 n v)⁻¹ * nS b * π0 n v
variable (M) in
def nn (du : Bool) (b : Sym n (Fv F v)) : M.G := if du then M.nt b else (w0 M)⁻¹ * M.nt b * w0 M
theorem π0_inv_val : ((π0 n v)⁻¹).val = fromBlocks 0 (-(Jn n _).val) (Jn n _).val 0 := by
  rw [π0, _root_.mul_inv_rev, ← siegelLevi_inv, Jn_inv_eq_self]
  change ((wSp n _)⁻¹).val * (mS _).val = _
  rw [wSp_inv_val, siegelLevi_val, Jn_inv_eq_self, Jn_transpose_eq_self]; simp [fromBlocks_multiply]
theorem π0_val : (π0 n v).val = fromBlocks 0 (Jn n _).val (-(Jn n _).val) 0 := by
  change (mS _).val * (wSp n _).val = _
  rw [wSp_val, siegelLevi_val, Jn_inv_eq_self, Jn_transpose_eq_self]; simp [fromBlocks_multiply]
theorem π0_K : π0 n v ∈ Kv n v := mul_mem (siegelLevi_mem_Kv_iff.2 Jn_mem_integralGL) weylElement_mem_integralSp
theorem antidiagonal_val_mul_self : (Jn n (Fv F v)).val * (Jn n _).val = 1 := by rw [← Units.val_mul, Jn_mul_self_eq_one, Units.val_one]
theorem J_conj (b : Matrix (Fin n) (Fin n) (Fv F v)) :
    (Jn n _).val * b * (Jn n _).val = b.submatrix Fin.rev Fin.rev := by
  ext i j; simp [Matrix.mul_apply, Jn_val, Fin.rev_eq_iff, eq_comm (a := j)]
theorem ι_val_f (b : Sym n (Fv F v)) :
    (ι false b).val = fromBlocks 1 0 (-b.1.submatrix Fin.rev Fin.rev) 1 := by
  change ((π0 n v)⁻¹).val * (nS b).val * (π0 n v).val = _
  rw [π0_inv_val, π0_val, siegelUnipotent_val]; simp [fromBlocks_multiply, antidiagonal_val_mul_self, J_conj]
theorem ι_val_t (b : Sym n (Fv F v)) : (ι true b).val = fromBlocks 1 b.1 0 1 := rfl
theorem ι_add (du) (a b : Sym n (Fv F v)) : ι du (a + b) = ι du a * ι du b := by
  cases du <;> simp [ι, siegelUnipotent_add₂, mul_assoc]
theorem ι_K {du} {b : Sym n (Fv F v)} : ι du b ∈ Kv n v ↔ IsIntegralMatrix₃ v b.1 := by
  cases du
  · simp only [ι, Bool.false_eq_true, if_false]
    rw [mul_mem_cancel_right π0_K, mul_mem_cancel_left (inv_mem π0_K), siegelUnipotent_mem_Kv_iff]
  · exact siegelUnipotent_mem_Kv_iff
theorem ι_emb (du) : IsEmbedding (ι du : Sym n (Fv F v) → _) := by
  have h : IsEmbedding (nS : Sym n (Fv F v) → _) :=
    IsEmbedding.of_comp (g := fun g => g.val.toBlocks₁₂) continuous_siegelUnipotent
      (continuous_matrix fun i j => continuous_symplectic_entry _ _) IsEmbedding.subtypeVal
  cases du
  · exact (Homeomorph.mulRight (π0 n v)).isEmbedding.comp ((Homeomorph.mulLeft (π0 n v)⁻¹).isEmbedding.comp h)
  · exact h
theorem ι_nil (du) (b : Sym n (Fv F v)) : IsNilpotent ((ι du b).val - 1) := ⟨2, by
  cases du
  · rw [ι_val_f, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, sq, fromBlocks_multiply]; simp
  · rw [ι_val_t, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, sq, fromBlocks_multiply]; simp⟩
theorem pr_nn_eq (du b) : M.pr (nn M du b) = ι du b := by
  cases du <;> simp [nn, ι, M.proj_unipotentLift, metaplectic_pr_w0_eq, π0]
theorem perm_longWeyl_inv : IsSignedPermutation v (M.pr (w0 M)⁻¹) := by
  rw [map_inv, metaplectic_pr_w0_eq]
  refine ⟨(Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm), ?_⟩
  change ∀ a, (((π0 n v)⁻¹).val _ _ = _ ∨ ((π0 n v)⁻¹).val _ _ = _) ∧ ∀ b, _ → ((π0 n v)⁻¹).val _ _ = _
  rw [π0_inv_val]
  rintro (a | a) <;> refine ⟨by simp [Jn_val], ?_⟩ <;> rintro (b | b) h <;> simp_all [Jn_val]
theorem ev_lift {p : M.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) :
    ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), ∃ h : g ∈ M.K', p ⟨g, h⟩ := by
  obtain ⟨t, ht, e⟩ := (mem_nhds_subtype _ _ _).1 h
  filter_upwards [ht, M.K'_open.mem_nhds (one_mem _)] with g h1 h2 using ⟨h2, e h1⟩
theorem siegelUnipotent_mem_unipotentRadical (b : Sym n (Fv F v)) : nS b ∈ localUnipotentRadicalSp v fun _ => 1 := mem_unipotentRadicalSp.2 (by
  rintro (i | i) (j | j) h <;> simp_all [siegelUnipotent_val, wtL, Matrix.one_apply])
theorem fin_K {X : Type} [Neg X] {f : M.G → X} (h1 : ∀ x, f (M.zz * x) = -f x)
    (h2 : IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}) : (f '' {x | M.pr x ∈ Kv n v}).Finite := by
  obtain ⟨m, hm⟩ := exists_lev M h2 (by simp)
  obtain ⟨T, _, hT⟩ := cover_cosets (Kvc_open (n := n) (v := v) m) isCompact_integralSp
  refine ((T.finite_toSet.image fun t => f (M.lift t)).union
    (T.finite_toSet.image fun t => -f (M.lift t))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, e⟩ := hT _ hx
  obtain ⟨h, e'⟩ := hm _ e
  rcases M.eq_or_eq_central_mul_of_proj_eq (x := x) (y := M.lift t * M.s ⟨_, h⟩) (by simp [M.proj_lift₂, M.projSection]) with r | r
  · exact Or.inl ⟨t, ht, by rw [r]; exact (e' _).symm⟩
  · exact Or.inr ⟨t, ht, by rw [r, h1]; exact congrArg _ (e' _).symm⟩
variable (hL : StLift M)
include hL
theorem can_uniq {x y : M.G} (hx : Can M x) (hy : Can M y) (e : M.pr x = M.pr y)
    (h : IsNilpotent ((M.pr y).val - 1)) : x = y := (hL.2.1 _ h).unique ⟨e, hx⟩ ⟨rfl, hy⟩
theorem can_nn (du b) : Can M (nn M du b) := by
  cases du
  · simpa [nn] using hL.2.2.1 _ (w0 M)⁻¹ (hL.2.2.2.1 b)
  · exact hL.2.2.2.1 b
theorem can_ι (du b) : can M (ι du b) = nn M du b :=
  (hL.2.1 _ (ι_nil du b)).unique (Classical.epsilon_spec (hL.2.1 _ (ι_nil du b)).exists)
    ⟨pr_nn_eq du b, can_nn hL du b⟩
theorem canonicalLift_siegelUnipotent (b) : can M (nS b) = M.nt b := can_ι hL true b
theorem unipotentLift_add (a b) : M.nt (a + b) = M.nt a * M.nt b := by
  rw [← canonicalLift_siegelUnipotent hL, siegelUnipotent_add₂, (hL.2.2.2.2.1 _).1 _ (siegelUnipotent_mem_unipotentRadical a) _ (siegelUnipotent_mem_unipotentRadical b), canonicalLift_siegelUnipotent hL, canonicalLift_siegelUnipotent hL]
theorem unipotentLift_zero_eq_one : M.nt 0 = 1 := by simpa using unipotentLift_add hL 0 0
theorem nn_add (du a b) : nn M du (a + b) = nn M du a * nn M du b := by
  cases du <;> simp [nn, unipotentLift_add hL, mul_assoc]
theorem nt_mul_mt_eq_mt_mul_nt_symC (a b) : M.nt b * M.mt a = M.mt a * M.nt (symCongruence (a⁻¹).val b) := by
  rw [← can_uniq hL (hL.2.2.1 _ (M.mt a)⁻¹ (hL.2.2.2.1 b)) (hL.2.2.2.1 (symCongruence (a⁻¹).val b))
    (by simp [M.proj_auxMap_eq, M.proj_unipotentLift, mul_assoc, siegelUnipotent_mul_siegelLevi]) (by rw [M.proj_unipotentLift]; exact ι_nil true _)]
  group
theorem isLocallyConstant_apply_mul_nt {X : Type} {f : M.G → X} (h : IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}) (y) :
    IsLocallyConstant fun b => f (y * M.nt b) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun b₀ => ?_
  have c : Tendsto (fun b => nS (-b₀ + b)) (𝓝 b₀) (𝓝 1) :=
    (continuous_siegelUnipotent.comp (continuous_const.add continuous_id)).tendsto' b₀ _ (by simp)
  filter_upwards [c.eventually (ev_lift ((ev_f M h).and (hL.2.2.2.2.1 fun _ => 1).2))] with b ⟨hk, e, e'⟩
  have := e' (siegelUnipotent_mem_unipotentRadical _)
  rw [canonicalLift_siegelUnipotent hL] at this
  rw [← e (y * M.nt b₀), ← this, mul_assoc, ← unipotentLift_add hL, add_neg_cancel_left]
variable {du : Bool} {z : 𝔣.Z} {f : M.G → 𝔣.Fn} (hf : IsInducedSection M 𝔣 du z f)
include hf
theorem section_apply_mt_mul (a x) : f (M.mt a * x) =
    (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (((n : ℂ) + 1) / 2)) • rt (tw du a) (f x) := by
  simpa [unipotentLift_zero_eq_one hL] using hf.2.2.1 a 0 x
theorem vectorSection_integralLeviLift_mul {y c a} (h : IsGam M y c) (e : M.pr y = mS a) (ha : a ∈ IntegralGLSubgroup v (Fin n)) (x) :
    f (y * x) = c • rt (tw du a) (f x) := by
  obtain ⟨a', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · obtain rfl := siegelLevi_injective (M.proj_auxMap_eq _ ▸ e)
    simp [section_apply_mt_mul hL hf, norm_det_integralGLSubgroup ha]
  · obtain rfl := siegelLevi_injective (show mS a' = mS a by simpa [M.proj_auxMap_eq, M.metaplectic_pr_zz_eq_one] using e)
    simp [mul_assoc, hf.2.1, section_apply_mt_mul hL hf, norm_det_integralGLSubgroup ha]
theorem vectorSection_bigCell_mul_leviLift {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) (b x) : f ((w0 M)⁻¹ * M.nt b * (M.mt κ * x)) =
    M.γψ κ.val.det • rt (tw (!du) κ) (f ((w0 M)⁻¹ * M.nt (symCongruence (κ⁻¹).val b) * x)) := by
  have e : M.pr ((w0 M)⁻¹ * M.mt κ * (w0 M)⁻¹⁻¹) = mS (starGL κ) := by
    have := w0_conj (starGL κ)
    rw [starGL_starGL] at this
    simp only [map_mul, map_inv, metaplectic_pr_w0_eq, M.proj_auxMap_eq, inv_inv, mul_assoc _ (mS κ), ← this]; group
  have := vectorSection_integralLeviLift_mul hL hf (hL.2.2.2.2.2.2.2.2.2.1 _ _ _ _ perm_longWeyl_inv ⟨κ, Or.inl ⟨rfl, rfl⟩⟩ e) e
    (starGL_mem_integralGLSubgroup.2 hκ) ((w0 M)⁻¹ * M.nt (symCongruence (κ⁻¹).val b) * x)
  rw [show tw du (starGL κ) = tw (!du) κ by cases du <;> simp [tw]] at this
  rw [← this, mul_assoc, ← mul_assoc (M.nt b), nt_mul_mt_eq_mt_mul_nt_symC hL]; congr 1; group
theorem exists_vectorSection_mul_congruenceLeviLift : ∃ m, ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ y, f (y * M.mt κ) = M.γψ κ.val.det • f y := by
  have c : Tendsto (mS : GL (Fin n) (Fv F v) → _) (𝓝 1) (𝓝 1) := continuous_siegelLevi₂.tendsto' 1 _ (by simp)
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (c.eventually (ev_lift ((ev_f M hf.2.2.2).and hL.2.2.2.2.2.2.2.2.1)))
  refine ⟨m, fun κ hκ y => ?_⟩
  obtain ⟨hk, e, e'⟩ := hm κ hκ
  have p := M.projSection ⟨_, hk⟩
  obtain ⟨a, ⟨r, c⟩ | ⟨r, c⟩⟩ := e' κ rfl
  · obtain rfl : a = κ := siegelLevi_injective (by simpa [r, M.proj_auxMap_eq] using p)
    rw [← r, e, ← c, one_smul]
  · obtain rfl : a = κ := siegelLevi_injective (by simpa [r, M.proj_auxMap_eq, M.metaplectic_pr_zz_eq_one] using p)
    have := e y
    rw [r, ← mul_assoc, ← M.central, mul_assoc, hf.2.1] at this
    rw [← this, neg_eq_iff_eq_neg.1 c.symm]; simp
omit hf in
theorem w0_sq (hA : InAdm 𝔣) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ du z f, IsInducedSection M 𝔣 du z f → ∀ x,
    f (w0 M * x) = c • f ((w0 M)⁻¹ * x) := by
  let l : ∀ i, GL (𝔣.β.B i) (Fv F v) := fun i => -1
  choose χ h1 h2 using fun i => LB.sq_cen (𝔣.δ i) (hA i) (g := l i) fun h => by simp [l]
  have hQ : 𝔣.β.HasLeviComponent l (-1) := ⟨fun a b h => by
    have : a ≠ b := by rintro rfl; simp at h
    simp [this], fun i a b => by simp [l, Matrix.one_apply, Subtype.ext_iff]⟩
  have hK : (-1 : GL (Fin n) (Fv F v)) ∈ IntegralGLSubgroup v (Fin n) := mem_integralGLSubgroup.2 ⟨by simpa using IsIntegralMatrix₃.one.neg, by simpa using IsIntegralMatrix₃.one.neg⟩
  have e : M.pr (w0 M * w0 M) = mS (-1 : GL (Fin n) (Fv F v)) := Subtype.ext (by
    rw [map_mul, metaplectic_pr_w0_eq]; change (π0 n v).val * (π0 n v).val = _
    simp [π0_val, siegelLevi_val, fromBlocks_multiply, antidiagonal_val_mul_self])
  obtain ⟨c, hc, hc'⟩ : ∃ c, IsGam M (w0 M * w0 M) c ∧ ‖c‖ = 1 := by
    have := M.γψ_norm _ (det_ne (-1 : GL (Fin n) (Fv F v)))
    rcases M.eq_or_eq_central_mul_of_proj_eq (e.trans (M.proj_auxMap_eq _).symm) with r | r
    · exact ⟨_, ⟨_, Or.inl ⟨r, rfl⟩⟩, this⟩
    · exact ⟨_, ⟨_, Or.inr ⟨r, rfl⟩⟩, by rwa [norm_neg]⟩
  refine ⟨c * ∏ i, χ i, by simp [hc', h1], fun du z f hf x => ?_⟩
  have t : tw du (-1 : GL (Fin n) (Fv F v)) = -1 := by
    cases du
    · rfl
    · exact Units.ext (Matrix.ext fun i j => by simp [tw, starGL_val, Matrix.one_apply, eq_comm])
  rw [show w0 M * x = w0 M * w0 M * ((w0 M)⁻¹ * x) by group, vectorSection_integralLeviLift_mul hL hf hc e hK, t, mul_smul]
  congr 1; funext g
  rw [rightTranslate_apply₂, show g * -1 = -1 * g by simp, (Fam.mem_Pi.1 (hf.1 _)).2 l _ g hQ, Pi.smul_apply]
  have : ∀ i, ‖(l i).val.det‖ = 1 := fun i => by simp [l, det_neg]
  simp only [this, Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one, one_smul]
  induction f _ g using PiTensorProduct.induction_on with
  | smul_tprod c x => simp [h2, MultilinearMap.map_smul_univ, smul_comm c]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end

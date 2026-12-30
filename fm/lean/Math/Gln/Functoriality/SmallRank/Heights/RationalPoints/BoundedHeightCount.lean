import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
def hw (w : InfinitePlace F) (γ : Sp n F) : ℝ := matrixEntrySupNorm (spMap (re w) γ).val
def hv (v : Pl F) (γ : Sp n F) : ℝ := matrixEntrySupNorm (spMap (toV v) γ).val
theorem ht_eq (γ : Sp n F) : htA (ιG S0 γ) = (∏ w, hw w γ) * ((∏ v : S0, hv v.1 γ) * ∏ᶠ v : Pf F S0, hv v.1 γ) := by
  rw [← mul_assoc]; rfl
theorem inv_two_mul_le_hw (w : InfinitePlace F) (γ : Sp n F) : (2 * n : ℝ)⁻¹ ≤ hw w γ := by
  have := inv_card_le_glHeight (symplecticToGL (spMap (re w) γ))
  rwa [glHeight_symplecticToGL, show (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n by simp [two_mul]] at this
theorem one_le_hv (v : Pl F) (γ : Sp n F) : 1 ≤ hv v γ := by
  have := one_le_localHeightGL (symplecticToGL (spMap (toV v) γ))
  rwa [glHeight_symplecticToGL] at this
theorem hv_hasFiniteMulSupport (γ : Sp n F) : (fun v : Pf F S0 => hv v.1 γ).HasFiniteMulSupport :=
  (eventually_cofinite.1 (eventually_isIntegralMatrix_finiteAdeleEval (spMap (toFiniteAdelesAway F S0) γ).val)).subset fun _ h h' =>
    h (le_antisymm (integralMatrix_iff_mnorm_le_one.1 h') (one_le_hv _ _))
theorem abs_entry_le_infiniteHeight (w : InfinitePlace F) (γ : Sp n F) (i j) : |re w (γ.val i j)| ≤ hw w γ :=
  le_mnorm (spMap (re w) γ).val i j
theorem absv_sub_entry_le_height_mul (v : Pl F) (γ γ' : Sp n F) (i j) : finitePlaceNormalisedAbs v (γ.val i j - γ'.val i j) ≤ hv v γ * hv v γ' := by
  have a := one_le_hv v γ; have b := one_le_hv v γ'
  rw [finitePlaceNormalisedAbs, map_sub]
  exact norm_sub_le_of_le_local ((le_mnorm (spMap (toV v) γ).val i j).trans (le_mul_of_one_le_right (mnorm_nonneg' _) b))
    ((le_mnorm (spMap (toV v) γ').val i j).trans (le_mul_of_one_le_left (mnorm_nonneg' _) a))
theorem npos : (0 : ℝ) < 2 * n := by have := NeZero.pos n; positivity
theorem hw_pos_infinitePlace (w : InfinitePlace F) (γ : Sp n F) : 0 < hw w γ := (inv_pos.2 npos).trans_le (inv_two_mul_le_hw w γ)
theorem one_le_fin (γ : Sp n F) : 1 ≤ (∏ v : S0, hv v.1 γ) * ∏ᶠ v : Pf F S0, hv v.1 γ :=
  one_le_mul_of_one_le_of_one_le ((Finset.prod_const_one (s := Finset.univ)).ge.trans
    (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => one_le_hv _ _)) (one_le_finprod fun _ => one_le_hv _ _)
theorem hw_le_pow_mul_htA (w : InfinitePlace F) (γ : Sp n F) :
    hw w γ ≤ (2 * n : ℝ) ^ (Fintype.card (InfinitePlace F) - 1) * htA (ιG S0 γ) := by
  classical
  have h1 : ∏ _w' ∈ Finset.univ.erase w, (1 : ℝ) ≤ ∏ w' ∈ Finset.univ.erase w, (2 * n * hw w' γ) :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w' _ => by
      have := inv_two_mul_le_hw w' γ; rwa [inv_le_iff_one_le_mul₀' npos] at this
  rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have h2 := one_le_fin (S0 := S0) γ
  have h3 := hw_pos_infinitePlace w γ
  rw [ht_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  calc hw w γ = hw w γ * 1 * 1 := by ring
    _ ≤ hw w γ * _ * _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 h3.le) h2 zero_le_one
      (mul_nonneg h3.le (zero_le_one.trans h1))
    _ = _ := by ring
theorem sep (w : InfinitePlace F) : ∃ c : ℝ, 0 < c ∧ ∀ (γ γ' : Sp n F) i j, γ.val i j ≠ γ'.val i j →
    1 ≤ |re w (γ.val i j) - re w (γ'.val i j)| * (c * (htA (ιG S0 γ) * htA (ιG S0 γ'))) := by
  classical
  have hn := npos (n := n)
  refine ⟨(4 * n) ^ (Fintype.card (InfinitePlace F) - 1) * (2 * n) ^ 2, by
    have := NeZero.pos n; positivity, fun γ γ' i j h => ?_⟩
  have hx := sub_ne_zero.2 h
  set x := γ.val i j - γ'.val i j with hxd
  have e := semilocalAbs_mul_finiteAbs_eq_one (S0 := S0) hx
  have a0 : ∀ v, 0 ≤ finitePlaceNormalisedAbs v x := fun _ => norm_nonneg _
  have h1 : finiteAbsAway S0 x ≤ (∏ᶠ v : Pf F S0, hv v.1 γ) * ∏ᶠ v : Pf F S0, hv v.1 γ' := by
    rw [← finprod_mul_distrib (hv_hasFiniteMulSupport γ) (hv_hasFiniteMulSupport γ')]
    have fi := finiteAdelicAbs_fin ((IsUnit.mk0 x hx).map (toFiniteAdelesAway F S0))
    simp only [finiteAdeleEval_toFiniteAdelesAway] at fi
    exact finprod_le_finprod₀ (f := fun v : Pf F S0 => finitePlaceNormalisedAbs v.1 x) fi (fun _ => a0 _)
      ((hv_hasFiniteMulSupport γ).mul (hv_hasFiniteMulSupport γ')) fun v => absv_sub_entry_le_height_mul _ _ _ _ _
  have h2 : ∏ v ∈ S0, finitePlaceNormalisedAbs v x ≤ (∏ v : S0, hv v.1 γ) * ∏ v : S0, hv v.1 γ' := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S0]
    exact Finset.prod_le_prod₀ (fun _ _ => a0 _) fun v _ => absv_sub_entry_le_height_mul _ _ _ _ _
  have k : ∀ w' (δ : Sp n F), 1 ≤ 2 * n * hw w' δ := fun w' δ => by
    have := inv_two_mul_le_hw w' δ; rwa [inv_le_iff_one_le_mul₀' npos] at this
  have h3 : ∏ w' ∈ Finset.univ.erase w, w' x ≤ ∏ w' ∈ Finset.univ.erase w, (4 * n * (hw w' γ * hw w' γ')) :=
    Finset.prod_le_prod₀ (fun w' _ => apply_nonneg _ _) fun w' _ => by
      rw [← abs_re, hxd, map_sub]
      have := abs_entry_le_infiniteHeight w' γ i j; have := abs_entry_le_infiniteHeight w' γ' i j
      have := mul_le_mul_of_nonneg_left (k w' γ) (hw_pos_infinitePlace w' γ').le
      have := mul_le_mul_of_nonneg_left (k w' γ') (hw_pos_infinitePlace w' γ).le
      refine (abs_sub _ _).trans ?_
      linarith
  rw [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.prod_mul_distrib] at h3
  rw [absR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), ← abs_re] at e
  rw [← map_sub, ← hxd, ht_eq, ht_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ (fun w => hw w γ') (Finset.mem_univ w)]
  have p1 : 0 ≤ ∏ w' ∈ Finset.univ.erase w, w' x := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  have p2 : 0 ≤ ∏ v ∈ S0, finitePlaceNormalisedAbs v x := Finset.prod_nonneg fun _ _ => a0 _
  have p3 := (finiteAbs_pos (S0 := S0) hx).le
  have h4 := one_le_mul_of_one_le_of_one_le (k w γ) (k w γ')
  have h5 := mul_le_mul (mul_le_mul (mul_le_mul h3 h2 p2 (p1.trans h3)) h1 p3
    (mul_nonneg (p1.trans h3) (p2.trans h2))) h4 zero_le_one
    (mul_nonneg (mul_nonneg (p1.trans h3) (p2.trans h2)) (p3.trans h1))
  have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (re w x))
  refine le_of_eq_of_le ?_ (h6.trans_eq (by ring))
  exact e.symm.trans (by ring)
theorem northcott : ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ A : ℝ, 1 ≤ A → {γ : Sp n F | htA (ιG S0 γ) ≤ A}.Finite ∧
    (Set.ncard {γ : Sp n F | htA (ιG S0 γ) ≤ A} : ℝ) ≤ C * A ^ e := by
  classical
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨c, hc, hs⟩ := sep (S0 := S0) (n := n) w
  set c' := (2 * n : ℝ) ^ (Fintype.card (InfinitePlace F) - 1) with hc'
  have c'0 : 0 ≤ c' := by positivity
  set e := Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))
  refine ⟨(2 * (c' * c) + 3) ^ e, 3 * e, by positivity, fun A hA => ?_⟩
  set K := ⌈c' * c * A ^ 3⌉₊ with hK
  let φ : Sp n F → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) → ℤ := fun γ p => ⌊re w (γ.val p.1 p.2) * (c * A ^ 2)⌋
  let T := Fintype.piFinset fun _ : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) => Finset.Icc (-K : ℤ) K
  have m : Set.MapsTo φ {γ | htA (ιG S0 γ) ≤ A} T := fun γ hγ => by
    refine Fintype.mem_piFinset.2 fun p => ?_
    have h1 : |re w (γ.val p.1 p.2) * (c * A ^ 2)| ≤ K := by
      rw [abs_mul, abs_of_pos (show 0 < c * A ^ 2 by positivity)]
      refine le_trans ?_ (Nat.le_ceil _)
      refine (mul_le_mul_of_nonneg_right ((abs_entry_le_infiniteHeight w γ _ _).trans ((hw_le_pow_mul_htA (S0 := S0) w γ).trans
        (mul_le_mul_of_nonneg_left hγ c'0))) (by positivity)).trans_eq (by ring)
    rw [abs_le] at h1
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast h1.1),
      by exact_mod_cast (Int.floor_le _).trans h1.2⟩
  have inj : Set.InjOn φ {γ | htA (ιG S0 γ) ≤ A} := fun γ hγ γ' hγ' h => by
    by_contra hne
    obtain ⟨i, j, hij⟩ : ∃ i j, γ.val i j ≠ γ'.val i j := by
      by_contra hh; push Not at hh; exact hne (Subtype.ext (Matrix.ext hh))
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h (i, j))
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < c * A ^ 2 by positivity)] at h1
    have h2 : htA (ιG S0 γ) * htA (ιG S0 γ') ≤ A ^ 2 := by
      rw [sq]; exact mul_le_mul hγ hγ' (htA_pos _).le (by linarith)
    have := (hs γ γ' i j hij).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc.le) (abs_nonneg _))
    exact absurd h1 (not_lt.2 this)
  refine ⟨Set.Finite.of_injOn m inj T.finite_toSet, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn φ m inj T.finite_toSet
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    show (K : ℤ) + 1 - -K = (2 * K + 1 : ℕ) by push_cast; ring, Int.toNat_natCast] at h1
  have h2 : (K : ℝ) < c' * c * A ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
  refine (Nat.cast_le.2 h1).trans ?_
  rw [pow_mul, ← mul_pow]; push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
end SymplecticTransfer.HeightCountXiIntegral
namespace SymplecticTransfer
open HeightCountXiIntegral AdelicSymplecticBasics
theorem tCount : TCount := by
  intro F _ _ _ S0 n Ω hΩ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 0, fun g x => ⟨Set.toFinite _, ?_⟩⟩
    rw [Real.rpow_zero, mul_one, Nat.cast_le_one]
    exact Set.ncard_le_one_of_subsingleton _
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, e, hC, h⟩ := northcott (F := F) (S0 := S0) (n := n)
  obtain ⟨B, hB⟩ := htA_bdd hΩ
  set P := (2 * n : ℝ) ^ Fintype.card (InfinitePlace F)
  have P0 : 0 ≤ P := by positivity
  refine ⟨C * (1 + P ^ 3 * B ^ 2) ^ e, (2 * e : ℕ), fun g x => ?_⟩
  have g0 := htA_pos g
  rcases Set.eq_empty_or_nonempty {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} with h0 | ⟨γ0, h0⟩
  · rw [h0]; exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.cast_zero]; positivity⟩
  have g1 : 1 ≤ (1 + htA g) ^ 2 := one_le_pow₀ (by linarith)
  have q0 : 0 ≤ P ^ 3 * B ^ 2 := by positivity
  obtain ⟨f, hf⟩ := h ((1 + P ^ 3 * B ^ 2) * (1 + htA g) ^ 2)
    (one_le_mul_of_one_le_of_one_le (by linarith) g1)
  have m : Set.MapsTo (· * γ0⁻¹) {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω}
      {γ | htA (ιG S0 γ) ≤ (1 + P ^ 3 * B ^ 2) * (1 + htA g) ^ 2} := fun γ hγ => by
    have e1 : ιG S0 (γ * γ0⁻¹) = g * ((g⁻¹ * ιG S0 γ * x) * (g⁻¹ * ιG S0 γ0 * x)⁻¹) * g⁻¹ := by
      rw [ιG_mul, ιG_inv]; group
    have b1 := hB _ hγ
    have b2 := hB _ h0
    simp only [Set.mem_ofPred_eq, e1]
    generalize g⁻¹ * ιG S0 γ * x = a at b1
    generalize g⁻¹ * ιG S0 γ0 * x = b at b2
    have k1 : htA (a * b⁻¹) ≤ P * (B * B) := (htA_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [htA_inv]; exact mul_le_mul b1 b2 (htA_pos _).le ((htA_pos _).le.trans b1)) P0)
    have k2 : htA (g * (a * b⁻¹)) ≤ P * (htA g * (P * (B * B))) := (htA_mul _ _).trans (by gcongr)
    have k3 : htA (g * (a * b⁻¹) * g⁻¹) ≤ P * (P * (htA g * (P * (B * B))) * htA g) :=
      (htA_mul _ _).trans (by rw [htA_inv]; gcongr)
    refine k3.trans ?_
    calc _ = P ^ 3 * B ^ 2 * htA g ^ 2 := by ring
      _ ≤ _ := by gcongr <;> linarith
  have inj := (mul_left_injective γ0⁻¹).injOn (s := {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω})
  refine ⟨Set.Finite.of_injOn m inj f, (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn _ m inj f)).trans
    (hf.trans_eq ?_)⟩
  rw [Real.rpow_natCast, mul_pow, pow_mul, mul_assoc]
end SymplecticTransfer
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
variable {H : Type} [Group H] [TopologicalSpace H] (σ : URep H)
theorem continuous_rep_action_uncurry : Continuous fun p : σ.E × H => σ.ρ p.2 p.1 :=
  continuous_prod_of_continuous_lipschitzWith (fun p : σ.E × H => σ.ρ p.2 p.1) 1
    (fun x => σ.cont x) fun g => (σ.ρ g).lipschitz
theorem exists_nhd (V : Submodule ℂ σ.E) [FiniteDimensional ℂ V] :
    ∀ᶠ g in 𝓝 (1 : H), ∀ y ∈ V, ‖σ.ρ g y - y‖ ≤ ‖y‖ / 2 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
  have c : Continuous fun p : H × V => ‖σ.ρ p.1 p.2.1 - p.2.1‖ :=
    (((continuous_rep_action_uncurry σ).comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have := hK.eventually_forall_of_forall_eventually (x₀ := (1 : H))
    (P := fun g y => ‖σ.ρ g y.1 - y.1‖ < 1 / 2) fun y _ =>
      (isOpen_lt c continuous_const).mem_nhds (by simp)
  filter_upwards [this] with g hg y hy
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
  have h1 := hg ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, V.smul_mem _ hy⟩ (by
    simp [norm_smul, hn.ne'])
  simp only [map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
  rw [inv_mul_lt_iff₀ hn] at h1
  linarith
theorem fix_of_small {j : H} {u : σ.E}
    (h : ∀ k : ℕ, ‖σ.ρ (j ^ k) (σ.ρ j u - u) - (σ.ρ j u - u)‖ ≤ ‖σ.ρ j u - u‖ / 2) : σ.ρ j u = u := by
  set y := σ.ρ j u - u with hy
  have k1 : ∀ N : ℕ, ‖σ.ρ (j ^ N) u - u - (N : ℂ) • y‖ ≤ N * (‖y‖ / 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e : σ.ρ (j ^ (N + 1)) u - u - ((N + 1 : ℕ) : ℂ) • y =
          (σ.ρ (j ^ N) u - u - (N : ℂ) • y) + (σ.ρ (j ^ N) y - y) := by
        rw [pow_succ, map_mul, hy, map_sub]; push_cast; rw [add_smul, one_smul]
        simp only [LinearIsometryEquiv.coe_mul, Function.comp]; abel
      rw [e]; refine (norm_add_le _ _).trans ?_
      have := h N; push_cast; linarith
  have k2 : ∀ N : ℕ, N * (‖y‖ / 2) ≤ 2 * ‖u‖ := fun N => by
    have a1 := k1 N
    have a2 : ‖σ.ρ (j ^ N) u - u‖ ≤ 2 * ‖u‖ := (norm_sub_le _ _).trans (by simp [two_mul])
    have a3 := norm_sub_norm_le ((N : ℂ) • y) (σ.ρ (j ^ N) u - u)
    rw [norm_sub_rev ((N : ℂ) • y), norm_smul, Complex.norm_natCast] at a3
    linarith
  by_contra hne
  have hp : 0 < ‖y‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖u‖ / (‖y‖ / 2))
  rw [div_lt_iff₀ hp] at hN
  exact absurd (k2 N) (not_le.2 hN)
def stabU (u : σ.E) : Subgroup H where
  carrier := {g | σ.ρ g u = u}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul]; simp [ha, hb]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [map_inv]; simp
end SymplecticTransfer.HeightCountXiIntegral
namespace SymplecticTransfer
open HeightCountXiIntegral
theorem tSm : TSm := by
  intro F _ _ n v σ u
  constructor
  · intro hf
    let V := Submodule.span ℂ ((fun k => σ.ρ k u) '' (Kv n v : Set _))
    have : FiniteDimensional ℂ V := hf
    obtain ⟨m, hm⟩ := exists_Kvc (exists_nhd σ V)
    refine Subgroup.isOpen_mono (H₁ := Kvc n v m) (H₂ := stabU σ u) (fun j hj => ?_) (Kvc_open m)
    refine fix_of_small σ fun k => hm _ (pow_mem hj k) _ (V.sub_mem ?_ ?_)
    · exact Submodule.subset_span ⟨j, Kvc_le m hj, rfl⟩
    · exact Submodule.subset_span ⟨1, one_mem _, by simp⟩
  · intro ho
    obtain ⟨T, -, hT⟩ := cover_cosets (J := stabU σ u) ho (isCompact_integralSp (n := n) (v := v))
    refine FiniteDimensional.span_of_finite ℂ ((T.finite_toSet.image fun t => σ.ρ t u).subset ?_)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨t, ht, h⟩ := hT k hk
    refine ⟨t, ht, ?_⟩
    have h' : σ.ρ (t⁻¹ * k) u = u := h
    conv_lhs => rw [← h']
    rw [map_mul, map_inv]; simp
end SymplecticTransfer
end
end

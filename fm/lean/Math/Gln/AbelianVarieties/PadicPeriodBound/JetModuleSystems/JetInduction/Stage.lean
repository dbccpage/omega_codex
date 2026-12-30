import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.MeanZero
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.Renamings


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
variable {A : Arith} {dg : Degree A} {C w : ℕ} (𝒮 : PrimeJetSystems A w) {𝒬 : Finset Nat.Primes} (h7 : ∀ q : 𝒬, 7 ≤ q.1.1) (a T : ℝ)
def StageReadingCondition (j : ℕ) (V : NameSampleSpace → ℤ) (f : 𝒬 → ℝ) (y : A.M.F) : Prop := ∀ (q : 𝒬) E, JetTheory.Unif E →
  pr (fun ω => E ω ≠ JetTheory.rs _ V ω) ≤ (q.1.1 : ℝ)⁻¹ → dist (A.reduceFiltration q y) (z1 (𝒮 q (h7 q)).1 a T j E) ≤ f q
variable (dg) in
def StageHypothesis (j β : ℕ) (H R ε : ℝ) : Prop := ∀ (_ : NeZero β) (X : NameSampleSpace → ZMod β), JetTheory.Unif X →
  ∃ y I f, Lo dg I H R y ∧ y.mean = 0 ∧ L2 f ε ∧ StageReadingCondition 𝒮 h7 a T j (iv X) f y
variable {𝒮 h7 a T}
theorem renaming_smul_singleJetSum (Z : JetSumStatement) {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {j E} (u : JetTheory.Unif E) (g : Ren) :
    g • z1 𝒥 a T j E = z1 𝒥 a T j (variableMap₂ g E) := (Z.2 _ _ _ 𝒥 a T).eqv _ _ g (ui (unif_equiv u (Equiv.funUnique Unit _).symm))
theorem StageReadingCondition.mv (Z : JetSumStatement) (k : HeightReductionLaws dg C) {j V f y} (h : StageReadingCondition 𝒮 h7 a T j V f y) (l : Loc V) (g : Ren) : StageReadingCondition 𝒮 h7 a T j (variableMap₂ g V) f (g • y) := fun q E u p => by
  have u' := u.variableMap₃ g⁻¹
  rw [← varMove_varMove_inv g E] at p ⊢
  rw [k.red_rn, ← renaming_smul_singleJetSum Z u', _root_.dist_smul]
  exact h q _ u' ((parts_lemma122 g u'.1 (l.comp _)).symm.trans_le p)
theorem pr2 {P B B' : NameSampleSpace → Prop} {μ μ' : ℝ} (b : pr B ≤ μ) (b' : pr B' ≤ μ') (h : ∀ ω, ¬B ω → ¬B' ω → ¬P ω) : pr P ≤ μ + μ' :=
  (Vars.prob_le_add₃ h).trans (add_le_add b b')
theorem g_sum {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) (c : ℝ≥0) (u : ℕ → W.M.F) (N : ℕ) :
    g • JetTheory.boxSum u N = JetTheory.boxSum (fun i => g • u i) N ∧ JetTheory.boxSum (fun i => c • u i) N = c • JetTheory.boxSum u N := by
  induction N with
  | zero => exact ⟨W.mv_zero g, (HCone.smul_zero c).symm⟩
  | succ N ih => exact ⟨(W.mv_box g _ _).trans (congrArg (· ⊞₂ _) ih.1), (congrArg (· ⊞₂ _) ih.2).trans (smul_box c _ _).symm⟩
structure StageInvariantBounds (C w Q N : ℕ) (r : ℝ≥0) (t S K σ : ℝ) : Prop where
  Q4 : 4 ≤ Q
  N0 : 0 < N
  NQ : N + 1 ≤ Q
  r3 : 3 ≤ r
  rS : ((r : ℝ) ^ 3) ^ C ≤ S ∧ (r : ℝ) ^ 3 ≤ S ∧ C ≤ S ∧ K + 1 ≤ S ∧ N ≤ S ∧ w ≤ (r : ℝ) ^ 3
  K0 : 0 < K
  tl : 4 * (w * t) ≤ r
  σ0 : 0 ≤ σ ∧ w ^ 2 * t / N ≤ σ ^ 2
  h1 : 16 * (2 * √(3 * (Q : ℝ)⁻¹ ^ 8) + 3 * (Q : ℝ)⁻¹ ^ 8 * w * t) ≤ (Q : ℝ)⁻¹ ^ 2
  h2 : 16 * (2 * √(3 * (Q : ℝ)⁻¹) + 3 * (Q : ℝ)⁻¹ * w * t) ≤ 1 ^ 2
set_option maxHeartbeats 600000 in
theorem stage (Tl : BasicLawsStatement) (Z : JetSumStatement) (k : HeightReductionLaws dg C) [Nonempty 𝒬] {Q N d v₀ ν n j β : ℕ} {r : ℝ≥0} {t S K σ H ρ : ℝ} {ε : ℕ → ℝ} (nu : StageInvariantBounds C w Q N r t S K σ)
    (hq : ∀ q : 𝒬, Q ≤ q.1.1 ∧ q.1.1 ≤ Q ^ 2 ∧ Real.log q.1.1 ≤ t) (TQ : 2 * T ≤ Q) (hj : j ≤ w) (wd : w ≤ d) (dQ : d + 1 ≤ Q) (nQ : n < Q)
    (hv : 2 * (Q ^ (2 * w + 22)) ^ 2 ≤ v₀) (b₁ : v₀ ^ (d + 1) ≤ β) (b₂ : β ≤ (v₀ + 1) ^ (d + 1)) (H1 : 1 ≤ H) (nH : Real.log (n + 1) ^ 2 ≤ H)
    (vH : n * Real.log (v₀ + n + 1) ≤ H) (hc : S ^ (C * N + (C + 3 + w)) * H ≤ 𝒬.card) (hρ : ρ * √(ν / (n + 1)) ≤ 1)
    (cv : ∀ (q : 𝒬) (G : NameSampleSpace → MM d → _), JetTheory.Unif G → Cv (zj (𝒮 q (h7 q)).1 a T j G) ν 1 2 ρ)
    (ih : ∀ i < j, StageHypothesis dg 𝒮 h7 a T (j - i) (v₀ * (Q ^ (2 * w + 22)) ^ (d - i)) H (r ^ 3) (ε i)) :
    StageHypothesis dg 𝒮 h7 a T j β (S ^ (C * N + (C + 3 + w)) * H) (r ^ 3) ((1 + K⁻¹) * (2 + ∑ i ∈ Finset.range j, ε i + 4) + (6 + σ)) := by
  intro _ Y uY
  obtain ⟨Q4, N0, NQ, r3, ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩, K0, tl, σ0, h1, h2⟩ := nu
  have : NeZero N := ⟨N0.ne'⟩
  have v0 : 0 < v₀ := lt_of_lt_of_le (by positivity) hv
  let m : Fin (d + 1) ⊕ Fin N × Fin d → ℕ := Sum.elim (fun i => v₀ * (Q ^ (2 * w + 22)) ^ (d - i)) fun _ => Q ^ (2 * w + 10)
  have : ∀ α, NeZero (m α) := Sum.rec (fun _ => ⟨by simp only [m, Sum.elim_inl]; positivity⟩) fun _ => ⟨by simp only [m, Sum.elim_inr]; positivity⟩
  obtain ⟨X₀, u, -⟩ := exists_indep (∀ α, ZMod (m α)) uY.1
  let X : ∀ α, NameSampleSpace → ZMod (m α) := fun α ω => X₀ ω α
  have uX := fun α => (unif_pi_iff (E := X)).1 u |>.1 α
  have lX : Loc (vec X) := u.1.comp fun x α => ((x α).val : ℤ)
  have o : ∀ i < j, (Fin.ofNat (d + 1) i : ℕ) = i := fun i l => Nat.mod_eq_of_lt (by omega)
  have ih' : ∀ i < j, StageHypothesis dg 𝒮 h7 a T (j - i) (m (.inl (Fin.ofNat _ i))) H (r ^ 3) (ε i) := fun i l => by simp only [m, Sum.elim_inl, o i l]; exact ih i l
  choose! x J f lo _ l2 rf using fun i l => ih' i l _ _ (uX (.inl (Fin.ofNat _ i)))
  obtain ⟨I₀, d₀⟩ := id lX
  let I := I₀ ∪ (Finset.range j).biUnion J
  have dI : DependsOn (vec X) (I : Set Name) := d₀.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have r2 : (2 : ℝ) ≤ r ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_three (show (3 : ℝ) ≤ r from r3) 3)
  have S1 : 1 ≤ S := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → S ^ a * H ≤ S ^ b * H := fun h => by gcongr
  have e₁ : ((r : ℝ) ^ 3) ^ (C * j) * H ≤ S ^ w * H := le_trans (by rw [pow_mul]; gcongr) (pw hj)
  have HH : H ≤ S ^ w * H := by simpa using pw w.zero_le
  obtain ⟨x₁, lo₁, L₁⟩ := sum (I := I) k h7 r2 (le_trans (by exact_mod_cast hj) s₆) H1 (fun i l => k.lo_mono _ _ _ _ _ _ _ ((Finset.subset_biUnion_of_mem J
    (Finset.mem_range.2 l)).trans Finset.subset_union_right) le_rfl le_rfl (lo i l)) (e₁.trans ((pw (by omega)).trans hc))
  choose E uE pE using fun q : 𝒬 => hat (X := X) Q4 dQ NQ hv (fun _ => rfl) (fun _ => rfl) u (q.1.1 ^ w) (by rw [pow_mul]; exact Nat.pow_le_pow_left (hq q).2.1 _)
  choose g rg pg using fun s : Fin (n + 1) => exists_renaming_taylorShift (X := X) Q4 dQ NQ (fun _ => rfl) u dI (s := 0 + s) (by have := s.2; omega)
  have uG : ∀ q, JetTheory.Unif fun ω α => E q ω (.inl α) := fun q =>
    unif_hom (uE q) (AddMonoidHom.mk' (· ∘ Sum.inl) fun _ _ => rfl) Sum.inl_injective.surjective_comp_right
  have pE' : ∀ q (g : Ren), pr (fun ω => variableMap₂ g (E q) ω ≠ fun α => (variableMap₂ g (vec X) ω α : ZMod _)) ≤ _ := fun q g =>
    (parts_lemma122 g (uE q).1 (lX.comp fun x α => (x α : ZMod _))).trans_le (pE q)
  have Z' := fun q : 𝒬 => Z.2 _ _ _ (𝒮 q (h7 q)).1 a T
  have Tq : ∀ q : 𝒬, 2 * T ≤ q.1.1 := fun q => TQ.trans (Nat.cast_le.2 (hq q).1)
  have Q' : (4 : ℝ) ≤ Q := by exact_mod_cast Q4
  have i1 : (Q : ℝ)⁻¹ ≤ 4⁻¹ := by gcongr
  have i0 : 0 ≤ (Q : ℝ)⁻¹ := by positivity
  have i8 : (Q : ℝ)⁻¹ ^ 8 ≤ (Q : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one i0 (by linarith) (by norm_num)
  have iq : ∀ q : 𝒬, (Q : ℝ)⁻¹ ^ 2 ≤ (q.1.1 : ℝ)⁻¹ ∧ (q.1.1 : ℝ)⁻¹ ≤ (Q : ℝ)⁻¹ := fun q =>
    ⟨by rw [inv_pow]; exact inv_anti₀ (Nat.cast_pos.2 q.1.2.pos) (by exact_mod_cast (hq q).2.1), inv_anti₀ (by linarith) (Nat.cast_le.2 (hq q).1)⟩
  have i2 : (Q : ℝ)⁻¹ ^ 8 + (Q : ℝ)⁻¹ ^ 8 ≤ (Q : ℝ)⁻¹ ^ 2 := by nlinarith [sq_nonneg (Q : ℝ)⁻¹]
  have e₂ : S ^ (C + 3) * (S ^ w * H) = S ^ (C + 3 + w) * H := by ring
  have bj := fun (q : 𝒬) v => bijective_intVandermonde (q := q) (nQ.trans_le (hq q).1) v
  have en : ∀ v ≤ v₀, Ent (S ^ w * H) (vz n v) := fun v l a b => (entries_intVandermonde_le v a b).trans (Real.exp_le_exp.2 (le_trans (by gcongr) (vH.trans HH)))
  obtain ⟨s, y, lo₂, L₂⟩ := grade Tl k h7 K0 (r2.trans s₂) s₃ s₄ (H1.trans HH) (nH.trans HH) (en 0 v0.le) (en v₀ le_rfl) (e₂ ▸ (pw (by omega)).trans hc)
    (fun q => ⟨bj q 0, bj q v₀⟩) (k.lo_mono _ _ _ _ _ _ _ le_rfl e₁ s₁ lo₁) rg (L₁.add (L2.sum j l2)) (fun q s => by
      rw [polyJetSum_eq_taylorShift (Z' q) (uG q) hj, ← boxSum_eq_boxJetSum (Z' q) (unif_taylorShift (uG q) _) hj (by omega) (Tq q)]
      refine (dist_triangle _ (g s • _) _).trans (add_le_add (_root_.dist_smul _ _ _).le ?_)
      rw [(g_sum _ 1 _ _).1]
      refine (sum_lip _ _ _).trans (Finset.sum_le_sum fun i l => ?_)
      rw [← k.red_rn]
      refine (rf i (Finset.mem_range.1 l)).mv Z k (lX.comp fun x => x _) _ q _ (unif_at (unif_taylorShift (uG q) _) _)
        ((pr2 (pE q) (pg s) fun ω a b => not_not.2 ?_).trans (i2.trans (iq q).1))
      rw [not_not.1 a, ← intCast_taylorShift_mulVec, ← not_not.1 b]; rfl)
    fun q => (vandermonde_shift_distance_le (cv q _ (unif_M (uG q))) (bj q 0) (bj q v₀)).trans (by linarith)
  have sQ : (s : ℕ) ≤ Q := by have := s.2; omega
  choose h rh ph using exists_renaming_add_linearFactor (X := X) Q4 dQ NQ hv (fun _ => rfl) (fun _ => rfl) u dI sQ
  obtain ⟨g', pg'⟩ := exists_renaming_taylorShift_value (X := X) Q4 dQ hv (fun _ => rfl) u sQ b₁ b₂ uY
  have e₃ : S ^ (C * N) * (S ^ (C + 3) * (S ^ w * H)) = S ^ (C * N + (C + 3 + w)) * H := by ring
  obtain ⟨x₂, lo₃, L₃⟩ := sum (y := fun i => (N : ℝ≥0)⁻¹ • h (Fin.ofNat _ i) • y) k h7 (r2.trans s₂) s₅ (e₂ ▸ (H1.trans HH).trans (pw (by omega)))
    (fun i _ => k.lo_smul _ _ _ _ _ (r2.trans s₂) (inv_le_one_of_one_le₀ (by exact_mod_cast N0)) (k.lo_rn _ _ _ _ _ (rh _) lo₂)) (e₃ ▸ hc)
  obtain ⟨I', lo₄⟩ := k.lo_any _ _ _ g' _ lo₃
  obtain ⟨y', lo₅, m0, hy⟩ := norm k lo₄ r3
  refine ⟨y', I', _, e₃ ▸ lo₅, m0, ((L₂.add L₃).add (L2.const (ε := 4 + σ) (by linarith))).mono (by linarith) fun q =>
    ⟨by have := σ0.1; positivity, le_rfl⟩, fun q F uF pF => ?_⟩
  have lq := (hq q).2.2
  have t0 := (Real.log_natCast_nonneg _).trans lq
  obtain ⟨n₁, n₂, -, n₃⟩ := (Z' q).nrm_le (fun _ : Unit => j) (fun _ => F) (ui (unif_equiv uF (Equiv.funUnique Unit _).symm))
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le three_pos (show (3 : ℝ) ≤ r from r3)
  have c₁ : dist (z1 _ a T j F) ((z1 _ a T j F).clip r) ≤ 1 := (n₃ r r0).trans ((div_le_one r0).2 (le_trans (by
    gcongr; refine n₁.trans ?_; gcongr; simpa) tl))
  obtain ⟨uU, c₂⟩ := dist_mean_coeffJetSum_sq_le (Z' q) (uE q) hj (Tq q) (((v₀ + s : ℕ) : ℤ) : ZMod _) fun _ _ => rfl
  replace c₂ := (abs_le_of_sq_le_sq' (c₂.trans (le_trans (by gcongr) σ0.2)) σ0.1).2
  have u₀ := unif_at (unif_taylorShift (uG q) (((v₀ + s : ℕ) : ℤ) : ZMod _)) 0
  have c₃ := (abs_le_of_sq_le_sq' (((Z' q).hat j _ _ (3 * (Q : ℝ)⁻¹) (u₀.variableMap₃ g') uF ((pr2 (pr2 (P := fun ω => _ ≠ JetTheory.rs _ (iv Y) ω) (pE' q g') pg'
    fun ω a b => not_not.2 (by rw [JetTheory.rs, ← not_not.1 b, intCast_taylorShift_mulVec]; exact congrArg (fun x => (tm _ _ *ᵥ fun α => x (.inl α)) 0) (not_not.1 a))) pF
    fun ω a b => not_not.2 ((not_not.1 a).trans (not_not.1 b).symm)).trans (by linarith [(iq q).1, (iq q).2]))).trans (le_trans (by gcongr) h2)) zero_le_one).2
  rw [← renaming_smul_singleJetSum Z u₀] at c₃
  have c₄ := lipschitz_dist_sN_le_of_dist_le (fun i => h (Fin.ofNat _ i) • A.reduceFiltration q y) _ N (add_nonneg dist_nonneg zero_le_one) fun i _ =>
    (dist_triangle _ _ _).trans (add_le_add (_root_.dist_smul _ _ (boxJetSum (𝒮 q (h7 q)).1 a T j _)).le (by
      rw [boxJetSum, (Z' q).eqv _ _ _ (ui (unif_taylorShift (uG q) (((v₀ + s : ℕ) : ℤ) : ZMod _)))]
      refine (dist_coeffJetSum_le_of_prob_ne (j := j) (Z' q) ((unif_taylorShift (uG q) _).variableMap₃ _) (uU (Fin.ofNat _ i)) (m := 3 * (Q : ℝ)⁻¹ ^ 8) ((pr2 (pr2 (P := fun ω => _ ∨ _) (pE' q (h (Fin.ofNat _ i))) (ph (Fin.ofNat _ i))
        fun _ a b => not_or.2 ⟨a, b⟩) (pE q) fun ω a b => not_not.2 (congrArg (tm _ _ *ᵥ ·) (funext fun α => ?_))).trans (by linarith)) i0
        (le_trans (by gcongr) h1)).trans ?_
      · rw [not_not.1 b, Pi.add_apply, ← intCast_linearFactor, ← Int.cast_add]
        exact (congrFun (not_not.1 (not_or.1 a).1) _).trans (congrArg _ (congrFun (not_not.1 (not_or.1 a).2) α))
      · exact mul_inv_le_one_of_le₀ (by exact_mod_cast dQ) (by linarith)))
  have c₅ := hy q _ n₂
  have e : ∀ c x, A.reduceFiltration q (c • x) = (c : ℝ≥0) • A.reduceFiltration q x := fun c x => Fil.mapVal_smul _ _ _ c x
  simp only [e, k.red_rn, (g_sum 1 _ _ _).2, polyJetSum_eq_taylorShift (Z' q) (uG q) hj] at c₅ ⊢
  have c₆ := (dist_triangle (g' • A.reduceFiltration q x₂) _ _).trans (add_le_add ((_root_.dist_smul _ _ _).trans_le
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl c₄) c₂))) c₃)
  rw [sN] at c₆
  refine c₅.trans ((add_le_add (add_le_add le_rfl c₆) c₁).trans_eq ?_)
  ring
end G

end JetModuleSystems.U

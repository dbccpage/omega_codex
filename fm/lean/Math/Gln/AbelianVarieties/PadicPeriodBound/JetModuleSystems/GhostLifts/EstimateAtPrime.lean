import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.DistanceReduction
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset
section
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]
theorem lipschitz_dist_boxSum_le_sum (u v : ℕ → X) (n : ℕ) {e : ℕ → ℝ} (h : ∀ i < n, dist (u i) (v i) ≤ e i) :
    dist (JetTheory.boxSum u n) (JetTheory.boxSum v n) ≤ ∑ i ∈ range n, e i := by
  induction n with
  | zero => simp [JetTheory.boxSum]
  | succ n ih => rw [sum_range_succ]; exact (dist_box _ _ _ _).trans (add_le_add (ih fun i l => h i (by omega)) (h n n.lt_succ_self))
theorem boxSum_congr_of_lt {u v : ℕ → X} {n : ℕ} (h : ∀ i < n, u i = v i) : JetTheory.boxSum u n = JetTheory.boxSum v n :=
  dist_le_zero.1 ((lipschitz_dist_boxSum_le_sum u v n (e := 0) fun i l => by simp [h i l]).trans (by simp))
theorem boxSum_mem_flatCone_and_inner_eq_sum {𝒦 : Set X} (f : FlatCone 𝒦) {u : ℕ → X} (h : ∀ i, u i ∈ 𝒦) (n) :
    JetTheory.boxSum u n ∈ 𝒦 ∧ ∀ z ∈ 𝒦, ip z (JetTheory.boxSum u n) = ∑ i ∈ range n, ip z (u i) := by
  induction n with
  | zero => exact ⟨f.zero, fun z _ => by simp [JetTheory.boxSum]⟩
  | succ n ih => exact ⟨f.box _ ih.1 _ (h n), fun z a => by rw [sum_range_succ, ← ih.2 z a]; exact f.add _ ih.1 _ (h n) z a⟩
end
theorem renaming_smul_boxSum {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) (u : ℕ → W.M.F) (n) :
    g • JetTheory.boxSum u n = JetTheory.boxSum (fun i => g • u i) n := by
  induction n with
  | zero => exact g_zero g
  | succ n ih => rw [JetTheory.boxSum, g_box, ih]; rfl
def nn (j i : ℕ) : ℕ := if i = 0 then j + 1 else j
theorem bandFunction_eq_zero_of_le {a b : ℝ} (h : b ≤ a) : om a b = 0 := by
  have : {i : ℕ | a ≤ 2 * (34 / 31 : ℝ) ^ i ∧ 2 * (34 / 31 : ℝ) ^ i < b} = ∅ := Set.eq_empty_of_forall_notMem fun i k => by linarith [k.1, k.2]
  rw [om, this]; simp
theorem windowMass_nonneg (a b : ℝ) : 0 ≤ om a b := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} (Z : ∀ a b, ZtLaws 𝒥 a b) {σ : Type} [Fintype σ]
theorem unif1 {Γ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (h : JetTheory.Unif E) {i : Fintype (Unit → Γ)} : JetTheory.Unif fun ω (_ : Unit) => E ω :=
  FiniteVariables.unif_equiv h (Equiv.funUnique Unit Γ).symm
theorem comb_sum {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) (a : ℕ → _) (n) :
    JetTheory.boxSum (fun r => 𝒥.comb E (a r)) n = 𝒥.comb E (∑ r ∈ range n, a r) := by
  induction n with
  | zero => have := 𝒥.comb_smul E 0 0 u; rw [HCone.zero_smul, _root_.zero_smul] at this; exact this.symm
  | succ n ih => rw [sum_range_succ, 𝒥.comb_add _ _ _ u, ← ih]; rfl
def wt (p w : ℕ) (a b : ℝ) (d : σ → ℕ) : σ × AbuttingWindows p × Fin w → ℝ≥0 := fun x => if a ≤ x.2.1.1 ∧ x.2.1.1 < b ∧ (x.2.2 : ℕ) + 1 = d x.1 then 1 else 0
include Z
theorem z1_eq {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) (a b α) : z1 𝒥 a b 1 (E α) = 𝒥.comb E (wt p w a b (Pi.single α 1)) := by
  refine Eq.symm (((Z a b).sub ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (Pi.single α 1) E u fun γ n => ⟨(), by_contra fun e => n (Pi.single_eq_of_ne' e _)⟩).trans ?_)
  rw [z1]; congr 1; ext; exact Pi.single_eq_same _ _
theorem norm_boxSum_singleJetSum_sq {a b : ℕ → ℝ} {n : ℕ} (w1 : 1 ≤ w) (hb : ∀ r < n, 2 * b r ≤ p) (d : ∀ r r', r < r' → b r ≤ a r') {E} (u : JetTheory.Unif E) :
    nrm (JetTheory.boxSum (fun r => z1 𝒥 (a r) (b r) 1 E) n) ^ 2 = ∑ r ∈ range n, om (a r) (b r) := by
  obtain ⟨𝒦, f, -, m⟩ := (Z 0 0).flat (fun _ : Unit => E) (unif1 u)
  have k := boxSum_mem_flatCone_and_inner_eq_sum f (fun r => m (a r) (b r) 1 ()) n
  rw [← coneInner_self, k.2 _ k.1]
  refine sum_congr rfl fun r l => ?_
  have g := fun r' => (Z (a r) (b r)).gram (fun _ : Unit => 1) (fun _ => 1) (fun _ => E) (a r') (b r') (unif1 u) (fun _ => ⟨w1, w1⟩) (hb r (mem_range.1 l))
  rw [coneInner_comm, k.2 _ (m _ _ _ ())]
  refine (sum_eq_single_of_mem r l fun r' _ e => (g r').trans ?_).trans ((g r).trans (by simp))
  · rw [bandFunction_eq_zero_of_le ((lt_or_gt_of_ne e).elim (fun c => (min_le_right _ _).trans ((d _ _ c).trans (le_max_left _ _)))
      fun c => (min_le_left _ _).trans ((d _ _ c).trans (le_max_right _ _))), mul_zero]
variable {a b : ℕ → ℝ} {j J : ℕ} {α : ℕ → σ} (hα : ∀ γ, ∃ i ≤ J, α i = γ) (hi : ∀ i ≤ J, ∀ k ≤ J, α i = α k → i = k)
include hα hi
theorem model {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) :
    JetTheory.boxSum (fun i => JetTheory.boxSum (fun r => z1 𝒥 (a r) (b r) 1 (E (α i))) (nn j i)) (J + 1) =
      𝒥.comb E (∑ r ∈ range j, wt p w (a r) (b r) 1) ⊞₂ zt 𝒥 (a j) (b j) (Pi.single (α 0) 1) E := by
  simp only [z1_eq Z u, comb_sum u]
  refine Eq.trans (congrArg _ ?_) (𝒥.comb_add E _ (wt p w (a j) (b j) (Pi.single (α 0) 1)) u)
  have : ∀ r, wt p w (a r) (b r) 1 = ∑ i ∈ range (J + 1), wt p w (a r) (b r) (Pi.single (α i) 1) := fun r => funext fun x => by
    obtain ⟨i, l, e⟩ := hα x.1
    rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_range_succ_iff.2 l) fun k c n => ?_]
    · simp [wt, e]
    · simp [wt, Pi.single_eq_of_ne' fun d => n (hi _ (mem_range_succ_iff.1 c) _ l (d.trans e.symm))]
  simp only [this]
  rw [sum_comm, sum_range_succ', sum_range_succ' _ J, add_assoc, ← sum_range_succ fun r => wt p w (a r) (b r) (Pi.single (α 0) 1)]
  rfl
theorem atP (T : OneLevelFiltrationLaws W) {ν m p' k e : ℕ} [NeZero m] (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : AlgebraicClosure (ZMod p)) ≠ 0) (kJ : k < J)
    {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) {V : ℕ → NameSampleSpace → ℤ} {μ h f ε R : ℝ} {g : ℕ → Ren} (lV : ∀ i, Loc (V i))
    (hE : ∀ i ≤ J, pr (fun ω => E (α i) ω ≠ JetTheory.rs _ (V i) ω) ≤ μ)
    (hg : ∀ s ≤ p' + ν, ∀ i ≤ J, pr (fun ω => variableMap₂ (g s) (V i) ω ≠ V i ω + if i = 0 then s * V (k + 1) ω else 0) ≤ μ)
    (h0 : 0 ≤ h) (hh : 16 * (2 * √(4 * μ) + 4 * μ * w * Real.log p) ≤ h ^ 2) {x : ℕ → ℕ → W.M.F} {φ : ℕ → ℕ → ℝ} {S : W.M.F}
    (hx : ∀ i ≤ J, ∀ r < nn j i, dist (x i r) (z1 𝒥 (a r) (b r) 1 (E (α i))) ≤ φ i r)
    (hS : dist S (JetTheory.boxSum (fun i => JetTheory.boxSum (x i) (nn j i)) (J + 1)) ≤ f)
    (hc : ∀ E E' : NameSampleSpace → ZMod (p ^ w), JetTheory.Unif (pair E E') → Vb.Cv1 (fun s => zt 𝒥 (a j) (b j) ![1, 1 - 1] ![fun ω => E ω + s * E' ω, E']) e m ε R) :
    dz ν m p' (fun s => g s • S) ≤ ε + R * √(e / ((ν + 1) * m : ℕ)) + 2 * (f + ∑ i ∈ range (J + 1), ∑ r ∈ range (nn j i), (φ i r + h)) := by
  have ne : α 0 ≠ α (k + 1) := fun e => absurd (hi _ J.zero_le _ kJ e) (by omega)
  have up : JetTheory.Unif (pair (E (α 0)) (E (α (k + 1)))) :=
    u.comp (balanced_hom ((Pi.evalAddMonoidHom _ (α 0)).prod (Pi.evalAddMonoidHom _ (α (k + 1)))) fun y =>
      ⟨Function.update (fun _ => y.2) (α 0) y.1, by simp [ne.symm]⟩)
  refine (lipschitz_interpDist_le_add_two_mul T hK fun s l => ?_).trans (add_le_add_left ((interpDist_boxAdd_le T hK (𝒥.comb E (∑ r ∈ range j, wt p w (a r) (b r) 1)) _).trans (interpDist_le_of_curveBound T hK (hc _ _ up))) _)
  let F := Function.update E (α 0) fun ω => E (α 0) ω + (s : ℤ) * E (α (k + 1)) ω
  have uF : JetTheory.Unif fun ω γ => F γ ω := by
    have := FiniteVariables.unif_equiv u ⟨fun y => Function.update y (α 0) (y (α 0) + (s : ℤ) * y (α (k + 1))),
      fun y => Function.update y (α 0) (y (α 0) - (s : ℤ) * y (α (k + 1))), fun y => by simp [ne.symm], fun y => by simp [ne.symm]⟩
    convert this using 1
    ext ω γ; by_cases c : γ = α 0 <;> simp [F, c]
  have e₁ : 𝒥.comb F (∑ r ∈ range j, wt p w (a r) (b r) 1) = 𝒥.comb E (∑ r ∈ range j, wt p w (a r) (b r) 1) := by
    simpa [F] using 𝒥.shear E (∑ r ∈ range j, wt p w (a r) (b r) 1) _ _ 1 (s : ℤ) 0 ne u fun l m => by simp [wt]
  have e₂ := (Z (a j) (b j)).sub ⟨![α 0, α (k + 1)], fun c d => by fin_cases c <;> fin_cases d <;> simp [ne, ne.symm]⟩ (Pi.single (α 0) 1) F uF
    fun γ n => ⟨0, by_contra fun e => n (Pi.single_eq_of_ne' e _)⟩
  have e₃ := model Z hα hi (a := a) (b := b) (j := j) uF
  rw [e₁, e₂] at e₃
  refine (dist_triangle _ (g s • JetTheory.boxSum (fun i => JetTheory.boxSum (x i) (nn j i)) (J + 1)) _).trans (add_le_add (by rwa [_root_.dist_smul]) ?_)
  refine le_of_eq_of_le (congrArg₂ _ (renaming_smul_boxSum _ _ _) (Eq.trans ?_ e₃.symm)) (lipschitz_dist_boxSum_le_sum _ _ _ fun i c => ?_)
  · congr 2 <;> ext c <;> fin_cases c <;> simp [F, ne.symm, DFunLike.coe]
  rw [renaming_smul_boxSum]
  refine lipschitz_dist_boxSum_le_sum _ _ _ fun r d => (dist_triangle _ (g s • z1 𝒥 (a r) (b r) 1 (E (α i))) _).trans (add_le_add (by rw [_root_.dist_smul]; exact hx i (by omega) r d) ?_)
  have ui := Unif.one u (α i)
  rw [z1, (Z _ _).eqv _ _ _ (unif1 ui)]
  refine (abs_le_of_sq_le_sq' (((Z _ _).hat 1 _ _ (4 * μ) (ui.variableMap₃ _) (Unif.one uF (α i)) ?_).trans hh) h0).2
  have a₁ := (parts_lemma122 (g s) ui.1 ((lV i).comp (Int.cast : ℤ → ZMod (p ^ w)))).trans_le (hE i (by omega))
  refine le_trans (Vars.prob_mono₄ fun ω n => ?_) ((parts_lemma120 ![_, _, _, _]).trans (by
    rw [Fin.sum_univ_four]; exact (add_le_add (add_le_add (add_le_add a₁ (hg s l i (by omega))) (hE i (by omega))) (hE _ kJ)).trans_eq (by ring)))
  by_contra! c
  have c₀ : variableMap₂ (g s) (E (α i)) ω = (variableMap₂ (g s) (V i) ω : ℤ) := not_not.1 (c 0)
  have c₁ : variableMap₂ (g s) (V i) ω = _ := not_not.1 (c 1)
  have c₂ : E (α i) ω = ((V i ω : ℤ) : ZMod _) := not_not.1 (c 2)
  have c₃ : E (α (k + 1)) ω = ((V (k + 1) ω : ℤ) : ZMod _) := not_not.1 (c 3)
  refine n (c₀.trans ?_)
  rw [c₁]
  rcases eq_or_ne i 0 with rfl | i0
  · simp [F, c₂, c₃]
  · simp [F, i0, c₂, Function.update_of_ne fun e => i0 (hi _ (by omega) _ J.zero_le e)]
end Gh

end JetModuleSystems.U

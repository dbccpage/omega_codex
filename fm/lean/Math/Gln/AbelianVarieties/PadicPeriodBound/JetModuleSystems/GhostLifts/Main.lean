import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.TopBand


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset Real
variable {A : Arith} {dg : Degree A} {w : ℕ} {𝒮 : PrimeJetSystems A w} {𝒮₁ : PrimeJetSystems A 1}
variable (dg 𝒮 𝒮₁) in
def GhostLiftProperty (C j : ℕ) : Prop := ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∃ c' : ℕ, ∀ᶠ Q : ℕ in atTop, ∀ {t a T L β i 𝒬 𝓛}, Hy w C c ε Q t a T L β i j 𝒬 𝓛 →
  ∀ (n : ℕ) (I : ℕ → Finset Name) (y : ℕ → A.M.F),
    (∀ r < j, Lo dg (I r) (Q ^ (w + 1)) (t ^ c) (y r) ∧ ReadsInMean 𝒮₁ 𝓛 (Q ^ (i + r) * a) (Q ^ (i + r) * T) 1 (iv (coord β n)) (t / log t ^ c') (y r)) →
    ReadsInMean 𝒮 𝒬 a T j (iv (coord β n)) (t / log t ^ c) (JetTheory.boxSum y j)
theorem step (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) (hC : JetWindowStatement) (hV : JetWindowLiftStatement) (hM : JetProductMassStatement) {j} (hS : Step dg 𝒮 j) :
    ∀ᶠ C in atTop, GhostLiftProperty dg 𝒮 𝒮₁ C j → GhostLiftProperty dg 𝒮 𝒮₁ C (j + 1) := by
  obtain ⟨Ck, k⟩ := hK dg
  obtain ⟨C₁, h₁⟩ := lin (dg := dg) (w := w) (𝒮₁ := 𝒮₁) hT hZ hC
  obtain ⟨C₂, h₂⟩ := comp k hV 𝒮₁
  obtain ⟨C₃, h₃⟩ := hS
  filter_upwards [eventually_ge_atTop (C₁ + C₂ + C₃ + 2 * Ck + 9)] with C hC ih c ε e0
  obtain ⟨c₁, h₃⟩ := h₃ ((c + C + 2) * 2) (ε / 2) (by linarith)
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * c₁ + c + 3 := ⟨_, rfl⟩
  obtain ⟨c₄, hc⟩ : ∃ c₄, c₄ = c + C + n * 2 := ⟨_, rfl⟩
  obtain ⟨c', ih⟩ := ih c₄ ε e0
  refine ⟨n * 2, ?_⟩
  filter_upwards [h₃ (n * 2), ih, h₂ w C c₄ (c' + n * 2) ε (by omega) e0, eventually_numeric_bounds w C c C e0 (by omega),
    evQ (2 * (c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * Ck + c₄ * Ck * w)) n one_pos] with Q h₃ ih h₂ hF' hQ t a T L β i 𝒬 𝓛 H l I y hy
  have F := hF' H
  obtain ⟨g₁, g₂, t1, g₃⟩ := hQ t H.ht
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have t2 : 2 ≤ t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have Q0 : 0 < Q := by linarith [F.Q7]
  have pq := fun {n n'} (h : n ≤ n') => Nat.pow_le_pow_right Q0 h
  have aT := H.aT
  have ta := F.ta
  have ij : i + j < w := H.ij
  obtain ⟨⟨p, pp, p₃, p₄⟩, T2, TQ, dis⟩ := prime H F
  have T0 : 0 ≤ T := by linarith
  obtain ⟨J, β', J₁, b₁, b₂, b₃, h₃⟩ := h₃ t a T β 𝒬 ⟨p, pp⟩ ⟨H.ht, (pw (by omega)).trans H.a₁, H.a₂.trans (pw (by omega)), aT,
    (pq (by omega)).trans ((pow_mul _ _ 8).le.trans ((Nat.pow_le_pow_left H.QL _).trans F.Lβ)), H.βQ.trans (pq (by omega)),
    fun q m => ⟨(H.q q m).1, (H.q q m).2.trans F.cQ⟩, by rw [mul_div_cancel₀ _ two_ne_zero]; exact H.hT,
    (mul_le_mul_of_nonneg_left (pw (by omega)) T0).trans p₃, p₄.trans (mul_le_mul_of_nonneg_left (pw (by omega)) T0)⟩
  have H' : Hy w C c₄ ε Q t a T L β' i j 𝒬 𝓛 := { H with
    a₂ := H.a₂.trans (pw (by omega)), ij := ij.le, βQ := (b₁.trans H.βQ).trans (pq (by omega))
    Lβ := Nat.le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (H.Lβ.trans b₂)) (pow_pos Q0 2)
    q := fun q m => ⟨(H.q q m).1, (H.q q m).2.trans (Nat.mul_le_mul_right _ (by omega))⟩ }
  have Lβ : L ^ 8 ≤ β' := (Nat.le_mul_of_pos_right _ (pow_pos Q0 _)).trans H'.Lβ
  obtain ⟨f, x, rfl, fI, hΦ, x0, hx, h₃⟩ := h₃ l (insert _ ((range (j + 1)).biUnion I)) (fun l U => ∃ v : ℕ → A.M.F, ∀ r < j, (v r).mean = 0 ∧
      Lo dg U (Q ^ (w + 1)) (t ^ C) (v r) ∧ ReadsInMean 𝒮₁ 𝓛 (Q ^ (i + r) * a) (Q ^ (i + r) * T) 1 (iv (coord β' l)) (t / log t ^ (c' + n * 2)) (v r))
    (mem_insert_self _ _) (h₂ H')
  choose U hU v hv using hΦ
  have sq : ∀ m : ℕ, t / log t ^ (m * 2) = (√t / log t ^ m) ^ 2 := fun m => by rw [div_pow, sq_sqrt t0.le, pow_mul]
  obtain ⟨e1, u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈⟩ := nu (j := j) (c₀ := c + C + 2) l₁ (by exact_mod_cast F.n (x := 80 * w) (by omega)) (by omega) J₁ J.cast_nonneg
    (by omega) (hn ▸ g₂) rfl rfl rfl
  rw [← hn] at e1 u₁ u₄ u₅
  rw [sq_sqrt t0.le] at u₂ u₃ u₄ u₅ u₇ u₈
  obtain ⟨s1, J₂, cd⟩ := topBand_aux_first H F (by omega) (by omega) (by omega) J₁ g₁ g₂ g₃
  have tR : t ≤ t ^ c₄ := le_self_pow₀ t1 (by omega)
  have lP : ∀ P ∈ 𝓛, Q ≤ P.1 ∧ 2 * P.1 ^ 2 ≤ β' ∧ ∀ r < j + 1, 2 * (Q ^ (i + r) * T) ≤ P.1 := fun P m => ⟨F.QL.trans (H.l P m).1,
    le_trans (by gcongr; exact (H.l P m).2) (F.L8.trans Lβ), fun r c => (mul_comm _ _).trans_le ((F.b aT (by omega) T2).trans
      (by exact_mod_cast (pq (by omega)).trans (H.QL.trans (H.l P m).1)))⟩
  have D : BandLiftData dg Ck 𝒮₁ 𝓛 f j J (fun r => Q ^ (i + r) * a) (fun r => Q ^ (i + r) * T) (Q ^ (w + 1)) (t ^ c₄) (√t / log t ^ n) fun i => i.casesOn y v := by
    refine ⟨fun m r c => ?_, fun P m => ⟨F.Q7.trans (lP P m).1, (pow_succ' _ 1).ge.trans ((Nat.le_mul_of_pos_left _ two_pos).trans (lP P m).2.1), (lP P m).2.2⟩, b₁, dis, e1, one_le_pow₀ Q1, t2.trans tR,
      ((F.n (by omega)).trans F.lt).trans tR, J₂.trans tR, cd⟩
    · rw [← sq]
      cases m with
      | zero => exact ⟨k.lo_mono _ _ _ _ _ _ _ (fI ▸ (subset_biUnion_of_mem I (mem_range.2 c)).trans (subset_insert _ _)) le_rfl (pw (by omega)) (hy r c).1, (hy r c).2⟩
      | succ m => exact ⟨k.lo_mono _ _ _ _ _ _ _ (hU m) le_rfl (pw (by omega)) (hv m r c).2.1, readsInMean_mono (hv m r c).2.2 (div_pow_le_div_pow_of_le t0.le x1 (by omega))⟩
  have N : ReductionNumericBounds j J w (fun r => Q ^ (i + r) * a) (fun r => Q ^ (i + r) * T) _ (om a T) t _ _ := ⟨fun r _ => (topBand_aux_second H F hZ).1 r, (topBand_aux_second H F hZ).2,
    by omega, t2, u₁, u₂, u₃, u₄, div_le_self t0.le (one_le_pow₀ x1)⟩
  have m := fun i r c => (hv i r c).1
  have hq : ∀ q ∈ 𝒬, 7 ≤ q.1 ∧ q.1 * q.1 ^ w ≤ β' ∧ 2 * T ≤ q.1 := fun q m => ⟨F.Q7.trans (H.q q m).1, (pow_succ' _ _).ge.trans ((Nat.pow_le_pow_left
    ((H.q q m).2.trans F.cQ) _).trans ((pow_mul _ _ _).ge.trans (H.QL.trans ((Nat.le_self_pow (by omega) _).trans Lβ)))), TQ.trans (Nat.cast_le.2 (H.q q m).1)⟩
  obtain ⟨G, G₁, G₃, G₄⟩ := topBand_aux_third F k hF (by omega) s1 f
  have X1 := div_pow_le_div_pow_of_le t0.le x1 (show c₁ ≤ c₁ + c + 1 by omega)
  obtain ⟨z, -, -, z₁, ⟨φ, φ₁, φ₂, φ₃⟩, -⟩ := h₃ Unit (fun q _ => A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j fun i => i.casesOn y v) (J + 1)))
    (fun q _ _ => (Sh.red_nrm q _).symm ▸ nS k D hZ N m) (fun _ r c => (average_const₂ _).mono (fun q d => (pow_le_pow_left₀ dist_nonneg
      (h₁ k (by omega) rfl H F D p₃ p₄ b₃ q d r c) 2).trans u₅) X1)
    fun _ => (two k D hZ N m hq x0 (k.lo_mono _ _ _ _ _ _ _ le_rfl D.H1 ((pow_mul t 3 3).ge.trans (pw (by omega))) G₁) G₃ (G₄.trans u₆)
      (fun r c P d h7 => topBand_aux_fourth H F hM d ((lP P d).2.1.trans b₁) ((lP P d).2.2 r c) h7 _)
      (fun i => sq n ▸ hx i) fun i => sq n ▸ readsInMean_mono (ih H' _ (fun _ => U i) (v i) fun r c => ⟨k.lo_mono _ _ _ _ _ _ _ le_rfl le_rfl (pw (by omega)) (hv i r c).2.1,
        readsInMean_mono (hv i r c).2.2 (div_pow_le_div_pow_of_le t0.le x1 (by omega))⟩) (div_pow_le_div_pow_of_le t0.le x1 (by omega))).mono (fun _ _ => le_rfl) X1
  rw [sq] at z₁ φ₂
  exact readsInMean_mono (last k D hZ N m hq (by positivity) (by positivity) u₇ rfl (z₁ ()) φ₁ φ₂ (fI.symm ▸ φ₃)) u₈
end Gh
open Gh Real in
theorem ghostStatement_holds (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) (hC : JetWindowStatement) (hV : JetWindowLiftStatement) (hM : JetProductMassStatement) (hS : StepStmt) : GhostComponentStatement := by
  intro A dg w 𝒮 𝒮₁
  obtain ⟨C, h⟩ := (eventually_all.2 fun j : Fin w => step (𝒮₁ := 𝒮₁) hT hK hZ hF hC hV hM (hS dg w 𝒮 j j.2)).exists
  have g : ∀ j ≤ w, GhostLiftProperty dg 𝒮 𝒮₁ C j := fun j l => by
    induction j with
    | succ j ih => exact h ⟨j, l⟩ (ih (by omega))
    | zero =>
      refine fun c ε _ => ⟨0, (evQ 0 0 one_pos).mono fun Q e t a T L β i 𝒬 𝓛 H n I y _ => ⟨0, fun _ => le_rfl, ?_, fun q _ h7 E u _ => ?_⟩⟩
      · have := (e t H.ht).2.2.1
        have := log_nonneg this
        simp only [Pi.zero_apply, Finset.sum_const_zero]; positivity
      · rw [show A.reduceFiltration q (JetTheory.boxSum y 0) = 0 from nrm_eq_zero.1 ((Sh.red_nrm q _).trans nrm_zero), dist_comm]
        exact ((hZ.2 _ _ _ (𝒮 q h7).1 a T).nrm_le (fun _ : Unit => 0) _ (unif1 u)).1.trans (by simp)
  refine ⟨C, fun c ε e0 => ?_⟩
  choose c' hc using fun j : Fin (w + 1) => g j (Nat.le_of_lt_succ j.2) c ε e0
  refine ⟨Finset.univ.sup c', ?_⟩
  filter_upwards [eventually_all.2 hc, evQ 1 0 one_pos, eventually_gt_atTop 0] with Q k e Q0 t a T L β n i j 𝒬 𝓛 I y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ hy
  obtain ⟨x1, -, t1, -⟩ := e t a₁
  exact k ⟨j, by omega⟩ ⟨a₁, a₂, a₃, a₄, a₅, a₆, (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right Q0 (show 2 * j ≤ _ by omega)).trans a₆)).trans a₇, a₈, b₁, b₂, b₃, b₄⟩ n I y
    fun r l => ⟨(hy r l).1, readsInMean_mono (hy r l).2 (div_pow_le_div_pow_of_le (by linarith) (by simpa using x1) (Finset.le_sup (Finset.mem_univ _)))⟩

end JetModuleSystems.U

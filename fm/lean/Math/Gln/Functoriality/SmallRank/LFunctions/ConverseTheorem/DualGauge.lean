import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open NumberField Filter MeasureTheory Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (χb iT Fix)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section ring
variable {A : Type} [CommRing A] {m : ℕ}
theorem inv_diag {a : GL (Fin m) A} (h : a.val.IsDiag) (i : Fin m) :
    (a⁻¹).val i i * a.val i i = 1 ∧ ∀ j, i ≠ j → (a⁻¹).val i j = 0 := by
  have e1 : (a⁻¹).val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have e2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have k1 : ∀ i j, (a⁻¹).val i j * a.val j j = (1 : Matrix (Fin m) (Fin m) A) i j := fun i j => by
    rw [← e1, Matrix.mul_apply, Finset.sum_eq_single j (fun b _ e => by rw [h e, mul_zero]) (by simp)]
  have k2 : ∀ i j, a.val i i * (a⁻¹).val i j = (1 : Matrix (Fin m) (Fin m) A) i j := fun i j => by
    rw [← e2, Matrix.mul_apply, Finset.sum_eq_single i (fun b _ e => by rw [h e.symm, zero_mul]) (by simp)]
  refine ⟨by simpa using k1 i i, fun j e => ?_⟩
  have a1 := k1 i i
  have a2 := k2 i j
  rw [Matrix.one_apply_ne e] at a2
  rw [Matrix.one_apply_eq] at a1
  calc (a⁻¹).val i j = ((a⁻¹).val i i * a.val i i) * (a⁻¹).val i j := by rw [a1, one_mul]
    _ = 0 := by rw [mul_assoc, a2, mul_zero]
theorem star_diag {a : GL (Fin m) A} (h : a.val.IsDiag) : (SymplecticTransfer.starGL a).val.IsDiag := fun i j e => by
  show (SymplecticTransfer.starGL a).val i j = 0
  rw [SymplecticTransfer.starGL_val]
  exact (inv_diag h j.rev).2 _ fun e' => e (Fin.rev_injective e'.symm)
end ring
theorem finiteSimpleRoot_starGL (t : RankinSelbergTheory.GF K (n + 1)) (i : Fin n) : rtF (SymplecticTransfer.starGL t) i = rtF t i.rev := by
  have h1 : (SymplecticTransfer.starGL t).val i.castSucc i.castSucc = (t⁻¹).val i.rev.succ i.rev.succ := by
    rw [SymplecticTransfer.starGL_val, Fin.rev_castSucc]
  have h2 : ((SymplecticTransfer.starGL t)⁻¹).val i.succ i.succ = t.val i.rev.castSucc i.rev.castSucc := by
    rw [← SymplecticTransfer.starGL_inv, SymplecticTransfer.starGL_val, Fin.rev_succ, inv_inv]
  rw [rtF, h1, h2, rtF, mul_comm]
theorem ratio_star {F : Type} [Field F] {a : GL (Fin (n + 1)) F} (h : a.val.IsDiag) (i : Fin n) :
    (SymplecticTransfer.starGL a).val i.castSucc i.castSucc / (SymplecticTransfer.starGL a).val i.succ i.succ =
      a.val i.rev.castSucc i.rev.castSucc / a.val i.rev.succ i.rev.succ := by
  rw [SymplecticTransfer.starGL_val, SymplecticTransfer.starGL_val, Fin.rev_castSucc, Fin.rev_succ]
  have e1 := (inv_diag h i.rev.succ).1
  have e2 := (inv_diag h i.rev.castSucc).1
  have n1 : a.val i.rev.succ i.rev.succ ≠ 0 := fun z => by simp [z] at e1
  have n2 : a.val i.rev.castSucc i.rev.castSucc ≠ 0 := fun z => by simp [z] at e2
  rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]
  field_simp
def stI (t : RankinSelbergTheory.ArchimedeanGL₃ K (n + 1)) : RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) := (fun w => SymplecticTransfer.starGL (t.1 w), fun w => SymplecticTransfer.starGL (t.2 w))
theorem gauge_stI_of_diag (A M : ℕ) {t : RankinSelbergTheory.ArchimedeanGL₃ K (n + 1)} (h : TotallyRealFunctoriality.IsDiagonalAtInfinity t) : TotallyRealFunctoriality.gau A M (stI t) = TotallyRealFunctoriality.gau A M t := by
  simp only [TotallyRealFunctoriality.gau, stI]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp only [ratio_star (h.1 w)]
    exact Equiv.prod_comp Fin.revPerm (fun i : Fin n => ‖(t.1 w).val i.castSucc i.castSucc / (t.1 w).val i.succ i.succ‖ ^ A *
      (1 + ‖(t.1 w).val i.castSucc i.castSucc / (t.1 w).val i.succ i.succ‖) ^ M)
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp only [ratio_star (h.2 w)]
    exact Equiv.prod_comp Fin.revPerm (fun i : Fin n => ‖(t.2 w).val i.castSucc i.castSucc / (t.2 w).val i.succ i.succ‖ ^ A *
      (1 + ‖(t.2 w).val i.castSucc i.castSucc / (t.2 w).val i.succ i.succ‖) ^ M)
theorem archimedeanNorm_le_of_entries {a b : GLAdeles K n} (h : ∀ i j, ∃ i' j', ((jG a).val i j).1 = ((jG b).val i' j').1) : nI a ≤ nI b := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  obtain ⟨i', j', e⟩ := h i j
  rw [e]
  exact (norm_le_pi_norm (f := fun j => ((jG b).val i' j).1) j').trans
    (norm_le_pi_norm (f := fun i j => ((jG b).val i j).1) i')
section ring2
variable {A : Type} [CommRing A] {m : ℕ}
theorem Jn_mul_apply_eq_rev (X : GL (Fin m) A) (i j : Fin m) : (SymplecticTransfer.Jn m A * X).val i j = X.val i.rev j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev (fun b _ e => by simp [SymplecticTransfer.Jn_val, e]) (by simp)]
  simp [SymplecticTransfer.Jn_val]
theorem mul_antidiagonal_val (X : GL (Fin m) A) (i j : Fin m) : (X * SymplecticTransfer.Jn m A).val i j = X.val i j.rev := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j.rev
    (fun b _ e => by
      have : ¬ j = b.rev := fun h => e (by simp [h])
      simp [SymplecticTransfer.Jn_val, this]) (by simp)]
  simp [SymplecticTransfer.Jn_val]
end ring2
open RankinSelbergTheory.L2 (LongWeylElement₂ Jg_mul_self jG_Jg_eq_Jn jG_iT_eq_invT star_eq_longWeylElement_conj_inverseTranspose jG_starA)
theorem dualWhittaker_apply (W : G K n → ℂ) (g : G K n) : dualWhittaker₃ W g = W (LongWeylElement₂ K n * iT g) := rfl
theorem Jg_mul_iT (x : G K n) : LongWeylElement₂ K n * iT x = adelicOuterInvolution x * LongWeylElement₂ K n := by
  rw [star_eq_longWeylElement_conj_inverseTranspose, mul_assoc _ (LongWeylElement₂ K n), Jg_mul_self, mul_one]
theorem dualWhittaker_mul (W : G K n → ℂ) (t g : G K n) : dualWhittaker₃ W (t * g) = W (adelicOuterInvolution t * (LongWeylElement₂ K n * iT g)) := by
  rw [dualWhittaker_apply, RankinSelbergTheory.adelicInvTranspose_mul, ← mul_assoc, Jg_mul_iT, mul_assoc]
theorem inv_Jg_eq_self : (LongWeylElement₂ K n)⁻¹ = LongWeylElement₂ K n := inv_eq_of_mul_eq_one_left Jg_mul_self
theorem archimedeanHeight_antidiagonal_invTranspose_le (g : G K n) : hI (LongWeylElement₂ K n * iT g) ≤ hI g := by
  have x : jG (LongWeylElement₂ K n * iT g) = SymplecticTransfer.Jn n _ * SymplecticTransfer.invTranspose (jG g) := by rw [map_mul, jG_Jg_eq_Jn, jG_iT_eq_invT]
  have h1 : nI (LongWeylElement₂ K n * iT g) ≤ nI g⁻¹ := archimedeanNorm_le_of_entries fun i j => ⟨j, i.rev, by
    rw [x, Jn_mul_apply_eq_rev, map_inv]; rfl⟩
  have h2 : nI (LongWeylElement₂ K n * iT g)⁻¹ ≤ nI g := archimedeanNorm_le_of_entries fun i j => ⟨j.rev, i, by
    rw [map_inv, x, _root_.mul_inv_rev, show (SymplecticTransfer.Jn n (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))⁻¹ = SymplecticTransfer.Jn n _ from inv_eq_of_mul_eq_one_left SymplecticTransfer.Jn_mul_self_eq_one,
      mul_antidiagonal_val]; rfl⟩
  simp only [hI]
  linarith
theorem fst_iT_one_left (u : RankinSelbergTheory.GF K n) : (iT ((1, u) : G K n)).1 = 1 := by
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · ext i j
    show (((1 : _) : GL (Fin n) ℝ)).val j i = ((1 : GL (Fin n) ℝ)).val i j
    simp [Matrix.one_apply, eq_comm]
  · ext i j
    show (((1 : _) : GL (Fin n) ℂ)).val j i = ((1 : GL (Fin n) ℂ)).val i j
    simp [Matrix.one_apply, eq_comm]
theorem invTranspose_archimedean_snd (x : RankinSelbergTheory.ArchimedeanGL₃ K n) : (iT ((x, 1) : G K n)).2 = 1 := Units.ext (by
  refine Matrix.ext fun i j => ?_
  show (((1 : _) : RankinSelbergTheory.GF K n)).val j i = ((1 : RankinSelbergTheory.GF K n)).val i j
  simp [Matrix.one_apply, eq_comm])
def tf : RankinSelbergTheory.GF K n →* RankinSelbergTheory.GF K n where
  toFun u := (iT ((1, u) : G K n)).2
  map_one' := by
    show (iT (1 : G K n)).2 = 1
    rw [RankinSelbergTheory.adelicInvTranspose_one]; rfl
  map_mul' a b := by
    have : ((1, a * b) : G K n) = (1, a) * (1, b) := by simp
    rw [this, RankinSelbergTheory.adelicInvTranspose_mul]; rfl
theorem continuous_dualGaugeMap : Continuous (tf : RankinSelbergTheory.GF K n → _) :=
  continuous_snd.comp (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_const.prodMk continuous_id))
theorem iT_one_left_eq_tf (u : RankinSelbergTheory.GF K n) : iT ((1, u) : G K n) = (1, tf u) := Prod.ext (fst_iT_one_left u) rfl
theorem snd_iT_eq_tf (g : G K n) : (iT g).2 = tf g.2 := by
  have : g = (g.1, 1) * (1, g.2) := by simp
  rw [this, RankinSelbergTheory.adelicInvTranspose_mul, iT_one_left_eq_tf, Prod.snd_mul, invTranspose_archimedean_snd]; simp
theorem χb_neg (b : Bool) (x : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) : χb K (!b) x = χb K b (-x) := by
  cases b <;> simp [RankinSelbergTheory.χb, AddChar.inv_apply]
theorem isGaugeBounded_dualWhittaker {b : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded b W) : IsGaugeBounded (!b) (dualWhittaker₃ W) where
  cont := hW.cont.comp (continuous_const.mul RankinSelbergTheory.continuous_adelicInvTranspose)
  wh u hu g := by
    have h1 : SymplecticTransfer.UniT (jG (adelicOuterInvolution u)) := by rw [jG_starA]; exact hu.star
    rw [dualWhittaker_mul, hW.wh _ h1, jG_starA, SymplecticTransfer.superdiagonalSum_starGL hu, ← χb_neg, dualWhittaker_apply]
  lev := by
    obtain ⟨U, hU, hF⟩ := hW.lev
    refine ⟨U.comap tf, hU.preimage continuous_dualGaugeMap, fun u hu g => ?_⟩
    rw [dualWhittaker_apply, dualWhittaker_apply, RankinSelbergTheory.adelicInvTranspose_mul, iT_one_left_eq_tf, ← mul_assoc]
    exact hF _ hu _
  bd := by
    obtain ⟨A, hA⟩ := hW.bd
    refine ⟨A, fun Ω hΩ => ?_⟩
    have hc : IsCompact ((fun x => ((LongWeylElement₂ K (n + 1)).2 * tf x)) '' Ω) :=
      hΩ.image (continuous_const.mul continuous_dualGaugeMap)
    obtain ⟨L, L0, h⟩ := hA _ hc
    refine ⟨L, L0, fun M => ?_⟩
    obtain ⟨C, B, h⟩ := h M
    refine ⟨|C|, B, fun t g ht hd hg e => ?_⟩
    rw [dualWhittaker_mul] at e
    have hd' : (adelicOuterInvolution t).2.val.IsDiag := star_diag hd
    have ht' : TotallyRealFunctoriality.IsDiagonalAtInfinity (adelicOuterInvolution t).1 := ⟨fun w => star_diag (ht.1 w), fun w => star_diag (ht.2 w)⟩
    have hm : (LongWeylElement₂ K (n + 1) * iT g).2 ∈ (fun x => ((LongWeylElement₂ K (n + 1)).2 * tf x)) '' Ω :=
      ⟨g.2, hg, by rw [Prod.snd_mul, snd_iT_eq_tf]⟩
    obtain ⟨h1, h2⟩ := h _ _ ht' hd' hm e
    have er : ∀ i, rtF (adelicOuterInvolution t).2 i = rtF t.2 i.rev := fun i => finiteSimpleRoot_starGL _ _
    have ep : ∏ i, af (rtF (adelicOuterInvolution t).2 i) = ∏ i, af (rtF t.2 i) := by
      simp only [er]
      exact Equiv.prod_comp Fin.revPerm (fun i => af (rtF t.2 i))
    have eg : TotallyRealFunctoriality.gau A M (adelicOuterInvolution t).1 = TotallyRealFunctoriality.gau A M t.1 := gauge_stI_of_diag A M ht
    rw [ep, eg] at h2
    refine ⟨fun i => by simpa [er] using h1 i.rev, ?_⟩
    rw [dualWhittaker_mul]
    refine h2.trans ?_
    have l0 : 0 ≤ hI (LongWeylElement₂ K (n + 1) * iT g) := by
      simp only [hI]; have := norm_nonneg (0 : ℝ); unfold nI; positivity
    calc C * hI (LongWeylElement₂ K (n + 1) * iT g) ^ B ≤ |C| * hI (LongWeylElement₂ K (n + 1) * iT g) ^ B := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * hI g ^ B := by gcongr; exact archimedeanHeight_antidiagonal_invTranspose_le g
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}
abbrev LocalGL₆ (n : ℕ) (v : Pl K) := GL (Fin n) (Fv K v)
def rl (t : LocalGL₆ (n + 1) v) (i : Fin n) : Fv K v := t.val i.castSucc i.castSucc * (t⁻¹).val i.succ i.succ
theorem diag_eq {m : ℕ} {t : LocalGL₆ m v} (h : t.val.IsDiag) : ∃ d, t = dg d := by
  have h0 : ∀ i, t.val i i ≠ 0 := fun i z => by have := (inv_diag h i).1; simp [z] at this
  refine ⟨fun i => Units.mk0 _ (h0 i), Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [SymplecticTransfer.diagonalGL_val]
  by_cases e : i = j
  · subst e; simp
  · rw [Matrix.diagonal_apply_ne _ e]; exact h e
theorem localDiagonal_isDiag {m : ℕ} (d : Fin m → (Fv K v)ˣ) : (dg d).val.IsDiag := by
  rw [SymplecticTransfer.diagonalGL_val]; exact Matrix.isDiag_diagonal _
theorem rl_diagonal_eq_ratio (d : Fin (n + 1) → (Fv K v)ˣ) (i : Fin n) : rl (dg d) i = (d i.castSucc).val * ((d i.succ)⁻¹).val := by
  rw [rl, ← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]; rfl
theorem localSimpleRoot_mul (d b : Fin (n + 1) → (Fv K v)ˣ) (i : Fin n) : rl (dg d * dg b) i = rl (dg d) i * rl (dg b) i := by
  rw [← SymplecticTransfer.diagonalGL_mul₂, rl_diagonal_eq_ratio, rl_diagonal_eq_ratio, rl_diagonal_eq_ratio]
  simp only [Pi.mul_apply, mul_inv, Units.val_mul]
  ring
theorem localSimpleRoot_ne_zero (d : Fin (n + 1) → (Fv K v)ˣ) (i : Fin n) : rl (dg d) i ≠ 0 := by
  rw [rl_diagonal_eq_ratio]; exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
theorem diag_split {t : LocalGL₆ (n + 1) v} (ht : t.val.IsDiag) : ∃ μ, ∃ k ∈ IntegralGLSubgroup v (Fin (n + 1)), t = tμ (n + 1) v μ * k ∧
    ∀ i : Fin n, ‖rl t i‖ = qv v ^ (μ i.succ - μ i.castSucc) := by
  obtain ⟨d, rfl⟩ := diag_eq ht
  choose μ u hu e using fun i => SymplecticTransfer.exists_unif_zpow (d i)
  refine ⟨μ, dg u, SymplecticTransfer.diagonal_mem_integralGL_iff.2 hu, ?_, fun i => ?_⟩
  · rw [tμ, ← SymplecticTransfer.diagonalGL_mul₂]; congr 1; funext i; exact e i
  · have qn : qv v ≠ 0 := (SymplecticTransfer.residueCard_pos₃ v).ne'
    have hn : ∀ i, ‖(d i).val‖ = qv v ^ (-μ i) := fun i => by
      rw [e i, Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow]
    rw [rl_diagonal_eq_ratio, norm_mul, hn, Units.val_inv_eq_inv_val, norm_inv, hn, ← _root_.zpow_neg, ← zpow_add₀ qn]
    congr 1; ring
def LocalGaugeBoundAt (A c : ℕ) (C : ℝ) (φ : LocalGL₆ (n + 1) v → ℂ) (h : LocalGL₆ (n + 1) v) : Prop :=
  ∀ t : LocalGL₆ (n + 1) v, t.val.IsDiag → φ (t * h) ≠ 0 →
    (∀ i, ‖rl t i‖ ≤ qv v ^ c) ∧ ‖φ (t * h)‖ * (∏ i, ‖rl t i‖) ^ A ≤ C
def GaugeBoundOnTorusTimesIntegral (A c : ℕ) (C : ℝ) (φ : LocalGL₆ (n + 1) v → ℂ) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin (n + 1)), LocalGaugeBoundAt A c C φ k
theorem uni_conj (d : Fin (n + 1) → (Fv K v)ˣ) {u : LocalGL₆ (n + 1) v} (hu : UniT u) : UniT (dg d * u * (dg d)⁻¹) := fun i j hij => by
  rw [SymplecticTransfer.diagonalGL_conj_val, hu i j hij]
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.one_apply_ne e]
theorem exists_LH_of_LK {φ : LocalGL₆ (n + 1) v → ℂ} (hN : ∀ u, UniT u → ∀ g, ‖φ (u * g)‖ = ‖φ g‖) {A c : ℕ} {C : ℝ}
    (h : GaugeBoundOnTorusTimesIntegral A c C φ) (C0 : 0 ≤ C) (g : LocalGL₆ (n + 1) v) : ∃ (c' : ℕ) (C' : ℝ), 0 ≤ C' ∧ LocalGaugeBoundAt A c' C' φ g := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL g
  obtain ⟨b, hb⟩ : ∃ b, tμ (n + 1) v μ = dg b := ⟨_, rfl⟩
  have q1 : 1 ≤ qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have r0 : ∀ i, 0 < ‖rl (dg b) i‖ := fun i => norm_pos_iff.2 (localSimpleRoot_ne_zero b i)
  obtain ⟨w, hw⟩ : ∃ w : ℕ, ∀ i, (‖rl (dg b) i‖)⁻¹ ≤ qv v ^ w := by
    obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (∑ i, (‖rl (dg b) i‖)⁻¹) (SymplecticTransfer.one_lt_residueCard₇ v)
    exact ⟨w, fun i => (Finset.single_le_sum (f := fun i => (‖rl (dg b) i‖)⁻¹)
      (fun i _ => (inv_pos.2 (r0 i)).le) (Finset.mem_univ i)).trans hw.le⟩
  refine ⟨c + w, C * ((∏ i, ‖rl (dg b) i‖)⁻¹) ^ A, mul_nonneg C0 (pow_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun i _ => (r0 i).le)) _), ?_⟩
  intro t ht e
  obtain ⟨d, rfl⟩ := diag_eq ht
  have e1 : dg d * (u * tμ (n + 1) v μ * k) = (dg d * u * (dg d)⁻¹) * ((dg d * dg b) * k) := by
    rw [hb]; group
  have n1 : ‖φ (dg d * (u * tμ (n + 1) v μ * k))‖ = ‖φ ((dg d * dg b) * k)‖ := by rw [e1, hN _ (uni_conj d hu)]
  have ne : φ ((dg d * dg b) * k) ≠ 0 := fun z => e (by rw [← norm_eq_zero, n1, z, norm_zero])
  have dd : (dg d * dg b).val.IsDiag := by rw [← SymplecticTransfer.diagonalGL_mul₂]; exact localDiagonal_isDiag _
  obtain ⟨l1, l2⟩ := h k hk _ dd ne
  have er : ∀ i, ‖rl (dg d) i‖ = ‖rl (dg d * dg b) i‖ * (‖rl (dg b) i‖)⁻¹ := fun i => by
    rw [localSimpleRoot_mul, norm_mul, mul_assoc, mul_inv_cancel₀ (r0 i).ne', mul_one]
  refine ⟨fun i => ?_, ?_⟩
  · rw [er, pow_add]
    exact mul_le_mul (l1 i) (hw i) (inv_nonneg.2 (r0 i).le) (by positivity)
  · rw [n1]
    have : ∏ i, ‖rl (dg d) i‖ = (∏ i, ‖rl (dg d * dg b) i‖) * (∏ i, ‖rl (dg b) i‖)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => er i
    rw [this, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right l2 (pow_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun i _ => (r0 i).le)) _)
def TorusExponentBound (c : ℕ) (C : ℝ) (B : ℕ) (W : LocalGL₆ (n + 1) v → ℂ) : Prop := ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin (n + 1)),
  (W (tμ (n + 1) v μ * k) ≠ 0 → ∀ i : Fin n, μ i.succ - c ≤ μ i.castSucc) ∧
    ‖W (tμ (n + 1) v μ * k)‖ ≤ C * qv v ^ (B * ∑ i, (μ i).natAbs)
theorem mu_bd (μ : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    (μ a - μ (Fin.last n)).natAbs ≤ ∑ i : Fin n, (μ i.castSucc - μ i.succ).natAbs := by
  induction n with
  | zero => obtain rfl : a = Fin.last 0 := Fin.ext (by omega); simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have l : μ (Fin.last n).succ = μ (Fin.last (n + 1)) := by rw [Fin.succ_last]
    have es : ∑ x : Fin n, (μ x.succ.castSucc - μ x.succ.succ).natAbs =
        ∑ i : Fin n, (μ i.castSucc.succ - μ i.succ.succ).natAbs :=
      Finset.sum_congr rfl fun x _ => by rw [Fin.succ_castSucc]
    rw [es]
    refine Fin.cases ?_ (fun b => ?_) a
    · have := ih (fun i => μ i.succ) 0
      simp only [l] at this
      rw [Fin.castSucc_zero]
      omega
    · have := ih (fun i => μ i.succ) b
      simp only [l] at this
      omega
theorem scalar_eq_localDiagonal_const (z : (Fv K v)ˣ) : GeneralLinearGroup.scalar (Fin (n + 1)) z = dg fun _ => z := Units.ext (by
  rw [SymplecticTransfer.diagonalGL_val]; rfl)
theorem fac {q : ℝ} (hq : 1 ≤ q) {ρ : ℤ} {c : ℕ} (A : ℕ) (h : -(c : ℤ) ≤ ρ) :
    q ^ (A * ρ.natAbs) * (q ^ (-ρ)) ^ A ≤ q ^ (2 * A * c) := by
  have q0 : q ≠ 0 := by linarith
  have e : q ^ (A * ρ.natAbs) * (q ^ (-ρ)) ^ A = q ^ ((A : ℤ) * ((ρ.natAbs : ℤ) - ρ)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ q0]
    congr 1; push_cast; ring
  rw [e, ← zpow_natCast]
  refine zpow_le_zpow_right₀ hq ?_
  have : (ρ.natAbs : ℤ) - ρ ≤ 2 * c := by omega
  have e2 : ((2 * A * c : ℕ) : ℤ) = (A : ℤ) * (2 * c) := by push_cast; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
theorem LK_of_Gb_of_le {W : LocalGL₆ (n + 1) v → ℂ} (hZ : ∀ (z : (Fv K v)ˣ) g, ‖W (GeneralLinearGroup.scalar _ z * g)‖ = ‖W g‖)
    {c B A : ℕ} {C : ℝ} (h : TorusExponentBound c C B W) (C0 : 0 ≤ C) (hA : (n + 1) * B ≤ A) :
    GaugeBoundOnTorusTimesIntegral A c (C * qv v ^ (2 * A * c * n)) W := by
  intro k hk t ht e
  obtain ⟨μ, k₀, hk₀, rfl, hr⟩ := diag_split ht
  have q1 : 1 ≤ qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have q0 : 0 < qv v := SymplecticTransfer.residueCard_pos₃ v
  let m := μ (Fin.last n)
  let μ' : Fin (n + 1) → ℤ := fun a => μ a - m
  have sc : tμ (n + 1) v μ' = GeneralLinearGroup.scalar _ (SymplecticTransfer.unif v ^ (-m)) * tμ (n + 1) v μ := by
    rw [scalar_eq_localDiagonal_const, tμ, tμ, ← SymplecticTransfer.diagonalGL_mul₂]; congr 1; funext i
    show SymplecticTransfer.unif v ^ (μ i - m) = SymplecticTransfer.unif v ^ (-m) * SymplecticTransfer.unif v ^ μ i
    rw [sub_eq_neg_add, _root_.zpow_add]
  have hg : k₀ * k ∈ IntegralGLSubgroup v (Fin (n + 1)) := mul_mem hk₀ hk
  have en : ‖W (tμ (n + 1) v μ' * (k₀ * k))‖ = ‖W (tμ (n + 1) v μ * k₀ * k)‖ := by
    rw [sc, mul_assoc, hZ, ← mul_assoc]
  have e' : W (tμ (n + 1) v μ' * (k₀ * k)) ≠ 0 := fun z => e (by rw [← norm_eq_zero, ← en, z, norm_zero])
  obtain ⟨s1, s2⟩ := h μ' _ hg
  have s3 := s1 e'
  have hρ : ∀ i : Fin n, -(c : ℤ) ≤ μ i.castSucc - μ i.succ := fun i => by
    have := s3 i; simp only [μ'] at this; omega
  refine ⟨fun i => ?_, ?_⟩
  · rw [hr, ← zpow_natCast]
    exact zpow_le_zpow_right₀ q1 (by have := hρ i; omega)
  · rw [← en]
    refine (mul_le_mul_of_nonneg_right s2 (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    set R := ∑ i : Fin n, (μ i.castSucc - μ i.succ).natAbs with hR
    have l1 : B * ∑ i, (μ' i).natAbs ≤ A * R := by
      have : ∑ i, (μ' i).natAbs ≤ (n + 1) * R := by
        refine (Finset.sum_le_card_nsmul _ _ R fun a _ => mu_bd μ a).trans ?_
        simp
      calc B * ∑ i, (μ' i).natAbs ≤ B * ((n + 1) * R) := Nat.mul_le_mul_left _ this
        _ = ((n + 1) * B) * R := by ring
        _ ≤ A * R := Nat.mul_le_mul_right _ hA
    have l2 : qv v ^ (B * ∑ i, (μ' i).natAbs) ≤ ∏ i : Fin n, qv v ^ (A * (μ i.castSucc - μ i.succ).natAbs) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      exact pow_le_pow_right₀ q1 l1
    calc qv v ^ (B * ∑ i, (μ' i).natAbs) * (∏ i, ‖rl (tμ (n + 1) v μ * k₀) i‖) ^ A
        ≤ (∏ i : Fin n, qv v ^ (A * (μ i.castSucc - μ i.succ).natAbs)) * (∏ i, ‖rl (tμ (n + 1) v μ * k₀) i‖) ^ A := by
          gcongr
      _ = ∏ i : Fin n, (qv v ^ (A * (μ i.castSucc - μ i.succ).natAbs) * (qv v ^ (-(μ i.castSucc - μ i.succ))) ^ A) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hr]; congr 3; ring
      _ ≤ ∏ i : Fin n, qv v ^ (2 * A * c) := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => fac q1 A (hρ i)
      _ = qv v ^ (2 * A * c * n) := by simp [pow_mul]
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}
theorem K'_int {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) {g} (hg : g ∈ L.K') : SymplecticTransfer.IsIntegralMatrix₃ v g.val := by
  have h : g ∈ TypeCongruenceSet t L.r := by rw [← L.hK]; exact hg
  obtain ⟨⟨a, ha, ea⟩, hb, hc⟩ := h
  have q1 : 1 ≤ qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have q : (qv v)⁻¹ ^ L.r ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ q1)
  intro i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · have := SymplecticTransfer.norm_add_le_of_le_local (hc.trans q) (norm_one (α := Fv K v)).le
    simpa using this
  · exact (hb j').2.trans q
  · exact (hb i').1.trans q
  · have e : g.val i'.castSucc j'.castSucc = a.val i' j' := by rw [ea]; rfl
    rw [e]
    exact (SymplecticTransfer.mem_integralGLSubgroup.1 (t.le ha)).1 i' j'
theorem K'_le {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) {g} (hg : g ∈ L.K') : g ∈ IntegralGLSubgroup v (Fin (n + 1)) :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨K'_int L hg, K'_int L (inv_mem hg)⟩
def nm (x : LocalGL₆ (n + 1) v) : ℝ := ∑ i, ∑ j, ‖x.val i j‖
theorem localSize_nonneg (x : LocalGL₆ (n + 1) v) : 0 ≤ nm x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem row_le (x : LocalGL₆ (n + 1) v) (i) : ∑ j, ‖x.val i j‖ ≤ nm x :=
  Finset.single_le_sum (f := fun i => ∑ j, ‖x.val i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
theorem col_le (x : LocalGL₆ (n + 1) v) (i) : ∑ q, ‖x.val q i‖ ≤ nm x :=
  Finset.sum_le_sum fun q _ => Finset.single_le_sum (f := fun j => ‖x.val q j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
theorem ent_bd (a b : LocalGL₆ (n + 1) v) {k} (hk : k ∈ IntegralGLSubgroup v (Fin (n + 1))) (i) : ‖(a * k * b).val i i‖ ≤ nm a * nm b := by
  have e : (a * k * b).val i i = ∑ q, (∑ p, a.val i p * k.val p q) * b.val q i := by
    simp only [Units.val_mul, Matrix.mul_apply]
  have kb := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1
  rw [e]
  calc ‖∑ q, (∑ p, a.val i p * k.val p q) * b.val q i‖ ≤ ∑ q, (∑ p, ‖a.val i p‖) * ‖b.val q i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (kb p q)
    _ = (∑ p, ‖a.val i p‖) * ∑ q, ‖b.val q i‖ := by rw [Finset.mul_sum]
    _ ≤ nm a * nm b := mul_le_mul (row_le a i) (col_le b i) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (localSize_nonneg a)
theorem exists_localGaugeBoundAt_ramified {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) (b : Bool) (A : ℕ) (h : LocalGL₆ (n + 1) v) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (L.w b) h := by
  obtain ⟨y, hy⟩ := L.sup b
  set M := (nm y * nm h⁻¹) * (nm h * nm y⁻¹) with hM
  have M0 : 0 ≤ M := mul_nonneg (mul_nonneg (localSize_nonneg _) (localSize_nonneg _)) (mul_nonneg (localSize_nonneg _) (localSize_nonneg _))
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt M (SymplecticTransfer.one_lt_residueCard₇ v)
  refine ⟨c, M ^ (n * A), by positivity, fun t ht e => ?_⟩
  obtain ⟨d, rfl⟩ := diag_eq ht
  obtain ⟨u, k, hk, hu, eq⟩ := (hy _).2 e
  have hk' := K'_le L hk
  have e1 : u⁻¹ * dg d = y * k * h⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← eq]; group
  have e2 : (dg d)⁻¹ * u = h * k⁻¹ * y⁻¹ := by
    have := congrArg (·⁻¹) e1
    simpa [mul_inv_rev, mul_assoc] using this
  have d1 : ∀ i, (d i).val = (u⁻¹ * dg d).val i i := fun i => by
    rw [Units.val_mul, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal, hu.inv i i le_rfl]; simp
  have d2 : ∀ i, ((d i)⁻¹).val = ((dg d)⁻¹ * u).val i i := fun i => by
    rw [← SymplecticTransfer.diagonalGL_inv₃, Units.val_mul, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, hu i i le_rfl]; simp
  have b1 : ∀ i, ‖(d i).val‖ ≤ nm y * nm h⁻¹ := fun i => by rw [d1, e1]; exact ent_bd _ _ hk' i
  have b2 : ∀ i, ‖((d i)⁻¹).val‖ ≤ nm h * nm y⁻¹ := fun i => by rw [d2, e2]; exact ent_bd _ _ (inv_mem hk') i
  have br : ∀ i, ‖rl (dg d) i‖ ≤ M := fun i => by
    rw [rl_diagonal_eq_ratio, norm_mul]
    exact mul_le_mul (b1 _) (b2 _) (norm_nonneg _) (mul_nonneg (localSize_nonneg _) (localSize_nonneg _))
  refine ⟨fun i => (br i).trans hc.le, ?_⟩
  have hp : ∏ i : Fin n, ‖rl (dg d) i‖ ≤ M ^ n := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n))) (fun i _ => norm_nonneg (rl (dg d) i)) fun i _ => br i
    simpa using this
  calc ‖L.w b (dg d * h)‖ * (∏ i, ‖rl (dg d) i‖) ^ A ≤ 1 * (M ^ n) ^ A := by
        exact mul_le_mul (hy _).1 (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => norm_nonneg (rl (dg d) i)) hp A)
          (pow_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (rl (dg d) i)) _) zero_le_one
    _ = M ^ (n * A) := by rw [one_mul, pow_mul]
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FiniteGaugeAt (A L : ℕ) (C : ℝ) (f : RankinSelbergTheory.GF K (n + 1) → ℂ) (h : RankinSelbergTheory.GF K (n + 1)) : Prop :=
  ∀ t : RankinSelbergTheory.GF K (n + 1), t.val.IsDiag → f (t * h) ≠ 0 →
    (∀ i, (L : FiniteAdeles₄ K) * rtF t i ∈ IntegralFiniteAdeles₃ K) ∧ ‖f (t * h)‖ * (∏ i, af (rtF t i)) ^ A ≤ C
def HasFiniteGauge (A : ℕ) (f : RankinSelbergTheory.GF K (n + 1) → ℂ) : Prop := ∀ h, ∃ (L : ℕ) (C : ℝ), 0 < L ∧ 0 ≤ C ∧ FiniteGaugeAt A L C f h
theorem zero_le_af (x : FiniteAdeles₄ K) : 0 ≤ af x := finprod_nonneg fun _ => norm_nonneg _
theorem FiniteGaugeAt.mono {A L L' : ℕ} {C : ℝ} {f : RankinSelbergTheory.GF K (n + 1) → ℂ} {h} (H : FiniteGaugeAt A L C f h) : FiniteGaugeAt A (L * L') C f h :=
  fun t ht e => ⟨fun i => by
    have := mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) L') ((H t ht e).1 i)
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm L'] at this, (H t ht e).2⟩
theorem FiniteGaugeAt.bd {A L : ℕ} {C : ℝ} {f : RankinSelbergTheory.GF K (n + 1) → ℂ} {h} (H : FiniteGaugeAt A L C f h) (C0 : 0 ≤ C) {t : RankinSelbergTheory.GF K (n + 1)}
    (ht : t.val.IsDiag) : ‖f (t * h)‖ * (∏ i, af (rtF t i)) ^ A ≤ C := by
  by_cases e : f (t * h) = 0
  · simpa [e] using C0
  · exact (H t ht e).2
theorem HasFiniteGauge.add {A : ℕ} {f g : RankinSelbergTheory.GF K (n + 1) → ℂ} (hf : HasFiniteGauge A f) (hg : HasFiniteGauge A g) : HasFiniteGauge A (f + g) := fun h => by
  obtain ⟨L₁, C₁, p₁, c₁, H₁⟩ := hf h
  obtain ⟨L₂, C₂, p₂, c₂, H₂⟩ := hg h
  refine ⟨L₁ * L₂, C₁ + C₂, Nat.mul_pos p₁ p₂, add_nonneg c₁ c₂, fun t ht e => ⟨fun i => ?_, ?_⟩⟩
  · by_cases e₁ : f (t * h) = 0
    · have e₂ : g (t * h) ≠ 0 := fun z => e (by simp [e₁, z])
      rw [mul_comm L₁]
      exact (H₂.mono (L' := L₁) t ht e₂).1 i
    · exact (H₁.mono (L' := L₂) t ht e₁).1 i
  · have X : 0 ≤ (∏ i, af (rtF t i)) ^ A := pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_af _) _
    calc ‖(f + g) (t * h)‖ * (∏ i, af (rtF t i)) ^ A ≤ (‖f (t * h)‖ + ‖g (t * h)‖) * (∏ i, af (rtF t i)) ^ A :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) X
      _ ≤ C₁ + C₂ := by rw [add_mul]; exact add_le_add (H₁.bd c₁ ht) (H₂.bd c₂ ht)
theorem HasFiniteGauge.smul {A : ℕ} {f : RankinSelbergTheory.GF K (n + 1) → ℂ} (hf : HasFiniteGauge A f) (c : ℂ) : HasFiniteGauge A (c • f) := fun h => by
  obtain ⟨L, C, p, c₀, H⟩ := hf h
  refine ⟨L, ‖c‖ * C, p, by positivity, fun t ht e => ?_⟩
  have e' : f (t * h) ≠ 0 := fun z => e (by simp [z])
  refine ⟨(H t ht e').1, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (H t ht e').2 (norm_nonneg _)
theorem HasFiniteGauge.zero (A : ℕ) : HasFiniteGauge A (0 : RankinSelbergTheory.GF K (n + 1) → ℂ) := fun h =>
  ⟨1, 0, one_pos, le_rfl, fun t ht e => (e rfl).elim⟩
theorem eval_finiteSimpleRoot (t : RankinSelbergTheory.GF K (n + 1)) (i : Fin n) (v : Pl K) : ev v (rtF t i) = rl (cp v t) i := by
  rw [rtF, map_mul, rl, ← map_inv]; rfl
theorem isDiag_localComponent {t : RankinSelbergTheory.GF K (n + 1)} (ht : t.val.IsDiag) (v : Pl K) : (cp v t).val.IsDiag := fun i j e => by
  show ev v (t.val i j) = 0
  rw [ht e, map_zero]
theorem norm_rl_eq_one_of_mem_integralGL {v : Pl K} {x : LocalGL₆ (n + 1) v} (hx : x.val.IsDiag) (hk : x ∈ IntegralGLSubgroup v (Fin (n + 1))) (i : Fin n) : ‖rl x i‖ = 1 := by
  obtain ⟨d, rfl⟩ := diag_eq hx
  have := SymplecticTransfer.diagonal_mem_integralGL_iff.1 hk
  rw [rl_diagonal_eq_ratio, norm_mul, Units.val_inv_eq_inv_val, norm_inv, this, this]; simp
theorem nat_le (m : ℕ) (v : Pl K) : ‖ev v (m : FiniteAdeles₄ K)‖ ≤ 1 := by
  have e : ev v (m : FiniteAdeles₄ K) = toV v ((m : 𝓞 K) : K) := by simp
  rw [e]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
theorem exL (T : Finset (Pl K)) (c : Pl K → ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ v ∈ T, ‖ev v (L : FiniteAdeles₄ K)‖ * qv v ^ c v ≤ 1 := by
  have hp : ∀ v : Pl K, ∃ a : ℕ, 0 < a ∧ ‖ev v (a : FiniteAdeles₄ K)‖ ≤ (qv v)⁻¹ := fun v => by
    refine ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero fun z => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 z), ?_⟩
    have l := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) _).2 (Ideal.absNorm_mem v.asIdeal)
    have e : ev v ((Ideal.absNorm v.asIdeal : ℕ) : FiniteAdeles₄ K) = toV v (((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) : K) := by simp
    have a0 : Ideal.absNorm v.asIdeal ≠ 0 := fun z => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 z)
    have n0 : toV v (((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) : K) ≠ 0 := by simpa using a0
    rw [e]
    obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow n0
    rw [hj] at l ⊢
    rw [← zpow_neg_one]
    refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le ?_
    by_contra h
    exact absurd l (not_lt.2 (one_le_zpow₀ (SymplecticTransfer.one_lt_residueCard₇ v).le (by omega)))
  choose a a0 ha using hp
  refine ⟨∏ v ∈ T, a v ^ c v, Finset.prod_pos fun v _ => pow_pos (a0 v) _, fun v hv => ?_⟩
  have qp := SymplecticTransfer.residueCard_pos₃ v
  have e : ‖ev v ((∏ v ∈ T, a v ^ c v : ℕ) : FiniteAdeles₄ K)‖ = ‖ev v (a v : FiniteAdeles₄ K)‖ ^ c v * ‖ev v ((∏ u ∈ T.erase v, a u ^ c u : ℕ) : FiniteAdeles₄ K)‖ := by
    rw [← Finset.mul_prod_erase T (fun u => a u ^ c u) hv, Nat.cast_mul, map_mul, norm_mul, Nat.cast_pow, map_pow, norm_pow]
  rw [e]
  calc ‖ev v (a v : FiniteAdeles₄ K)‖ ^ c v * ‖ev v ((∏ u ∈ T.erase v, a u ^ c u : ℕ) : FiniteAdeles₄ K)‖ * qv v ^ c v
      ≤ ((qv v)⁻¹) ^ c v * 1 * qv v ^ c v := by
        have := ha v
        have := nat_le (K := K) (∏ u ∈ T.erase v, a u ^ c u) v
        gcongr
    _ = 1 := by rw [mul_one, ← mul_pow, inv_mul_cancel₀ qp.ne', one_pow]
theorem fg_prod (φ : ∀ v : Pl K, LocalGL₆ (n + 1) v → ℂ) (A : ℕ)
    (hS : ∀ᶠ v in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (φ v) ∧ GaugeBoundOnTorusTimesIntegral A 0 1 (φ v))
    (hg : ∀ v g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (φ v) g) :
    HasFiniteGauge A (fun a => ∏ᶠ v, φ v (cp v a)) := by
  intro h
  have gh : ∀ᶠ v in cofinite, (SymplecticTransfer.IsNormalizedSphericalGL (φ v) ∧ GaugeBoundOnTorusTimesIntegral A 0 1 (φ v)) ∧ cp v h ∈ IntegralGLSubgroup v (Fin (n + 1)) := hS.and (eventually_localComponent_mem_integral₂ h)
  let T : Finset (Pl K) := (eventually_cofinite.1 gh).toFinset
  have hT : ∀ v, v ∉ T → (SymplecticTransfer.IsNormalizedSphericalGL (φ v) ∧ GaugeBoundOnTorusTimesIntegral A 0 1 (φ v)) ∧ cp v h ∈ IntegralGLSubgroup v (Fin (n + 1)) := fun v hv => by
    by_contra e; exact hv ((eventually_cofinite.1 gh).mem_toFinset.2 e)
  choose c C C0 hLH using fun v => hg v (cp v h)
  obtain ⟨L, L0, l2⟩ := exL T c
  refine ⟨L, ∏ v ∈ T, C v, L0, Finset.prod_nonneg fun v _ => C0 v, fun t ht e => ?_⟩
  have fev : ∀ᶠ v in cofinite, φ v (cp v (t * h)) = 1 := by
    filter_upwards [hS, eventually_localComponent_mem_integral₂ (t * h)] with v h1 h2 using _root_.UnitaryConverseTheorem.sph_K h1.1 h2
  have fin : (Function.mulSupport fun v => φ v (cp v (t * h))).Finite := fev
  have nz : ∀ v, φ v (cp v (t * h)) ≠ 0 := fun v z => e (finprod_eq_zero _ v z fin)
  have loc : ∀ v, (∀ i, ‖ev v (rtF t i)‖ ≤ qv v ^ (if v ∈ T then c v else 0)) ∧
      ‖φ v (cp v (t * h))‖ * (∏ i, ‖ev v (rtF t i)‖) ^ A ≤ (if v ∈ T then C v else 1) := fun v => by
    have dv := isDiag_localComponent ht v
    have ev' : cp v (t * h) = cp v t * cp v h := map_mul _ _ _
    have nz' := nz v
    simp only [eval_finiteSimpleRoot]
    rw [ev'] at nz' ⊢
    by_cases hv : v ∈ T
    · simp only [if_pos hv]; exact hLH v _ dv nz'
    · simp only [if_neg hv]; exact (hT v hv).1.2 _ (hT v hv).2 _ dv nz'
  refine ⟨fun i => AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => ?_, ?_⟩
  · rw [map_mul, norm_mul]
    by_cases hv : v ∈ T
    · have := (loc v).1 i
      rw [if_pos hv] at this
      exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (l2 v hv)
    · have := (loc v).1 i
      rw [if_neg hv, pow_zero] at this
      exact mul_le_one₀ (nat_le L v) (norm_nonneg _) this
  · let Z : Finset (Pl K) := T ∪ fin.toFinset ∪ (eventually_cofinite.1 (eventually_localComponent_mem_integral₂ t)).toFinset
    have s1 : Function.mulSupport (fun v => φ v (cp v (t * h))) ⊆ Z := fun v hv =>
      Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (fin.mem_toFinset.2 hv)))
    have s2 : ∀ i, Function.mulSupport (fun v => ‖ev v (rtF t i)‖) ⊆ Z := fun i v hv => by
      refine Finset.mem_coe.2 (Finset.mem_union_right _ ((eventually_cofinite.1 (eventually_localComponent_mem_integral₂ t)).mem_toFinset.2 fun hk => hv ?_))
      show ‖ev v (rtF t i)‖ = 1
      rw [eval_finiteSimpleRoot]; exact norm_rl_eq_one_of_mem_integralGL (isDiag_localComponent ht v) hk i
    have ef : (∏ᶠ v, φ v (cp v (t * h))) = ∏ v ∈ Z, φ v (cp v (t * h)) := finprod_eq_prod_of_mulSupport_subset _ s1
    have ea : ∀ i, af (rtF t i) = ∏ v ∈ Z, ‖ev v (rtF t i)‖ := fun i => finprod_eq_prod_of_mulSupport_subset _ (s2 i)
    have e1 : ∏ v ∈ T, C v = ∏ v ∈ Z, (if v ∈ T then C v else 1) := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv))]
    simp only [ea]
    show ‖∏ᶠ v, φ v (cp v (t * h))‖ * _ ≤ _
    rw [ef, norm_prod, Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib, e1]
    exact Finset.prod_le_prod₀ (fun v _ => mul_nonneg (norm_nonneg _) (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) _))
      fun v _ => (loc v).2
theorem fg_cpt {A : ℕ} {f : RankinSelbergTheory.GF K (n + 1) → ℂ} (hs : SymplecticTransfer.FSmooth f) (H : HasFiniteGauge A f) {Ω : Set (RankinSelbergTheory.GF K (n + 1))} (hΩ : IsCompact Ω) :
    ∃ (L : ℕ) (C : ℝ), 0 < L ∧ 0 ≤ C ∧ ∀ t : RankinSelbergTheory.GF K (n + 1), t.val.IsDiag → ∀ g ∈ Ω, f (t * g) ≠ 0 →
      (∀ i, (L : FiniteAdeles₄ K) * rtF t i ∈ IntegralFiniteAdeles₃ K) ∧ ‖f (t * g)‖ * (∏ i, af (rtF t i)) ^ A ≤ C := by
  have hn : ∀ g : RankinSelbergTheory.GF K (n + 1), {u | SymplecticTransfer.rt (g⁻¹ * u) f = f} ∈ 𝓝 g := fun g =>
    ((hs.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp))
  obtain ⟨T, -, hc⟩ := hΩ.elim_nhds_subcover _ fun g _ => hn g
  choose L C p c₀ hH using H
  refine ⟨∏ h ∈ T, L h, ∑ h ∈ T, C h, Finset.prod_pos fun h _ => p h, Finset.sum_nonneg fun h _ => c₀ h, fun t ht g hg e => ?_⟩
  obtain ⟨h, hT, eh⟩ := Set.mem_iUnion₂.1 (hc hg)
  have eq : f (t * g) = f (t * h) := by
    have := congrFun eh (t * h)
    rw [SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_inv_cancel_left] at this
    exact this
  rw [eq] at e ⊢
  have := (hH h).mono (L' := ∏ u ∈ T.erase h, L u) t ht e
  rw [Finset.mul_prod_erase T L hT] at this
  exact ⟨this.1, this.2.trans (Finset.single_le_sum (f := C) (fun u _ => c₀ u) hT)⟩
end UnitaryConverseTheorem.Cp.LocalGauges
end
end

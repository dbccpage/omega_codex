import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.Independence

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {V : Subgroup Y.Q}
variable (D V) in
def logWordSpan (n : ℕ) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {f | ∃ (w : List D) (l : _), n ≤ w.length ∧ IsZeroExtendedHom V l ∧ f = w.foldr (lg ·.1) l}
theorem logWordSpan_antitone {n n' : ℕ} (h : n ≤ n') : logWordSpan D V n' ≤ logWordSpan D V n := Submodule.span_mono fun _ ⟨w, l, a, b⟩ => ⟨w, l, h.trans a, b⟩
section
variable (sm : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (V : Set Y.Q))
include sm o
theorem form_logWord (w : List D) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V l) : IsZeroExtendedHom V (w.foldr (lg ·.1) l) := by
  induction w with
  | nil => exact h
  | cons t w i => exact F.log_form_isForm (sm _ t.2) o i
theorem form_of_mem_logWordSpan {n f} (h : f ∈ logWordSpan D V n) : IsZeroExtendedHom V f := Ho_of_mem_span (Submodule.span_mono (by rintro _ ⟨w, l, _, a, rfl⟩; exact form_logWord sm o w a) h)
theorem log_sub_smul {t} (ht : t ∈ D) {f g : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V f) (b : IsZeroExtendedHom V g) (c : ℂ_[p]) : lg t (f - c • g) = lg t f - c • lg t g := by
  have := F.lg_add_smul_of_form (sm t ht) o a b (-c)
  simpa only [neg_smul, ← sub_eq_add_neg] using this
theorem log_smul_form {t} (ht : t ∈ D) {g : Y.Q → ℂ_[p]} (b : IsZeroExtendedHom V g) (c : ℂ_[p]) : lg t (c • g) = c • lg t g := by
  have := F.lg_add_smul_of_form (sm t ht) o (F.formSubmodule V).zero_mem b c
  simpa only [zero_add, F.log_zero_form] using this
theorem log_mem_logWordSpan_succ {t} (ht : t ∈ D) {n f} (h : f ∈ logWordSpan D V n) : lg t f ∈ logWordSpan D V (n + 1) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w, l, a, b, rfl⟩ := h
    exact Submodule.subset_span ⟨⟨t, ht⟩ :: w, l, by simpa using a, b, rfl⟩
  | zero => rw [F.log_zero_form]; exact zero_mem _
  | add f g a b i j =>
    have := F.lg_add_smul_of_form (sm t ht) o (form_of_mem_logWordSpan sm o a) (form_of_mem_logWordSpan sm o b) 1
    rw [one_smul, one_smul] at this
    rw [this]; exact add_mem i j
  | smul c f a i => rw [log_smul_form sm o ht (form_of_mem_logWordSpan sm o a)]; exact Submodule.smul_mem _ c i
omit o in
theorem logWord_indicator {W : Subgroup Y.Q} (oW : IsOpen (W : Set Y.Q)) (w : List D) (l : Y.Q → ℂ_[p]) : w.foldr (lg ·.1) (Set.indicator W l) = Set.indicator W (w.foldr (lg ·.1) l) := by
  induction w with
  | nil => rfl
  | cons t w i => rw [List.foldr_cons, i, F.lg_indicator₂ (sm _ t.2) oW]; rfl
theorem logWordSpan_eq_bot_of_lt {k n : ℕ} (mx : Mx D k) (kn : k < n) : logWordSpan D V n = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨w, l, a, h, rfl⟩
  obtain ⟨W, le, cW⟩ := F.exists_cr_le_of_isOpen o
  have z : w.foldr (lg ·.1) (Set.indicator W l) = 0 := by_contra fun ne => absurd ((mx w.length).2 ⟨W, cW, w, _, rfl, (Ho_indicator_and_eq_zero_of_restrict h cW.1 le).1, ne⟩) (by omega)
  rw [logWord_indicator sm cW.1] at z
  exact (Ho_indicator_and_eq_zero_of_restrict (form_logWord sm o w h) cW.1 le).2 fun y m => by
    have := congrFun z y
    rwa [Set.indicator_of_mem (show y ∈ (W : Set Y.Q) from m)] at this
theorem logWordSpan_le_longestWordImages {k : ℕ} (mx : Mx D k) : logWordSpan D V k ≤ LongestWordImages D k V := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, l, a, h, rfl⟩
  rcases a.eq_or_lt with e | e
  · exact Submodule.subset_span ⟨w, l, e.symm, h, rfl⟩
  · have : w.foldr (lg ·.1) l ∈ logWordSpan D V (k + 1) := Submodule.subset_span ⟨w, l, e, h, rfl⟩
    rw [logWordSpan_eq_bot_of_lt sm o mx k.lt_succ_self] at this
    rw [(Submodule.mem_bot _).1 this]; exact zero_mem _
end
def l1U (V : Subgroup Y.Q) (u t : MulAut Y.Q) (a : ℕ) : Prop := Continuous u ∧ IsOpenInvariant u V ∧ (∃ m, EqOnHomology V ((pb u - 1) ^ m) 0) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → lg u l = (a : ℂ_[p]) • lg t l
theorem log_eq_sum_pullback_sub_one_pow {u : MulAut Y.Q} {m : ℕ} (z : EqOnHomology V ((pb u - 1) ^ m) 0) {f : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V f) : lg u f = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • ((pb u - 1) ^ (i + 1)) f := by
  have := P.log_pow_form_eq_smul (⟨m, z, rfl⟩ : IsUnipotentLogarithm V u _) 1 h
  rw [pow_one, one_smul] at this
  rw [this]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
theorem exists_pow_eq_pow_mul_conj_of_characteristic {τ v : MulAut Y.Q} {w : Y.Q} {W : Subgroup Y.Q} (cW : IsOpenCharacteristicSubgroup W) (cτ : Continuous τ) (e : v = τ * conj w) (hw : w ∈ W) (j : ℕ) : ∃ g ∈ W, v ^ j = τ ^ j * conj g := by
  induction j with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ j i =>
    obtain ⟨g, hg, eg⟩ := i
    refine ⟨τ⁻¹ g * w, mul_mem (cW.2 _ (continuous_inv_mulAut_of_t2 cτ) _ hg) hw, ?_⟩
    rw [pow_succ, eg, e, pow_succ]
    exact MulEquiv.ext fun y => by simp [mul_assoc]
theorem twistedUnipotentPower_of_eq_pow_mul_conj {t u : MulAut Y.Q} {q : Y.Q} {a : ℕ} (st : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (e : u = t ^ a * conj q) (ke : IsOpenInvariant u V) {m : ℕ} (z : EqOnHomology V ((pb u - 1) ^ m) 0) : l1U V u t a := by
  have c := st.1
  have cu : Continuous u := e ▸ (continuous_coe_pow c a).comp (hasMultiplier_conj_one q).1
  refine ⟨cu, ke, ⟨m, z⟩, fun l h => ?_⟩
  obtain ⟨W, cW, le⟩ := exists_Cr_subset_of_isOpen Y ke.1 (one_mem V)
  have := W.quotient_finite_of_isOpen cW.1
  let f : ℕ → Y.Q := fun i => i.rec 1 fun _ y => (t ^ a)⁻¹ y * q
  have f1 : ∀ i, u ^ i = (t ^ a) ^ i * conj (f i) := fun i => i.rec (by simp [f]) fun i w => by
    rw [pow_succ, w, e, pow_succ]
    exact MulEquiv.ext fun y => by simp [f, mul_assoc]
  have f2 : ∀ d i, (f i)⁻¹ * f (d + i) ∈ W → f d ∈ W := fun d i => i.rec (fun o => by simpa [f] using o) fun i w o => w (by
    simpa [show f (d + (i + 1)) = (t ^ a)⁻¹ (f (d + i)) * q from rfl, show f (i + 1) = (t ^ a)⁻¹ (f i) * q from rfl, mul_assoc] using cW.2 _ (continuous_coe_pow c a) _ ((normal_of_Cr cW).conj_mem _ o q))
  obtain ⟨d, d0, f3⟩ : ∃ d ≠ 0, f d ∈ W := by
    obtain ⟨i, j, o, w⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (f i : Y.Q ⧸ W)
    wlog lt : i < j generalizing i j
    · exact this j i o.symm w.symm (o.lt_or_gt.resolve_left lt)
    exact ⟨j - i, by omega, f2 _ i (by rw [Nat.sub_add_cancel lt.le]; exact QuotientGroup.eq.1 w)⟩
  have key : ∀ j y, l (((u ^ d) ^ j) y) = l ((((t ^ a) ^ d) ^ j) y) := fun j y => by
    obtain ⟨g, hg, eg⟩ := exists_pow_eq_pow_mul_conj_of_characteristic cW (continuous_coe_pow (continuous_coe_pow c a) d) (f1 d) f3 j
    have := congrFun (form_comp_conj h (le (cW.2 _ (continuous_coe_pow (continuous_coe_pow (continuous_coe_pow c a) d) j) _ hg))) ((((t ^ a) ^ d) ^ j) y)
    rw [eg]
    simpa [MulAut.mul_apply, MulAut.conj_apply, map_mul] using this
  have e1 : lg (u ^ d) l = lg ((t ^ a) ^ d) l := funext fun y => by simp only [lg, key]
  have e2 := P.log_pow_form_eq_smul (⟨m, z, rfl⟩ : IsUnipotentLogarithm V u _) d h
  have e3 := P.log_pow_form_eq_smul (⟨m, z, rfl⟩ : IsUnipotentLogarithm V u _) 1 h
  have e4 : lg ((t ^ a) ^ d) l = ((a * d : ℕ) : ℂ_[p]) • lg t l := by
    rw [← pow_mul]
    obtain ⟨N', b, c'⟩ := F.exists_cr_le_of_isOpen ke.1
    obtain ⟨_, dd⟩ := F.tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero st c' 2
    obtain ⟨_, v, _⟩ := dd l (logarithmCondition_mono (matrixLog_ho h) b le_rfl)
    exact funext fun y => (v (a * d) y).limUnder_eq
  rw [pow_one, one_smul] at e3
  refine smul_right_injective _ (Nat.cast_ne_zero.2 d0 : (d : ℂ_[p]) ≠ 0) ?_
  show (d : ℂ_[p]) • lg u l = (d : ℂ_[p]) • ((a : ℂ_[p]) • lg t l)
  rw [Nat.cast_smul_eq_nsmul, e3, ← e2, e1, e4, smul_smul, Nat.cast_mul, mul_comm]
section
variable (sm : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (V : Set Y.Q)) {k : ℕ} (mx : Mx D k) {u t : MulAut Y.Q} {a : ℕ} (ht : t ∈ D) (U : l1U V u t a)
include sm o mx ht U
theorem pullback_sub_one_pow_mem_logWordSpan_succ : ∀ d n : ℕ, k + 1 ≤ n + d → ∀ j, 1 ≤ j → ∀ f ∈ logWordSpan D V n, ((pb u - 1) ^ j) f ∈ logWordSpan D V (n + 1) := by
  obtain ⟨-, -, ⟨m, z⟩, e⟩ := U
  intro d
  induction d with
  | zero =>
    intro n h j _ f hf
    rw [logWordSpan_eq_bot_of_lt sm o mx (by omega)] at hf
    rw [(Submodule.mem_bot _).1 hf, map_zero]; exact zero_mem _
  | succ d ih =>
    intro n h
    have inner : ∀ c j : ℕ, m ≤ j + c → 1 ≤ j → ∀ f ∈ logWordSpan D V n, ((pb u - 1) ^ j) f ∈ logWordSpan D V (n + 1) := by
      intro c
      induction c with
      | zero =>
        intro j hj _ f hf
        rw [← Nat.sub_add_cancel (show m ≤ j by omega), pow_add, Module.End.mul_apply, z f (form_of_mem_logWordSpan sm o hf), LinearMap.zero_apply, map_zero]
        exact zero_mem _
      | succ c ic =>
        intro j hj j1 f hf
        by_cases mj : m ≤ j
        · exact ic j (by omega) j1 f hf
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hf' := form_of_mem_logWordSpan sm o hf
        have id := log_eq_sum_pullback_sub_one_pow z hf'
        rw [e f hf', Finset.sum_range_succ'] at id
        have xf : (pb u - 1) f = (a : ℂ_[p]) • lg t f - ∑ i ∈ Finset.range m', ((-1) ^ (i + 1) / ((i + 1 : ℕ) + 1) : ℂ_[p]) • ((pb u - 1) ^ (i + 1 + 1)) f := by
          rw [id]; simp
        rw [pow_succ, Module.End.mul_apply, xf, map_sub, map_sum]
        refine sub_mem ?_ (sum_mem fun i _ => ?_)
        · have g : (a : ℂ_[p]) • lg t f ∈ logWordSpan D V (n + 1) := Submodule.smul_mem _ _ (log_mem_logWordSpan_succ sm o ht hf)
          rcases Nat.eq_zero_or_pos j' with rfl | q
          · simpa using g
          · exact logWordSpan_antitone (Nat.le_succ _) (ih (n + 1) (by omega) j' q _ g)
        · rw [map_smul, ← Module.End.mul_apply, ← pow_add]
          exact Submodule.smul_mem _ _ (ic _ (by omega) (by omega) f hf)
    exact fun j => inner m j (by omega)
theorem pullback_sub_one_mem_logWordSpan_succ {n f} (hf : f ∈ logWordSpan D V n) : (pb u - 1) f ∈ logWordSpan D V (n + 1) := by simpa using pullback_sub_one_pow_mem_logWordSpan_succ sm o mx ht U (k + 1) n (by omega) 1 le_rfl f hf
theorem smul_log_sub_mem_logWordSpan_add_two {n f} (hf : f ∈ logWordSpan D V n) : (a : ℂ_[p]) • lg t f - (pb u - 1) f ∈ logWordSpan D V (n + 2) := by
  have X := pullback_sub_one_pow_mem_logWordSpan_succ sm o mx ht U
  have X1 := pullback_sub_one_mem_logWordSpan_succ sm o mx ht U hf
  obtain ⟨-, -, ⟨m, z⟩, e⟩ := U
  have hf' := form_of_mem_logWordSpan sm o hf
  have id := log_eq_sum_pullback_sub_one_pow z hf'
  rw [e f hf'] at id
  cases m with
  | zero =>
    have f0 : f = 0 := by simpa using z f hf'
    rw [f0, F.log_zero_form, smul_zero, map_zero, sub_zero]; exact zero_mem _
  | succ m =>
    rw [Finset.sum_range_succ'] at id
    have : (a : ℂ_[p]) • lg t f - (pb u - 1) f = ∑ i ∈ Finset.range m, ((-1) ^ (i + 1) / ((i + 1 : ℕ) + 1) : ℂ_[p]) • ((pb u - 1) ^ (i + 1 + 1)) f := by
      rw [id]; simp
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    rw [pow_succ, Module.End.mul_apply]
    exact X (k + 1) (n + 1) (by omega) (i + 1) (by omega) _ X1
end
end ProPGrothendieck.SO.A

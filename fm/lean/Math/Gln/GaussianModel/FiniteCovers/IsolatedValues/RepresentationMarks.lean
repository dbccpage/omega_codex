import Gln.GaussianModel.FiniteCovers.IsolatedValues.Cells.LongCells
import Gln.GaussianModel.FiniteCovers.Cells.PrimeEquidistribution

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Entropy Probes Set Real MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z}

variable (P) in
structure Scene extends Coef Z where
  G : Gauss P.c.C
  disjoint : Disjoint G.sites P.sites
  noDiffusion : HasNoDiffusionPart P.energy P.ι
  polynomial : toCoef.IsPolynomial P.ι
  long : a ≠ 0 → LongBoundedAssumption P G toCoef

namespace Scene
variable (S : Scene P) {n : ℕ}

theorem exists_round : ∃ (C : ℕ) (r : ℕ → Z → Z), ∀ n, S.IsRounding n (r n) ∧ HasCells P (r n) (C * (1 + S.a * n)) :=
  Cheapness.exists_round _ S.noDiffusion S.polynomial

def round (n : ℕ) : Z → Z := S.exists_round.choose_spec.choose n

theorem isRounding (n : ℕ) : S.IsRounding n (S.round n) := (S.exists_round.choose_spec.choose_spec n).1

include S in
theorem rate : HasRate P.D P.θ := HasNoDiffusionPart.hasRate (C := P.M.toCurve) S.noDiffusion

theorem constW_flag {Ω : Type} {α : Type*} (M : Model S.G Ω) (k : Ω → α) : (M.flag k).In P.ConstW :=
  fun t => ⟨M.const_flag k t, (M.on_flag k t).imp fun _ h => ⟨h.1.trans S.disjoint.subset_compl_right, h.2⟩⟩

theorem constW_neg {Ω : Type} {α : Type*} (M : Model S.G Ω) (k : Ω → α) : (M.neg k).In P.ConstW :=
  fun t => ⟨M.const_neg k t, (M.on_neg k t).imp fun _ h => ⟨h.1.trans S.disjoint.subset_compl_right, h.2⟩⟩

theorem _root_.FiniteCoverTheory.Isolation.isLat_constW : IsLat P.ConstW :=
  ⟨⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩, fun a b => ⟨Class.inf _ a.1 b.1, Class.inf _ a.2 b.2⟩,
    fun a b => ⟨Class.sup _ a.1 b.1, Class.sup _ a.2 b.2⟩⟩

def mark (M : Model S.G (Box S.D n)) (k : ReadingData) (U : ℝ) : Mark P where
  y z := (√U)⁻¹ • M.flag (k.var (S.form (S.round n z)))
  stepwise := (S.isRounding n).stepwise.comp fun z => (√U)⁻¹ • M.flag (k.var (S.form z))
  rat _ t := P.rat_of_const ((S.constW_flag M _).smul isLat_constW _ t).1
  inW _ t := ((S.constW_flag M _).smul isLat_constW _ t).2

def test {u : Push} (M : Model S.G (Box S.D n × u.κ)) (U : ℝ) (z : Z) : L.SubspaceFlag := (√U)⁻¹ • M.neg (u.var (S.dir (S.round n z)))

theorem cellIn_mark (M : Model S.G (Box S.D n)) (k U) : CellIn P.ConstW (S.mark M k U).y :=
  ⟨(S.mark M k U).stepwise, fun _ => (S.constW_flag M _).smul isLat_constW _⟩

theorem cellIn_test {u : Push} (M : Model S.G (Box S.D n × u.κ)) (U) : CellIn P.ConstW (S.test M U) :=
  ⟨(S.isRounding n).stepwise.comp fun z => (√U)⁻¹ • M.neg (u.var (S.dir z)), fun _ => (S.constW_neg M _).smul isLat_constW _⟩

theorem exists_hasCells : ∃ K ≥ 0, ∀ ⦃n : ℕ⦄ ⦃Q : ℝ⦄, 2 ≤ Q → (S.a = 0 ∨ n ≤ Q) → HasCells P (S.round n) (K * Q) := by
  refine ⟨S.exists_round.choose * (1 + S.a), by positivity, fun n Q q low => (S.exists_round.choose_spec.choose_spec n).2.mono ?_⟩
  rw [mul_assoc]; gcongr
  obtain e | l := low
  · simp [e]; linarith
  · grw [l]; linarith

theorem isBoundedTestFunction_comp_round : ∀ᶠ C in Filter.atTop, ∀ ⦃n : ℕ⦄ ⦃Q : ℝ⦄ (Φ : Z → L.SubspaceFlag) (ξ : ℝ), (∀ z, (Φ z).In P.ConstW) → 2 ≤ Q → (S.a = 0 ∨ n ≤ Q) →
    IsBoundedTestFunction P C Q ξ fun z => Φ (S.round n z) := by
  obtain ⟨K, p, c⟩ := S.exists_hasCells
  filter_upwards [Cheapness.eventually_pow (2 * K) 3] with C big n Q Φ ξ w q low
  exact (c q low).isBoundedTestFunction_comp (S.isRounding n).stepwise (by positivity) Φ w (by linarith [big q])

theorem representation_mark_bound : ∀ᶠ C in Filter.atTop, ∀ ⦃n : ℕ⦄ (M : Model S.G (Box S.D n)) ⦃k : ReadingData⦄ ⦃U Q : ℝ⦄, 2 ≤ n → 2 ≤ Q → k.bits ≤ U → k.cap ≤ n →
    k.Tame n → (S.a = 0 ∨ n ≤ Q ∨ k.IsLong n (Q ^ C)) → (S.mark M k U).IsStepwiseBoundedMark C Q := by
  obtain ⟨K, p, c⟩ := S.exists_hasCells
  obtain ⟨A, cross⟩ := S.exists_crosses
  choose! B long using S.long
  filter_upwards [Cheapness.eventually_pow (6 * (K + 1)) 5, Cheapness.eventually_pow (4 * (A + 1) * (S.a + 1)) 1, Filter.eventually_ge_atTop (6 * B)]
    with C big high six n M k U Q two q bits cap tame h
  have short {n} (low) (Φ w e) := Cheapness.mark_bound_of_stepwise (Q := Q) (C := C) (S.mark M k U) (c q low) (S.isRounding n).stepwise (by positivity) Φ w e
    (by positivity) (by linarith [big q, pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 4 ≤ 5 by norm_num)])
  by_cases low : S.a = 0 ∨ n ≤ Q
  · exact short low (fun z => (√U)⁻¹ • M.flag (k.var (S.form z))) (fun _ => (S.constW_flag M _).smul isLat_constW _) rfl
  obtain e | pos := (Basics.cap_nonneg k).eq_or_lt
  · have this (c) : M.flag (k.var c) = 0 := Flag.norm_eq_zero.1 <| (M.norm_flag _).trans (sqrt_eq_zero'.2 ((k.ent_le _).trans (by simp [ReadingData.bits, ← e])))
    exact short (n := 0) (.inr (by simp; linarith)) (fun _ => 0) (fun _ => isLat_constW.zero) (by simp [mark, this])
  replace h := (or_assoc.2 h).resolve_left low
  have b : 0 < k.bits := div_pos pos (log_pos one_lt_two)
  have a0 := S.a.cast_nonneg (α := ℝ)
  have A0 := A.cast_nonneg (α := ℝ)
  have : 0 ≤ A * S.a * Q ∧ 0 ≤ S.a * Q ∧ A ≤ A * Q := ⟨by positivity, by positivity, by nlinarith⟩
  obtain ⟨_, _, _⟩ := this
  have level := Cheapness.le_level h ⟨pos, cap⟩ two (by positivity)
  specialize high q
  refine Cheapness.mark_bound_of_smul_normal _ (((long (not_or.1 low).1) two (q.trans (le_self_pow₀ (by linarith) (by norm_num))) (S.isRounding n)).1 M ⟨pos, cap⟩ tame
    (Cheapness.reading_isLong_mono h (by positivity) (pow_mul Q .. ▸ pow_le_pow_right₀ (by linarith) six))) (S.mark M k k.bits).cellIn
    (funext fun _ => Cheapness.rescale b U _) ⟨sqrt_pos.2 (div_pos b (by linarith)), sqrt_le_one.2 (div_le_one_of_le₀ bits (by linarith))⟩ q six
    fun z l => ⟨.smul ⟨_, M.law_flag _⟩ _, ?_⟩
  have near := (S.isRounding n).near (z := z) (by grw [l]; linarith)
  have le : A * S.a * |Z.pos z| ≤ n := by grw [l]; linarith
  have s := (cross n (Nat.cast_le (α := ℝ).1 (by linarith)) (θ := 1) (y' := S.round n z) le (by simpa) near (by simpa)).sized
  grw [Flag.norm_smul _ (by positivity), M.norm_flag, ← Cheapness.le_ent (Cheapness.reading_isLong_mono h two_pos (by linarith)) pos s, ← sqrt_inv,
    ← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (by field_simp; norm_num)

theorem isBoundedTestFunction_test : ∀ᶠ C : ℕ in Filter.atTop, ∀ ⦃n : ℕ⦄ ⦃u : Push⦄ (M : Model S.G (Box S.D n × u.κ)) ⦃U Q ξ : ℝ⦄, 2 ≤ n → 2 ≤ Q → u.bits ≤ Q * U →
    C * S.a * |ξ| ≤ n → (S.a = 0 ∨ n ≤ Q ∨ u.IsLong n (Q ^ C)) → IsBoundedTestFunction P C Q ξ (S.test M U) := by
  choose! B long using S.long
  filter_upwards [S.isBoundedTestFunction_comp_round, Filter.eventually_ge_atTop (2 * B)] with C short big n u M U Q ξ two q bits near h
  by_cases low : S.a = 0 ∨ n ≤ Q
  · exact short (fun z => (√U)⁻¹ • M.neg (u.var (S.dir z))) ξ (fun _ => (S.constW_neg M _).smul isLat_constW _) q low
  obtain e | b := le_or_gt u.bits 0
  · have this (v) : M.neg (u.var v) = 0 := Flag.norm_eq_zero.1 <| (M.norm_neg _).trans (sqrt_eq_zero'.2 ((u.given_id v).trans_le e))
    unfold test
    simpa [this] using short (n := 0) (fun _ => 0) ξ (fun _ => isLat_constW.zero) q (.inr (by simp; linarith))
  have a := (not_or.1 low).1
  have U0 : 0 < U := by nlinarith
  rw [show S.test M U = fun z => √(u.bits / U) • S.test M u.bits z from funext fun _ => Cheapness.rescale b U _]
  refine Cheapness.isBoundedTestFunction_smul ((long a two (by nlinarith) (S.isRounding n)).2 M ((div_pos_iff_of_pos_right (log_pos one_lt_two)).1 b)
    (Cheapness.push_mono ((or_assoc.2 h).resolve_left low) (pow_mul Q .. ▸ pow_le_pow_right₀ (by linarith) big)) (near.trans' ?_))
    ((S.cellIn_test M _).mono fun _ => And.right) ⟨by positivity, sqrt_le_iff.2 ⟨by positivity, ((div_le_iff₀ U0).2 bits).trans (by nlinarith)⟩⟩ big
  gcongr; exact_mod_cast (Nat.le_mul_of_pos_right C (Nat.pos_of_ne_zero a)).trans' (by omega)

include S in
theorem eventually_strip_isTestProfile : ∀ᶠ C in Filter.atTop, ∀ ⦃Q h ℓ η : ℝ⦄ (ξ : ℝ), 2 ≤ Q → η ≤ 1 / 2 → ℓ ∈ Icc Q⁻¹ η → h ∈ Ioc 0 (Q ^ (C : ℕ))⁻¹ →
    P.IsTestProfile (strip h ξ ℓ) ξ η := Cheapness.eventually_strip_isTestProfile_of_energy S.noDiffusion

end Scene

end FiniteCoverTheory.Isolation

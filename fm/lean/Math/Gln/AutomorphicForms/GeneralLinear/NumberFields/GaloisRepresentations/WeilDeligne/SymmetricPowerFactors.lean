import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SpecialUnitaryMean

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar haarOn)
open GaussianFoundations.Lie (S3)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Cuspidal BoundedParameterInverseRoots
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil Constants)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace FlatLc
open PartsLc
open GeneralLinearForms.Deligne (cosetMean)
open GeneralLinearForms.Deligne.ShellInnerProducts (residueCpow_add)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {ε : Constants} {φ φ₀ ψ φ' φ₀' ψ' τ : CompletionLanglandsSubgroup t → ℂ} {β : Multiset ℂ}

def mean (ψ : CompletionLanglandsSubgroup t → ℂ) (g : CompletionLanglandsSubgroup t) : ℂ := cosetMean t (Function.extend Subtype.val ψ 0) g
omit [AdeleTopologyProperties K] in
theorem mean_add (h : Continuous ψ) (h' : Continuous ψ') (g) : mean (ψ + ψ') g = mean ψ g + mean ψ' g := by
  obtain ⟨_, ν, _, _, e⟩ := exists_measure t
  have := continuous_inl (t := t)
  simp only [mean, cosetMean, e]
  exact integral_add (QuaternionForms.Factors.integrable ν (by fun_prop)) (QuaternionForms.Factors.integrable ν (by fun_prop))
omit [AdeleTopologyProperties K] in
theorem mean_mul (h : ∀ g τ, φ (g * inl τ) = φ g) (g) : mean (φ * ψ) g = φ g * mean ψ g := by
  obtain ⟨_, ν, _, _, e⟩ := exists_measure t
  simp only [mean, cosetMean, e, Pi.mul_apply, h, integral_const_mul]
omit [AdeleTopologyProperties K] in
theorem mean_nu (s : ℂ) (g) : mean (nu s * ψ) g = nu s g * mean ψ g := mean_mul (fun g τ => by rw [nu_mul, nu_of_deg s (g := inl τ) τ.1.2, mul_one]) g
theorem nu_eq (hp : PlaceOf t v) (s : ℂ) {g : CompletionLanglandsSubgroup t} {j : ℕ} (h : WeilGroup.deg g.1.1 = primeDegreeK v * j) : nu s g = qs v s ^ j := by
  obtain ⟨F, -, d, -⟩ := exists_frobenius hp
  rw [← nu_of_deg_eq hp s d, ← nu_pow, nu, nu, deg_pow, d, h, mul_comm (j : ℤ)]
theorem mean_roots (hp : PlaceOf t v) (h : Eff φ) (r : Roots v φ β) {g : CompletionLanglandsSubgroup t} {j : ℕ} (d : WeilGroup.deg g.1.1 = primeDegreeK v * j) : mean φ g = (β.map (sp (q v) j g.1.2)).sum := by
  rcases j.eq_zero_or_pos with rfl | k
  swap
  · exact r.2 g g.2 ⟨j, k⟩ d
  obtain ⟨_, ν, _, _, e⟩ := exists_measure t
  rw [← mean_zero hp (fun g j hj => (e φ g).symm.trans (r.2 g g.2 j hj)) h r.1, mean, cosetMean, e,
    ← integral_mul_left_eq_self (fun τ => φ (spin g.1.2 * inl τ)) ⟨⟨g.1.1, d.trans (mul_zero _)⟩, g.2⟩]
  exact congrArg _ (funext fun τ => congrArg φ (Subtype.ext (Prod.ext (one_mul _).symm rfl)))
theorem norm_one (hp : PlaceOf t v) (h : Eff φ) (r : Roots v φ β) (n : NoMonodromy φ) : ∀ z ∈ β, ‖z‖ = 1 := fun x hx => by
  obtain ⟨_, ν, _, _, e⟩ := exists_measure t
  have z := mean_zero hp (fun g j hj => (e φ g).symm.trans (r.2 g g.2 j hj)) h r.1
  have a := z S3.I
  simp only [fun τ => n (spin S3.I * inl τ) (spin 1 * inl τ) rfl] at a
  have b := (z 1).symm.trans a
  rw [sum_spinChar_at_zero, sum_spinChar_at_zero, ofReal_inj, spin_one] at b
  have c := Multiset.sum_map_le_sum_map (s := β) (fun z => spinChar (wt v z) S3.I) (fun _ => (1 : ℝ)) fun z _ => by
    rw [QuaternionForms.spinChar_of_re_eq_zero rfl]
    split_ifs
    exacts [(le_abs_self _).trans (abs_neg_one_pow _).le, zero_le_one]
  rw [← b, Multiset.map_const', Multiset.sum_replicate, nsmul_one, Nat.cast_le] at c
  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (wt v) hx)
  exact (wt_eq_zero r.1 hx).1 (by omega)
omit [AdeleTopologyProperties K] in
theorem half (k : ℕ) : qs v ((k : ℂ) / 2) = (q v ^ (-(k : ℝ) / 2) : ℝ) := by
  rw [qs, ofReal_cpow (zero_le_one.trans (one_lt_q v).le)]; congr 1; push_cast; ring
omit [AdeleTopologyProperties K] in
theorem unit {z : ℂ} (h : ‖z‖ = 1) (k : ℕ) : ‖z * qs v ((k : ℂ) / 2)‖ = q v ^ (-(k : ℝ) / 2) ∧ z * qs v ((k : ℂ) / 2) / ‖z * qs v ((k : ℂ) / 2)‖ = z ∧
    ⌊-2 * Real.logb (q v) ‖z * qs v ((k : ℂ) / 2)‖⌋₊ = k := by
  have := one_lt_q v
  have a : 0 < q v ^ (-(k : ℝ) / 2) := by positivity
  have e : ‖z * qs v ((k : ℂ) / 2)‖ = q v ^ (-(k : ℝ) / 2) := by rw [norm_mul, h, half, one_mul, norm_real, Real.norm_of_nonneg a.le]
  refine ⟨e, by rw [e, half, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 a.ne')], ?_⟩
  rw [e, Real.logb_rpow (by positivity) this.ne', show -2 * (-(k : ℝ) / 2) = k by ring, Nat.floor_natCast]
theorem prod_qs_eq_qs_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) : ∏ i ∈ s, qs v (f i) = qs v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [qs]
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, residueCpow_add]
theorem gauss (k : ℕ) : ∑ j ∈ Finset.range k, (j : ℂ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem mean_unit (hp : PlaceOf t v) (h : Eff τ) (r : Roots v τ β) (n : NoMonodromy τ) {g : CompletionLanglandsSubgroup t} {j : ℕ} (d : WeilGroup.deg g.1.1 = primeDegreeK v * j) : mean τ g = FunctorialLifts₂.ps j β :=
  (mean_roots hp h r d).trans (congrArg _ (Multiset.map_congr rfl fun z m => by simp [sp, norm_one hp h r n z m, QuaternionForms.spinChar_zero]))
theorem factors_sym (hp : PlaceOf t v) (F : St_factors v t ε) (h : Eff τ) (n : NoMonodromy τ) {E} (f : Factors v ε τ β E) (k : ℕ) :
    Factors v ε (τ * sym k) (β.map (· * qs v ((k : ℂ) / 2))) fun s => E s ^ (k + 1) * (β.map fun z => (-z * qs v (s - 1 / 2)) ^ k).prod := by
  obtain ⟨r, -, e⟩ := (F.bounded _ _ _ h).1 f
  have u := norm_one hp h r n
  refine (F.bounded _ _ _ (h.mul (eff_sym k))).2 ⟨⟨Multiset.forall_mem_map_iff.2 fun z m => ⟨k, (unit (u z m) k).1⟩, fun g hg j d => ?_⟩, ?_, fun y => ?_⟩
  · refine (congrArg (mean · ⟨g, hg⟩) (mul_comm _ _)).trans ((mean_mul (fun g τ => congrArg (fun c => (spinChar k c : ℂ)) (mul_one _)) _).trans ?_)
    rw [mean_unit hp h r n d, FunctorialLifts₂.ps, ← Multiset.sum_map_mul_left, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z m => by rw [Function.comp, sp, (unit (u z m) k).2.1, (unit (u z m) k).2.2, mul_comm]; rfl)
  · obtain ⟨m, c, -, b⟩ := F.monomial _ _ _ f
    convert Laurent.const_mul_zpow_mem_laurent (v := v) (c ^ (k + 1) * (β.map fun z => (-z * qs v (-(1 / 2))) ^ k).prod) (m * (k + 1 : ℕ) + (k * β.card : ℕ)) using 2 with s
    have : qs v s ≠ 0 := by simp [qs, (one_pos.trans (one_lt_q v)).ne']
    rw [b, zpow_add₀ this, _root_.zpow_mul, _root_.zpow_natCast, _root_.zpow_natCast, mul_mul_mul_comm, mul_pow, pow_mul, ← Multiset.prod_replicate β.card, ← Multiset.map_const', ← Multiset.prod_map_mul]
    congr 3 with z
    rw [sub_eq_neg_add, residueCpow_add, ← mul_pow, mul_assoc]
  · have w z (m : z ∈ β) : ‖z * qs v (y * I)‖ = 1 := by rw [norm_mul, u z m, qs, norm_cpow_eq_rpow_re_of_pos (one_pos.trans (one_lt_q v))]; simp
    have a : Deligne.onWeil t (Function.extend Subtype.val (τ * sym k) 0) * Deligne.normPow t y = (k + 1) • (Deligne.onWeil t (Function.extend Subtype.val τ 0) * Deligne.normPow t y) := by
      funext x
      have (f : CompletionLanglandsSubgroup t → ℂ) : Deligne.onWeil t (Function.extend Subtype.val f 0) x = f ⟨(x.1, 1), x.2⟩ := Subtype.val_injective.extend_apply f 0 ⟨(x.1, 1), x.2⟩
      simp [this, sym, QuaternionForms.spinChar_at_one]; ring
    simp only [e, Deligne.factor, a, AddChar.map_nsmul_eq_pow, Deligne.monodromy, Multiset.map_map, add_sub_cancel_left]
    rw [Multiset.map_congr rfl (g := fun _ => 1) fun z m => by simp [-norm_mul, -Complex.norm_mul, w z m], Multiset.prod_map_one, mul_one, Circle.coe_pow]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun z m => ?_))
    simp only [Function.comp]
    rw [mul_right_comm z, neg_div, (unit (w z m) k).2.1, (unit (w z m) k).2.2, neg_mul]

variable (v ε) in
def Linked (φ φ₀ ψ : CompletionLanglandsSubgroup t → ℂ) : Prop := ∃ β γ P P₀, Factors v ε φ β P ∧ Factors v ε φ₀ (γ + β) P₀ ∧ (∀ s, P s = P₀ s * (γ.map fun z => -z * qs v s).prod) ∧ Continuous ψ ∧
  ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ), WeilGroup.deg g.1.1 = primeDegreeK v * j → mean ψ g = FunctorialLifts₂.ps j β
variable (hp : PlaceOf t v) (F : St_factors v t ε)
include F
theorem linked_zero : Linked v ε (0 : CompletionLanglandsSubgroup t → ℂ) 0 0 := ⟨0, 0, 1, 1, F.zero, F.zero, by simp, continuous_zero, fun g j _ => by
  simpa [FunctorialLifts₂.ps] using mean_mul (φ := 0) (ψ := 0) (fun _ _ => rfl) g⟩
theorem linked_add : Linked v ε φ φ₀ ψ → Linked v ε φ' φ₀' ψ' → Linked v ε (φ + φ') (φ₀ + φ₀') (ψ + ψ') := fun ⟨β, γ, P, P₀, a, b, c, d, e⟩ ⟨β', γ', P', P₀', a', b', c', d', e'⟩ =>
  ⟨_, γ + γ', _, _, F.add _ _ _ _ _ _ a a', add_add_add_comm γ β γ' β' ▸ F.add _ _ _ _ _ _ b b', fun s => by
    rw [Pi.mul_apply, Pi.mul_apply, c, c', Multiset.map_add, Multiset.prod_add, mul_mul_mul_comm], d.add d', fun g j h => by rw [mean_add d d', e g j h, e' g j h]; simp [FunctorialLifts₂.ps]⟩
include hp
omit F in
theorem mean_shift (z : ℂ) {g : CompletionLanglandsSubgroup t} {j : ℕ} (h : WeilGroup.deg g.1.1 = primeDegreeK v * j) (e : mean ψ g = FunctorialLifts₂.ps j β) : mean (nu z * ψ) g = FunctorialLifts₂.ps j (β.map (· * qs v z)) := by
  rw [mean_nu, nu_eq hp z h, e, FunctorialLifts₂.ps, FunctorialLifts₂.ps, Multiset.map_map, mul_comm, ← Multiset.sum_map_mul_right]
  simp [mul_pow]
theorem linked_shift (z : ℂ) : Linked v ε φ φ₀ ψ → Linked v ε (nu z * φ) (nu z * φ₀) (nu z * ψ) := fun ⟨β, γ, P, P₀, a, b, c, d, e⟩ =>
  ⟨_, γ.map (· * qs v z), _, _, F.shift _ _ _ z a, Multiset.map_add (· * qs v z) γ β ▸ F.shift _ _ _ z b, fun s => by
    simp only [c, Multiset.map_map, Function.comp, add_comm s z, residueCpow_add, neg_mul, mul_assoc], (continuous_nu z).mul d, fun g j h => mean_shift hp z h (e g j h)⟩
theorem linked_sym (h : Eff τ) (n : NoMonodromy τ) (k : ℕ) : Linked v ε (τ * sym k) (τ * ∑ j ∈ Finset.range (k + 1), nu ((k : ℂ) / 2 - j)) (nu ((k : ℂ) / 2) * τ) := by
  obtain ⟨⟨β, E⟩, f, -⟩ := F.factors _ _ (ParameterSlopeDecomposition.param_of_isChar h.choose_spec)
  have A (s : Finset ℕ) : Factors v ε (τ * ∑ j ∈ s, nu ((k : ℂ) / 2 - j)) (∑ j ∈ s, β.map (· * qs v ((k : ℂ) / 2 - j))) fun x => ∏ j ∈ s, E (x + ((k : ℂ) / 2 - j)) := by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using F.zero
    | insert i s m ih =>
      simp only [Finset.sum_insert m, Finset.prod_insert m, mul_add, mul_comm τ (nu _)]
      exact F.add _ _ _ _ _ _ (F.shift _ _ _ _ f) ih
  have B := A (Finset.range (k + 1))
  rw [Finset.sum_range_succ' fun j : ℕ => β.map (· * qs v ((k : ℂ) / 2 - j)), Nat.cast_zero, sub_zero] at B
  refine ⟨_, _, _, _, factors_sym hp F h n f k, B, fun s => ?_, (continuous_nu _).mul (cont h), fun g j d => mean_shift hp _ d (mean_unit hp h ((F.bounded _ _ _ h).1 f).1 n d)⟩
  obtain ⟨m, c, -, b⟩ := F.monomial _ _ _ f
  have pw (x : ℂ) (i : ℕ) : qs v x ^ i = qs v (i * x) := by simpa using prod_qs_eq_qs_sum (v := v) (Finset.range i) fun _ => x
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [show ∀ s, E s = _ from b, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, Finset.prod_zpow, prod_qs_eq_qs_sum]
    rw [← _root_.zpow_natCast (_ ^ m), ← _root_.zpow_mul, mul_comm m, _root_.zpow_mul, _root_.zpow_natCast, pw]
    congr 3
    simp [Finset.sum_add_distrib, gauss]; ring
  · rw [← Multiset.coe_mapAddMonoidHom fun z => -z * qs v s, map_sum, Multiset.prod_sum]
    simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Function.comp]
    rw [← Multiset.prod_map_prod]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp only [← neg_mul, mul_assoc, ← residueCpow_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, prod_qs_eq_qs_sum, pw]
    congr 2
    simp [Finset.sum_add_distrib, gauss]; ring
theorem linked {σ P} (a : Parts φ σ) (f : Factors v ε φ β P) : Linked v ε φ (flat σ) (σ.sum fun k f => nu ((k : ℂ) / 2) * f) := by
  obtain ⟨θ, _, _, b, c, -⟩ := f
  obtain ⟨σ', a', l⟩ := PartsLc.induction (M := fun φ σ => Linked v ε φ (flat σ) (σ.sum fun k f => nu ((k : ℂ) / 2) * f)) (S := Set.univ) ⟨θ, by simp, fun x => (b x).1, c⟩
    (by simpa [flat] using linked_zero F) (fun f σ f' σ' x y => by
      rw [flat, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_add_index' (by simp) (by simp [mul_add])]
      exact linked_add F x y) fun x k τ i n => by
      rw [flat, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_assoc, mul_assoc, mul_left_comm (nu ((k : ℂ) / 2))]
      exact linked_shift hp F x (linked_sym hp F i.1 n k)
  exact unique a' a ▸ l

end FlatLc
end GeneralLinearForms.LocalBijection

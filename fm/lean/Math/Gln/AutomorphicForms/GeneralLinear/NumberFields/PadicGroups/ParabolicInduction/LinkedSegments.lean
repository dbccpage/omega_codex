import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.SegmentFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.SymmetricPowerFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace LinkedLc
open BoundedParameterInverseRoots PartsLc ParameterSlopeDecomposition Cuspidal Cuspidal.UnitaryCharacterTheory
variable {φ φ' τ : CompletionLanglandsSubgroup t → ℂ} {σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)} {s s' : Seg (CompletionLanglandsSubgroup t → ℂ)} {m m' : Multiset (Seg (CompletionLanglandsSubgroup t → ℂ))} {Q Q' : Prop}
section
omit [NumberField K] [AdeleTopologyProperties K]
theorem sym_zero : sym (t := t) 0 = 1 := funext fun g => by simp [sym, QuaternionForms.spinChar_zero]
theorem sym_two (k : ℕ) : sym (t := t) (k + 2) = sym 1 * sym (k + 1) - sym k := funext fun g => by simp [sym, QuaternionForms.spinChar_add_two, QuaternionForms.spinChar_one]
theorem sym_mul (k l : ℕ) : sym (t := t) (k + 1) * sym (l + 1) = sym (k + l + 2) + sym k * sym l := by
  induction l generalizing k with
  | zero => rw [sym_two, sym_zero]; ring_nf
  | succ l ih =>
    have := ih (k + 1)
    rw [sym_two k, add_right_comm k 1 l] at this
    rw [sym_two l, ← add_assoc k l 1]
    linear_combination this
def Good (m : Multiset (Seg (CompletionLanglandsSubgroup t → ℂ))) : Prop := ∀ s ∈ m, Irred s.ρ ∧ NoMonodromy s.ρ
def Seg.base (s : Seg (CompletionLanglandsSubgroup t → ℂ)) : CompletionLanglandsSubgroup t → ℂ := nu (s.b - s.k / 2 : ℝ) * s.ρ
def char (m : Multiset (Seg (CompletionLanglandsSubgroup t → ℂ))) : CompletionLanglandsSubgroup t → ℂ := (m.map fun s => s.base * sym s.k).sum
def part (m : Multiset (Seg (CompletionLanglandsSubgroup t → ℂ))) : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ) := (m.map fun s => .single s.k s.base).sum
def total (u : Multiset ((CompletionLanglandsSubgroup t → ℂ) × ℝ)) : CompletionLanglandsSubgroup t → ℂ := (u.map fun y => nu y.2 * y.1).sum
theorem Good.parts (h : Good m) : Parts (char m) (part m) := by
  induction m using Multiset.induction_on with
  | empty => exact parts_zero
  | cons s m ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 h
    simpa only [char, part, Seg.base, Multiset.map_cons, Multiset.sum_cons] using parts_add (parts_single (param_twist _ (param_of_isChar a.1.1.choose_spec)) (noMonodromy_nu _ a.2) s.k) (ih b)
theorem flat_part : flat (part m) = total (m.bind Seg.pts) := by
  induction m using Multiset.induction_on with
  | empty => simp [flat, part, total]
  | cons s m ih =>
    simp only [flat, part, total, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ih, Finsupp.sum_single_index (by simp), Finset.mul_sum, Seg.pts, run, Multiset.map_map]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Seg.base, mul_right_comm, ← nu_add]
    simp
theorem weight_part : weight (part m) = (m.map fun s => ((s.k : ℝ) + 1) ^ 3 * (s.ρ 1).re).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [weight, part]
  | cons s m ih =>
    simp only [weight, part, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), ih, Finsupp.sum_single_index (by simp)]
    simp [Seg.base, nu_one]
theorem dim_pos (h : Irred τ) : 0 < (τ 1).re := by
  obtain ⟨d, c⟩ := h.1
  simpa [param_one (param_of_isChar c)] using Nat.pos_of_ne_zero fun e => ne_zero h (eq_zero_of_isChar (e ▸ c))
theorem Good.unlinked (h : Good m) (w : HasMaximalWeightInSupport (part m)) : Unlinked m := fun s a s' a' l => by
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem a
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 a').resolve_left l.ne.symm)
  obtain ⟨u, b, c, d⟩ := l.merge
  have g : Good (u + m) := fun x e => (Multiset.mem_add.1 e).elim (fun e => b x e ▸ h s a) fun e => h x (by simp [e])
  have := w _ _ g.parts (by simp [flat_part, c, add_assoc])
  simp only [weight_part, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons, ← l.1] at this
  rw [Multiset.map_congr rfl fun x e => by rw [b x e], Multiset.sum_map_mul_right] at this
  linarith [mul_lt_mul_of_pos_right d (dim_pos (h s a).1)]
theorem graded {u : Multiset ((CompletionLanglandsSubgroup t → ℂ) × ℝ)} (h : ∀ y ∈ u, Irred y.1) : ∃ θ, Graded (total u) θ ∧ ∀ y : (CompletionLanglandsSubgroup t → ℂ) × ℝ, Irred y.1 → ip y.1 (θ y.2) = u.count y := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, ⟨fun _ => eff_zero, by simp [total]⟩, fun _ _ => innerProduct_zero_right⟩
  | cons z u ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨θ, c, d⟩ := ih b
    have e x : Eff (Finsupp.single z.2 z.1 x) := by rw [Finsupp.single_apply]; split_ifs; exacts [a.1, eff_zero]
    refine ⟨θ + .single z.2 z.1, ⟨fun x => (c.1 x).add (e x), ?_⟩, fun y i => ?_⟩
    · rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), ← c.2, add_comm]; simp [total]
    rw [Finsupp.add_apply, innerProduct_add_right i.1 (c.1 _) (e _), d y i, Multiset.count_cons, Finsupp.single_apply]
    congr 1
    split_ifs with f g g
    · rw [g, innerProduct_self_of_irred a]
    · exact by_contra fun n => g (Prod.ext (eq_of_innerProduct_ne_zero i a n) f.symm)
    · exact absurd (g ▸ rfl) f
    · exact innerProduct_zero_right
theorem Good.irred (h : Good m) : ∀ y ∈ m.bind Seg.pts, Irred y.1 := fun _ a => have ⟨s, b, c, _⟩ := mem_pts.1 a; c ▸ (h s b).1
end
variable (hp : PlaceOf t v) (F : St_factors v t ε)
section
include hp
theorem total_inj {u u' : Multiset ((CompletionLanglandsSubgroup t → ℂ) × ℝ)} (h : ∀ y ∈ u, Irred y.1) (h' : ∀ y ∈ u', Irred y.1) (e : total u = total u') : u = u' := by
  obtain ⟨θ, a, b⟩ := graded h
  obtain ⟨θ', a', b'⟩ := graded h'
  obtain rfl := (s_slopes hp).2 a.1 a'.1 (a.2.symm.trans (e.trans a'.2))
  ext y
  by_cases i : Irred y.1
  · rw [← b y i, b' y i]
  · rw [Multiset.count_eq_zero_of_notMem (mt (h y) i), Multiset.count_eq_zero_of_notMem (mt (h' y) i)]
theorem segments {n} (h : IsParameter n φ) (a : Parts φ σ) : ∃ m, Good m ∧ φ = char m ∧ σ = part m := by
  obtain ⟨_, b, c⟩ := PartsLc.induction (M := fun φ σ => ∃ m, Good m ∧ φ = char m ∧ σ = part m) (((s_slopes hp).1 n φ).1 h).2 ⟨0, by simp [Good], rfl, rfl⟩
    (by
      rintro _ _ _ _ ⟨m, g, rfl, rfl⟩ ⟨m', g', rfl, rfl⟩
      exact ⟨m + m', fun s e => (Multiset.mem_add.1 e).elim (g s) (g' s), by simp [char, part]⟩)
    fun x k τ i n => ⟨{⟨τ, x + k / 2, k⟩}, by simp [Good, i, n], by simp [char, part, Seg.base]⟩
  rwa [unique a b]
end
variable (v ε) in
def Pole (φ : CompletionLanglandsSubgroup t → ℂ) (Q : Prop) : Prop := ∃ β P, Factors v ε φ β P ∧ ((q v : ℂ) ∈ β ↔ Q)
omit [AdeleTopologyProperties K] in
theorem Pole.congr (h : Pole v ε φ Q) (e : φ = φ') (e' : Q ↔ Q') : Pole v ε φ' Q' := e ▸ propext e' ▸ h
include F
theorem param (a : Parts φ σ) : ∃ n, IsParameter n φ := a.2 ▸ Finset.sum_induction _ (fun φ => ∃ n, IsParameter n φ) (fun _ _ ⟨_, b⟩ ⟨_, c⟩ => ⟨_, param_add b c⟩)
  (parts_zero.1 0).2 fun k _ => ⟨_, (F.closed _ _ _ _ (a.1 k).2.choose_spec (param_of_isChar (isChar_sym k))).2⟩
theorem Pole.add : Pole v ε φ Q → Pole v ε φ' Q' → Pole v ε (φ + φ') (Q ∨ Q') := fun ⟨_, _, a, b⟩ ⟨_, _, a', b'⟩ => ⟨_, _, F.add _ _ _ _ _ _ a a', by rw [Multiset.mem_add, b, b']⟩
theorem pole_sum {ι : Type} {f : ι → CompletionLanglandsSubgroup t → ℂ} {Q : ι → Prop} {u : Multiset ι} (h : ∀ i ∈ u, Pole v ε (f i) (Q i)) : Pole v ε (u.map f).sum (∃ i ∈ u, Q i) := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, 1, F.zero, by simp⟩
  | cons i u ih => simpa using (h i (by simp)).add F (ih fun j e => h j (by simp [e]))
include hp
theorem pole_sym (h : Eff τ) (n : NoMonodromy τ) (x : ℝ) (k : ℕ) : Pole v ε (nu x * τ * sym k) (ip τ 1 ≠ 0 ∧ x + k / 2 = -1) := by
  obtain ⟨⟨β, E⟩, f, -⟩ := F.factors _ _ (param_of_isChar h.choose_spec)
  have r := ((F.bounded _ _ _ h).1 f).1
  have q1 := one_lt_q v
  refine ⟨_, _, mul_assoc (nu x) τ _ ▸ F.shift _ _ _ x (FlatLc.factors_sym hp F h n f k), ?_⟩
  have e : qs v ((k : ℂ) / 2) * qs v x = (q v ^ (-(x + k / 2)) : ℝ) := by
    rw [← Deligne.ShellInnerProducts.residueCpow_add, qs, ofReal_cpow (by positivity)]; congr 1; push_cast; ring
  simp only [← ((s_roots hp).roots _ _ _ h.choose_spec r).2.2.1, Multiset.map_map, Function.comp, mul_assoc, e, Multiset.mem_map, Multiset.count_ne_zero]
  refine ⟨fun ⟨z, a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨1, a, by simp [b]⟩⟩
  have c := congrArg norm b
  rw [norm_mul, FlatLc.norm_one hp h r n z a, one_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at c
  rw [c, mul_left_eq_self₀, or_iff_left (ofReal_ne_zero.2 (by positivity))] at b
  exact ⟨b ▸ a, by linarith [(Real.rpow_right_inj (by positivity) q1.ne').1 (c.trans (Real.rpow_one _).symm)]⟩
theorem pole_sym_mul_sym (h : Eff τ) (n : NoMonodromy τ) (x : ℝ) (k l : ℕ) : Pole v ε (nu x * τ * (sym k * sym l)) (ip τ 1 ≠ 0 ∧ ∃ i ≤ k, i ≤ l ∧ x + (k + l) / 2 - i = -1) := by
  induction k generalizing l with
  | zero => simpa [sym_zero] using pole_sym hp F h n x l
  | succ k ih =>
    cases l with
    | zero => exact (pole_sym hp F h n x (k + 1)).congr (by simp [sym_zero]) (and_congr_right fun _ => ⟨fun e => ⟨0, by simpa using e⟩, fun ⟨i, _, a, b⟩ => by simpa [Nat.le_zero.1 a] using b⟩)
    | succ l =>
      refine ((pole_sym hp F h n x (k + l + 2)).add F (ih l)).congr (by rw [sym_mul, mul_add]) ?_
      rw [← and_or_left]
      push_cast
      refine and_congr_right fun _ => ⟨?_, fun ⟨i, a, b, c⟩ => ?_⟩
      · rintro (e | ⟨i, a, b, c⟩)
        exacts [⟨0, by omega, by omega, by push_cast; linarith⟩, ⟨i + 1, by omega, by omega, by push_cast; linarith⟩]
      cases i with
      | zero => exact .inl (by push_cast at c; linarith)
      | succ i => exact .inr ⟨i, by omega, by omega, by push_cast at c; linarith⟩
theorem pole_char (h : Good m) : Pole v ε (char m * dual (char m)) (¬ Unlinked m) := by
  have e : dual (char m) = (m.map fun s => dual (s.base * sym s.k)).sum := funext fun g => by simp [dual, char, Pi.multiset_sum_apply, Function.comp_def]
  rw [e, char, ← Multiset.sum_map_mul_right]
  refine (pole_sum F (Q := fun s => ∃ s' ∈ m, Link s s') fun s a => ?_).congr rfl (by simp [Unlinked])
  rw [← Multiset.sum_map_mul_left]
  refine pole_sum F fun s' a' => ?_
  obtain ⟨i, n⟩ := h s a
  obtain ⟨i', n'⟩ := h s' a'
  refine (pole_sym_mul_sym hp F (i.1.mul i'.1.star) (fun g g' e => by simp [n g g' e, n' g g' e]) (s.b - s.k / 2 + -(s'.b - s'.k / 2)) s.k s'.k).congr ?_ (and_congr ?_ ?_)
  · rw [ofReal_add, nu_add, ← (F.bar _ 0 i'.1).1, ofReal_neg]
    funext g
    simp only [dual, Seg.base, Pi.mul_apply, nu_inv, show sym s'.k g⁻¹ = sym s'.k g from congrArg ofReal (QuaternionForms.spinChar_inv _ g.1.2)]
    ring
  · rw [innerProduct_congr₂ (φ' := s.ρ) (ψ' := s'.ρ) (by simp)]
    exact ⟨eq_of_innerProduct_ne_zero i i', fun e => by simp [e, innerProduct_self_of_irred i']⟩
  · exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩
end LinkedLc

open LinkedLc in
theorem c_linked (H : Ctx L R a ε par) (F : St_factors v t ε) (P : St_parts t) (M : St_flat v t ε) (W : St_weight t) : St_linked v t ε := by
  intro φ σ β E a f
  have hp := H.set.place
  obtain ⟨n, h⟩ := param F a
  obtain ⟨φ', σ', h', a', e, w⟩ := W.ex n φ σ h a
  obtain ⟨m, g, rfl, rfl⟩ := segments hp h a
  obtain ⟨m', g', rfl, rfl⟩ := segments hp h' a'
  obtain ⟨_, _, b, c⟩ := pole_char hp F g
  rw [(F.unique _ _ _ _ _ f b).1, c, not_not]
  exact ⟨fun u => (g'.unlinked w).unique u (total_inj hp g'.irred g.irred (by rwa [← flat_part, ← flat_part])) ▸ w, g.unlinked⟩

end GeneralLinearForms.LocalBijection

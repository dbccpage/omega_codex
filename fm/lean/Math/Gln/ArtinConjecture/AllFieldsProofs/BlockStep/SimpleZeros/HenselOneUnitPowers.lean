import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields Iwasawa IsLocalRing

namespace HenselAux

section Ring
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O]

theorem mem_smod {x y : O} {n : ℕ} :
    x ≡ y [SMOD (maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ x - y ∈ maximalIdeal O ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem haus {x : O} (h : ∀ n, x ∈ maximalIdeal O ^ n) : x = 0 := by
  haveI := CA.IsCNL.isAdicComplete (R := O)
  exact IsHausdorff.haus (I := maximalIdeal O) inferInstance x fun n => mem_smod.2 (by simpa using h n)

theorem eq_of_sub {x y : O} (h : ∀ n, x - y ∈ maximalIdeal O ^ n) : x = y :=
  sub_eq_zero.1 (haus h)

theorem closed {J : Ideal O} {x : O} (h : ∀ n, x ∈ J ⊔ maximalIdeal O ^ n) : x ∈ J := by
  by_cases hJ : J = ⊥
  · subst hJ
    simp only [bot_sup_eq] at h
    rw [haus h]
    exact Submodule.zero_mem _
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨v, hv⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hϖ
    have e : maximalIdeal O ^ v = J := by rw [hv, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    simpa [e] using h v

theorem dvd_mem {I : Ideal O} {a b : O} (h : a ∣ b) (ha : a ∈ I) : b ∈ I := by
  obtain ⟨c, rfl⟩ := h
  exact I.mul_mem_right c ha

theorem one_add_pow_dvd (δ : O) (t : ℕ) : δ ^ 2 ∣ (1 + δ) ^ t - 1 - t * δ := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c * (1 + δ) + t, by push_cast; linear_combination (1 + δ) * hc⟩

theorem units_inv_sub (a b : Oˣ) :
    ((a⁻¹ : Oˣ) : O) - ((b⁻¹ : Oˣ) : O) = ((b : O) - a) * ((a⁻¹ : Oˣ) : O) * ((b⁻¹ : Oˣ) : O) := by
  have ha : (a : O) * ((a⁻¹ : Oˣ) : O) = 1 := a.mul_inv
  have hb : (b : O) * ((b⁻¹ : Oˣ) : O) = 1 := b.mul_inv
  linear_combination (-((a⁻¹ : Oˣ) : O)) * hb + ((b⁻¹ : Oˣ) : O) * ha

theorem mem_max_of_not_unit {x : O} (h : ¬ IsUnit x) : x ∈ maximalIdeal O :=
  (mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)

variable (p : ℕ) [Fact p.Prime]

theorem le_pow (m : ℕ) : m ≤ p ^ m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

theorem sub_one_pow_dvd_pow_sub_pow [CharP O p] (a : O) {s t m : ℕ} (h : s ≡ t [MOD p ^ m]) :
    (a - 1) ^ p ^ m ∣ a ^ s - a ^ t := by
  wlog hst : s ≤ t generalizing s t
  · have := this h.symm (not_le.1 hst).le
    rw [← dvd_neg, neg_sub]
    exact this
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hst).1 h
  have e : t = s + p ^ m * q := by omega
  rw [e, pow_add, pow_mul, sub_pow_char_pow, one_pow,
    show a ^ s - a ^ s * (a ^ p ^ m) ^ q = -(a ^ s * ((a ^ p ^ m) ^ q - 1 ^ q)) by ring]
  exact (dvd_neg).2 (Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _)

omit [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] in
theorem modEq_of {x : ℤ_[p]} {s t m : ℕ} (hs : x - s ∈ Ideal.span {(p : ℤ_[p]) ^ m})
    (ht : x - t ∈ Ideal.span {(p : ℤ_[p]) ^ m}) : s ≡ t [MOD p ^ m] := by
  have h : ((s : ℤ_[p]) - t) ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [PadicInt.ker_toZModPow]
    have := Ideal.sub_mem _ ht hs
    convert this using 1
    ring
  rw [RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h

omit [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] in
theorem span_mono {m n : ℕ} (h : m ≤ n) :
    Ideal.span {(p : ℤ_[p]) ^ n} ≤ Ideal.span {(p : ℤ_[p]) ^ m} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

open Classical in
def epow (a : O) (x : ℤ_[p]) : O :=
  if h : ∃ L : O, ∀ n, a ^ x.appr n - L ∈ maximalIdeal O ^ n then h.choose else 1

variable [CharP O p] {a : O} (ha : a - 1 ∈ maximalIdeal O)
include ha

theorem epow_exists (x : ℤ_[p]) : ∃ L : O, ∀ n, a ^ x.appr n - L ∈ maximalIdeal O ^ n := by
  haveI := CA.IsCNL.isAdicComplete (R := O)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) (M := O) inferInstance
    (f := fun n => a ^ x.appr n) (fun {m n} hmn => by
      rw [mem_smod]
      have hd := sub_one_pow_dvd_pow_sub_pow p a (modEq_of p (x.appr_spec m) (span_mono p hmn (x.appr_spec n)))
      exact Ideal.pow_le_pow_right (le_pow p m) (dvd_mem hd (Ideal.pow_mem_pow ha _)))
  exact ⟨L, fun n => mem_smod.1 (hL n)⟩

theorem epow_spec (x : ℤ_[p]) (n : ℕ) : a ^ x.appr n - epow p a x ∈ maximalIdeal O ^ n := by
  unfold epow
  rw [dif_pos (epow_exists p ha x)]
  exact (epow_exists p ha x).choose_spec n

theorem epow_approx {x : ℤ_[p]} {t m : ℕ} (ht : x - t ∈ Ideal.span {(p : ℤ_[p]) ^ m}) :
    (a - 1) ^ p ^ m ∣ epow p a x - a ^ t := by
  rw [← Ideal.mem_span_singleton]
  refine closed fun n => ?_
  have h1 := epow_spec p ha x (max n m)
  have h2 := sub_one_pow_dvd_pow_sub_pow p a (modEq_of p (span_mono p (le_max_right n m) (x.appr_spec (max n m))) ht)
  have e : epow p a x - a ^ t = (a ^ x.appr (max n m) - a ^ t) - (a ^ x.appr (max n m) - epow p a x) := by ring
  rw [e]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 h2))
    (Ideal.mem_sup_right (Ideal.pow_le_pow_right (le_max_left _ _) h1))

theorem epow_approx_mem {x : ℤ_[p]} {t n : ℕ} (ht : x - t ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    epow p a x - a ^ t ∈ maximalIdeal O ^ n :=
  dvd_mem (epow_approx p ha ht) (Ideal.pow_le_pow_right (le_pow p n) (Ideal.pow_mem_pow ha _))

theorem epow_natCast (t : ℕ) : epow p a (t : ℤ_[p]) = a ^ t :=
  eq_of_sub fun n => epow_approx_mem p ha (by simp)

theorem epow_zero : epow p a 0 = 1 := by simpa using epow_natCast p ha 0

theorem epow_one : epow p a 1 = a := by simpa using epow_natCast p ha 1

theorem epow_add (x y : ℤ_[p]) : epow p a (x + y) = epow p a x * epow p a y := by
  refine eq_of_sub fun n => ?_
  have h1 := epow_approx_mem p ha (x := x + y) (t := x.appr n + y.appr n) (n := n)
    (by have := Ideal.add_mem _ (x.appr_spec n) (y.appr_spec n); convert this using 1; push_cast; ring)
  have h2 := epow_spec p ha x n
  have h3 := epow_spec p ha y n
  have e : epow p a (x + y) - epow p a x * epow p a y = (epow p a (x + y) - a ^ (x.appr n + y.appr n)) +
      (a ^ x.appr n - epow p a x) * a ^ y.appr n + epow p a x * (a ^ y.appr n - epow p a y) := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ h2)) (Ideal.mul_mem_left _ _ h3)

theorem epow_neg_mul (x : ℤ_[p]) : epow p a (-x) * epow p a x = 1 := by
  rw [← epow_add p ha, neg_add_cancel, epow_zero p ha]

theorem epow_sub_one_dvd (x : ℤ_[p]) : a - 1 ∣ epow p a x - 1 := by
  simpa using epow_approx p ha (x := x) (t := 0) (m := 0) (by simp)

theorem epow_small {x : ℤ_[p]} {m : ℕ} (hx : x ∈ Ideal.span {(p : ℤ_[p]) ^ m}) :
    epow p a x - 1 ∈ maximalIdeal O ^ m := by
  simpa using epow_approx_mem p ha (x := x) (t := 0) (n := m) (by simpa using hx)

omit ha in
theorem epow_mul_base {b : O} (ha : a - 1 ∈ maximalIdeal O) (hb : b - 1 ∈ maximalIdeal O) (x : ℤ_[p]) :
    epow p (a * b) x = epow p a x * epow p b x := by
  have hab : a * b - 1 ∈ maximalIdeal O := by
    have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) hb
  refine eq_of_sub fun n => ?_
  have h1 := epow_spec p hab x n
  have h2 := epow_spec p ha x n
  have h3 := epow_spec p hb x n
  have e : epow p (a * b) x - epow p a x * epow p b x = -((a * b) ^ x.appr n - epow p (a * b) x) +
      (a ^ x.appr n - epow p a x) * b ^ x.appr n + epow p a x * (b ^ x.appr n - epow p b x) := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 h1) (Ideal.mul_mem_right _ _ h2))
    (Ideal.mul_mem_left _ _ h3)

omit ha in
theorem epow_lin {δ : O} (hδ : δ ∈ maximalIdeal O) (x : ℤ_[p]) :
    δ ^ 2 ∣ epow p (1 + δ) x - 1 - ((PadicInt.toZMod x).val : O) * δ := by
  have hx : x - ((PadicInt.toZMod x).val : ℕ) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
    have := PadicInt.toZMod_spec x
    rw [ZMod.cast_eq_val, PadicInt.maximalIdeal_eq_span_p] at this
    simpa using this
  have h1 := epow_approx p (a := 1 + δ) (by simpa using hδ) hx
  simp only [add_sub_cancel_left, pow_one] at h1
  have h1' : δ ^ 2 ∣ epow p (1 + δ) x - (1 + δ) ^ (PadicInt.toZMod x).val :=
    (pow_dvd_pow δ (Fact.out : p.Prime).two_le).trans h1
  have e : epow p (1 + δ) x - 1 - ((PadicInt.toZMod x).val : O) * δ =
      (epow p (1 + δ) x - (1 + δ) ^ (PadicInt.toZMod x).val) + ((1 + δ) ^ (PadicInt.toZMod x).val - 1 - ((PadicInt.toZMod x).val : O) * δ) := by ring
  rw [e]
  exact dvd_add h1' (one_add_pow_dvd δ _)

end Ring

section Newton
theorem exists_seq {α : Type} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (a0 : α) (h0 : P 0 a0)
    (step : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ s : ℕ → α, (∀ n, P n (s n)) ∧ ∀ n, R n (s n) (s (n + 1)) := by
  choose nxt hnxt using step
  let t : (n : ℕ) → {a // P n a} := fun n =>
    Nat.rec (motive := fun n => {a // P n a}) ⟨a0, h0⟩ (fun n v => ⟨nxt n v.1 v.2, (hnxt n v.1 v.2).1⟩) n
  exact ⟨fun n => (t n).1, fun n => (t n).2, fun n => (hnxt n (t n).1 (t n).2).2⟩

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O]

set_option maxHeartbeats 1000000 in
theorem newton (F : O → O) (d : O) {e j M : ℕ} (hd : maximalIdeal O ^ e ≤ Ideal.span {d}) (hM : e < M)
    (h0 : F 0 ∈ maximalIdeal O ^ (j + e))
    (hF : ∀ u ∈ maximalIdeal O ^ j, ∀ u' ∈ maximalIdeal O ^ j,
      F u - F u' + d * (u - u') ∈ Ideal.span {u - u'} * maximalIdeal O ^ M) :
    ∃ u ∈ maximalIdeal O ^ j, F u = 0 := by
  haveI := CA.IsCNL.isAdicComplete (R := O)
  have step : ∀ (n : ℕ) (u : O), u ∈ maximalIdeal O ^ j ∧ F u ∈ maximalIdeal O ^ (j + n + e) →
      ∃ u' : O, (u' ∈ maximalIdeal O ^ j ∧ F u' ∈ maximalIdeal O ^ (j + (n + 1) + e)) ∧
        u' - u ∈ maximalIdeal O ^ (j + n) := by
    rintro n u ⟨hu, hFu⟩
    have : F u ∈ maximalIdeal O ^ (j + n) * Ideal.span {d} := by
      rw [pow_add] at hFu
      exact Ideal.mul_mono_right hd hFu
    obtain ⟨z, hz, hzd⟩ := Ideal.mem_mul_span_singleton.1 this
    have hzj : z ∈ maximalIdeal O ^ j := Ideal.pow_le_pow_right (Nat.le_add_right j n) hz
    refine ⟨u + z, ⟨Ideal.add_mem _ hu hzj, ?_⟩, by simpa using hz⟩
    have hb := hF (u + z) (Ideal.add_mem _ hu hzj) u hu
    have e1 : F (u + z) = (F (u + z) - F u + d * (u + z - u)) := by
      rw [add_sub_cancel_left, mul_comm d z, hzd]; ring
    rw [e1]
    have le1 : Ideal.span {u + z - u} * maximalIdeal O ^ M ≤ maximalIdeal O ^ (j + (n + 1) + e) := by
      rw [add_sub_cancel_left]
      calc Ideal.span {z} * maximalIdeal O ^ M ≤ maximalIdeal O ^ (j + n) * maximalIdeal O ^ M :=
            Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 hz)
        _ = maximalIdeal O ^ (j + n + M) := (pow_add _ _ _).symm
        _ ≤ maximalIdeal O ^ (j + (n + 1) + e) := Ideal.pow_le_pow_right (by omega)
    exact le1 hb
  obtain ⟨s, hsP, hsR⟩ := exists_seq (fun n u => u ∈ maximalIdeal O ^ j ∧ F u ∈ maximalIdeal O ^ (j + n + e))
    (fun n u u' => u' - u ∈ maximalIdeal O ^ (j + n)) 0 ⟨Submodule.zero_mem _, by simpa using h0⟩ step
  have cau : ∀ m n, m ≤ n → s n - s m ∈ maximalIdeal O ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have e : s (n + 1) - s m = (s (n + 1) - s n) + (s n - s m) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hsR n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) (M := O) inferInstance
    (f := s) (fun {m n} hmn => by
      rw [mem_smod, ← neg_sub]; exact (Ideal.neg_mem_iff _).2 (cau m n hmn))
  have hL' : ∀ n, s n - L ∈ maximalIdeal O ^ n := fun n => mem_smod.1 (hL n)
  have hLj : L ∈ maximalIdeal O ^ j := by
    have e : L = s j - (s j - L) := by ring
    rw [e]; exact Ideal.sub_mem _ (hsP j).1 (hL' j)
  refine ⟨L, hLj, haus fun n => ?_⟩
  have hn := hL' (n + j)
  have hb := hF L hLj (s (n + j)) (hsP (n + j)).1
  have e : F L = (F L - F (s (n + j)) + d * (L - s (n + j))) + F (s (n + j)) + d * (s (n + j) - L) := by ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hn))
  · have le1 : L - s (n + j) ∈ maximalIdeal O ^ n := by
      rw [← neg_sub]
      exact (Ideal.neg_mem_iff _).2 (Ideal.pow_le_pow_right (by omega) hn)
    obtain ⟨z, -, hz⟩ := Ideal.mem_span_singleton_mul.1 hb
    rw [← hz]
    exact Ideal.mul_mem_right _ _ le1
  · exact Ideal.pow_le_pow_right (by omega) (hsP (n + j)).2

end Newton

section Group
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] {r : ℕ}
  (c : G ≃ₜ* Multiplicative (Fin r → ℤ_[p]))

def padicCoordinate (x : G) (i : Fin r) : ℤ_[p] := Multiplicative.toAdd (c x) i

theorem coordinate_mul₂ (x y : G) (i : Fin r) : padicCoordinate c (x * y) i = padicCoordinate c x i + padicCoordinate c y i := by
  simp [padicCoordinate]
theorem coordinate_one (i : Fin r) : padicCoordinate c 1 i = 0 := by simp [padicCoordinate]
theorem crd_inv_eq_neg (x : G) (i : Fin r) : padicCoordinate c x⁻¹ i = -padicCoordinate c x i := by simp [padicCoordinate]

def lin (w : Fin r → ℤ_[p]) (x : G) : ℤ_[p] := ∑ i, w i * padicCoordinate c x i

theorem lin_mul (w : Fin r → ℤ_[p]) (x y : G) : lin c w (x * y) = lin c w x + lin c w y := by
  simp [lin, coordinate_mul₂, mul_add, Finset.sum_add_distrib]
theorem lin_one (w : Fin r → ℤ_[p]) : lin c w 1 = 0 := by simp [lin, coordinate_one]
theorem lin_pow (w : Fin r → ℤ_[p]) (x : G) (n : ℕ) : lin c w (x ^ n) = n * lin c w x := by
  induction n with
  | zero => simp [lin_one]
  | succ n ih => rw [pow_succ, lin_mul, ih]; push_cast; ring
theorem lin_sub (w w' : Fin r → ℤ_[p]) (x : G) : lin c (w - w') x = lin c w x - lin c w' x := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]
theorem lin_smul (a : ℤ_[p]) (w : Fin r → ℤ_[p]) (x : G) : lin c (a • w) x = a * lin c w x := by
  simp [lin, Finset.mul_sum, mul_assoc]
theorem lin_neg (w : Fin r → ℤ_[p]) (x : G) : lin c (-w) x = -lin c w x := by
  simp [lin, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem isOpen_span [Fact p.Prime] (n : ℕ) : IsOpen {z : ℤ_[p] | z ∈ Ideal.span {(p : ℤ_[p]) ^ n}} := by
  have e : {z : ℤ_[p] | z ∈ Ideal.span {(p : ℤ_[p]) ^ n}} = Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ))) := by
    ext z
    rw [Set.mem_setOf_eq, ← PadicInt.norm_le_pow_iff_mem_span_pow, mem_closedBall_zero_iff]
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem continuous_coordinate₂ (i : Fin r) : Continuous fun x : G => padicCoordinate c x i :=
  (continuous_apply i).comp (continuous_toAdd.comp (map_continuous c))

def opn (n : ℕ) : OpenSubgroup G where
  carrier := {x | ∀ i, padicCoordinate c x i ∈ Ideal.span {(p : ℤ_[p]) ^ n}}
  mul_mem' {x y} hx hy i := by rw [coordinate_mul₂]; exact Ideal.add_mem _ (hx i) (hy i)
  one_mem' i := by rw [coordinate_one]; exact Submodule.zero_mem _
  inv_mem' {x} hx i := by rw [crd_inv_eq_neg]; exact (Ideal.neg_mem_iff _).2 (hx i)
  isOpen' := by
    have e : {x : G | ∀ i, padicCoordinate c x i ∈ Ideal.span {(p : ℤ_[p]) ^ n}} =
        ⋂ i, (fun x => padicCoordinate c x i) ⁻¹' {z | z ∈ Ideal.span {(p : ℤ_[p]) ^ n}} := by ext; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i => (isOpen_span (p := p) n).preimage (continuous_coordinate₂ c i)

theorem mem_openSubgroup_iff_coordinate_mem {n : ℕ} {x : G} : x ∈ opn c n ↔ ∀ i, padicCoordinate c x i ∈ Ideal.span {(p : ℤ_[p]) ^ n} := Iff.rfl

theorem lin_mem (w : Fin r → ℤ_[p]) {n : ℕ} {x : G} (hx : x ∈ opn c n) :
    lin c w x ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((mem_openSubgroup_iff_coordinate_mem c).1 hx i)

theorem eq_pow_of_mem {n : ℕ} {x : G} (hx : x ∈ opn c n) : ∃ z, x = z ^ p ^ n := by
  choose y hy using fun i => Ideal.mem_span_singleton'.1 ((mem_openSubgroup_iff_coordinate_mem c).1 hx i)
  refine ⟨c.symm (Multiplicative.ofAdd y), ?_⟩
  apply c.injective
  rw [map_pow, c.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  funext i
  have h := hy i
  simp only [padicCoordinate] at h
  rw [← h, toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_comm]

theorem eta_pow (η : G →* Multiplicative (ZMod p)) (z : G) : η (z ^ p) = 1 := by
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

theorem eta_mul_of_mem (η : G →* Multiplicative (ZMod p)) {g h : G} (hh : h ∈ opn c 1) : η (g * h) = η g := by
  obtain ⟨z, rfl⟩ := eq_pow_of_mem c hh
  rw [map_mul, pow_one, eta_pow, mul_one]

theorem toZMod_lin_mul_of_mem (w : Fin r → ℤ_[p]) {g h : G} (hh : h ∈ opn c 1) :
    PadicInt.toZMod (lin c w (g * h)) = PadicInt.toZMod (lin c w g) := by
  have h0 : PadicInt.toZMod (lin c w h) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa using lin_mem c w hh
  rw [lin_mul, map_add, h0, add_zero]

theorem exists_lift (η : G →* Multiplicative (ZMod p)) :
    ∃ w : Fin r → ℤ_[p], ∀ x, PadicInt.toZMod (lin c w x) = Multiplicative.toAdd (η x) := by
  let f : (Fin r → ℤ_[p]) →+ ZMod p :=
    { toFun := fun v => Multiplicative.toAdd (η (c.symm (Multiplicative.ofAdd v)))
      map_zero' := by simp
      map_add' := fun v v' => by simp [ofAdd_add] }
  refine ⟨fun i => ((f (Pi.single i 1)).val : ℤ_[p]), fun x => ?_⟩
  have hx : Multiplicative.toAdd (η x) = f (fun i => padicCoordinate c x i) := by
    simp [f, padicCoordinate]
  rw [hx, show f (fun i => padicCoordinate c x i) = ∑ i, f (Pi.single i (padicCoordinate c x i)) by
    rw [← map_sum, Finset.univ_sum_single], lin, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : padicCoordinate c x i - ((PadicInt.toZMod (padicCoordinate c x i)).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := by
    have := PadicInt.toZMod_spec (padicCoordinate c x i)
    rwa [ZMod.cast_eq_val, PadicInt.maximalIdeal_eq_span_p] at this
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hv
  have e1 : Pi.single i (padicCoordinate c x i) = (PadicInt.toZMod (padicCoordinate c x i)).val • Pi.single (M := fun _ => ℤ_[p]) i 1 +
      p • Pi.single (M := fun _ => ℤ_[p]) i y := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_same, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      linear_combination -hy
    · simp [hj]
  have hp : (p • f (Pi.single i y) : ZMod p) = 0 := by simp [nsmul_eq_mul]
  rw [e1, map_add, map_nsmul, map_nsmul, hp, add_zero, map_mul, map_natCast, ZMod.natCast_zmod_val,
    nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O]

theorem isLetter_epow [CharP O p] {a : O} (ha : a - 1 ∈ maximalIdeal O) (w : Fin r → ℤ_[p]) :
    CyclicPatchedModules.IsLetter fun x : G => epow p a (lin c w x) := fun n =>
  ⟨opn c n, fun g h hh => by
    dsimp only
    rw [lin_mul, epow_add p ha, show epow p a (lin c w g) * epow p a (lin c w h) - epow p a (lin c w g) =
      epow p a (lin c w g) * (epow p a (lin c w h) - 1) by ring]
    exact Ideal.mul_mem_left _ _ (epow_small p ha (lin_mem c w hh))⟩

theorem isLetter_bar (w : Fin r → ℤ_[p]) :
    CyclicPatchedModules.IsLetter fun x : G => ((PadicInt.toZMod (lin c w x)).val : O) := fun _ =>
  ⟨opn c 1, fun g h hh => by dsimp only; rw [toZMod_lin_mul_of_mem c w hh, sub_self]; exact Submodule.zero_mem _⟩

include c in
theorem isLetter_eta (η : G →* Multiplicative (ZMod p)) :
    CyclicPatchedModules.IsLetter fun x : G => ((Multiplicative.toAdd (η x)).val : O) := fun _ =>
  ⟨opn c 1, fun g h hh => by dsimp only; rw [eta_mul_of_mem c η hh, sub_self]; exact Submodule.zero_mem _⟩

include c in
theorem isLetter_unit [CharP O p] (χ : G →* Oˣ) (small : ∀ x, ((χ x : Oˣ) : O) - 1 ∈ maximalIdeal O) :
    CyclicPatchedModules.IsLetter fun x : G => ((χ x : Oˣ) : O) := fun n =>
  ⟨opn c n, fun g h hh => by
    obtain ⟨z, rfl⟩ := eq_pow_of_mem c hh
    dsimp only
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      show (χ g : O) * (χ z : O) ^ p ^ n - χ g = χ g * ((χ z : O) ^ p ^ n - 1 ^ p ^ n) by ring, ← sub_pow_char_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (le_pow p n) (Ideal.pow_mem_pow (small z) _))⟩

end Group

section Main
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] {r : ℕ}
  (c : G ≃ₜ* Multiplicative (Fin r → ℤ_[p]))
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] [CharP O p]

omit [CharP O p] in
theorem isUnit_one_add {x : O} (hx : x ∈ maximalIdeal O) : IsUnit (1 + x) := by
  by_contra h
  have := Ideal.sub_mem _ (mem_max_of_not_unit h) hx
  rw [add_sub_cancel_right] at this
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)

omit [CharP O p] in
theorem inv_sub_one_mem {v : Oˣ} (h : (v : O) - 1 ∈ maximalIdeal O) : ((v⁻¹ : Oˣ) : O) - 1 ∈ maximalIdeal O := by
  have hv : (v : O) * ((v⁻¹ : Oˣ) : O) = 1 := v.mul_inv
  have e : ((v⁻¹ : Oˣ) : O) - 1 = -(((v : O) - 1) * ((v⁻¹ : Oˣ) : O)) := by linear_combination hv
  rw [e]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ h)

theorem val_neg_cast (z : ZMod p) : (((-z).val : ℕ) : O) = -((z.val : ℕ) : O) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ∀ y : ZMod p, ((y.val : ℕ) : O) = ZMod.castHom (dvd_refl p) O y := fun y => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [h, h, map_neg]

theorem epow_one_base (x : ℤ_[p]) : epow p (1 : O) x = 1 := by
  have h := epow_sub_one_dvd p (a := (1 : O)) (by simp) x
  rw [sub_self, zero_dvd_iff, sub_eq_zero] at h
  exact h

theorem key_pt {j : ℕ} (hj : 1 ≤ j) {u u' : O} (hu : u ∈ maximalIdeal O ^ j) (hu' : u' ∈ maximalIdeal O ^ j)
    {E : O} (hE : E - 1 ∈ maximalIdeal O ^ j) (z : ℤ_[p]) (a : O) :
    a * epow p (1 + u) (-z) * E - (a * epow p (1 + u') (-z) * E + (-(u - u')) * (((PadicInt.toZMod z).val : O) * a)) ∈
      Ideal.span {u - u'} * maximalIdeal O ^ j := by
  have hm : maximalIdeal O ^ j ≤ maximalIdeal O := by
    calc maximalIdeal O ^ j ≤ maximalIdeal O ^ 1 := Ideal.pow_le_pow_right hj
      _ = maximalIdeal O := pow_one _
  obtain ⟨U, hU⟩ := isUnit_one_add (hm hu')
  have hw : (1 + u') * ((U⁻¹ : Oˣ) : O) = 1 := by rw [← hU]; exact U.mul_inv
  have huu : u - u' ∈ maximalIdeal O ^ j := Ideal.sub_mem _ hu hu'
  have hδ : (u - u') * ((U⁻¹ : Oˣ) : O) ∈ maximalIdeal O := hm (Ideal.mul_mem_right _ _ huu)
  have e1 : 1 + u = (1 + u') * (1 + (u - u') * ((U⁻¹ : Oˣ) : O)) := by
    linear_combination (-(u - u')) * hw
  have hu1' : 1 + u' - 1 ∈ maximalIdeal O := by simpa using hm hu'
  have hδ1 : 1 + (u - u') * ((U⁻¹ : Oˣ) : O) - 1 ∈ maximalIdeal O := by simpa using hδ
  rw [e1, epow_mul_base p hu1' hδ1]
  obtain ⟨s, hs⟩ := epow_lin p hδ (-z)
  obtain ⟨s', hs'⟩ := epow_sub_one_dvd p hu1' (-z)
  rw [map_neg, val_neg_cast] at hs
  rw [add_sub_cancel_left] at hs'
  have e : a * (epow p (1 + u') (-z) * epow p (1 + (u - u') * ((U⁻¹ : Oˣ) : O)) (-z)) * E -
      (a * epow p (1 + u') (-z) * E + -(u - u') * (((PadicInt.toZMod z).val : O) * a)) =
      (u - u') * (((PadicInt.toZMod z).val : O) * a * (1 - E * epow p (1 + u') (-z) * ((U⁻¹ : Oˣ) : O)) +
        a * E * epow p (1 + u') (-z) * (u - u') * ((U⁻¹ : Oˣ) : O) ^ 2 * s) := by
    linear_combination (a * epow p (1 + u') (-z) * E) * hs
  rw [e]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ?_)
  · have e2 : 1 - E * epow p (1 + u') (-z) * ((U⁻¹ : Oˣ) : O) = -((E - 1) * epow p (1 + u') (-z) * ((U⁻¹ : Oˣ) : O) +
        (epow p (1 + u') (-z) - 1) * ((U⁻¹ : Oˣ) : O) + -(u' * ((U⁻¹ : Oˣ) : O))) := by
      linear_combination -hw
    rw [e2, hs']
    exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hE))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hu')))
      ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hu')))
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ huu))

def exponentialCharacter₄ {a : O} (ha : a - 1 ∈ maximalIdeal O) (w : Fin r → ℤ_[p]) : G →* Oˣ where
  toFun x := ⟨epow p a (lin c w x), epow p a (-lin c w x),
    by rw [← epow_add p ha, add_neg_cancel, epow_zero p ha],
    by rw [← epow_add p ha, neg_add_cancel, epow_zero p ha]⟩
  map_one' := Units.ext (show epow p a (lin c w 1) = 1 by rw [lin_one, epow_zero p ha])
  map_mul' x y := Units.ext (show epow p a (lin c w (x * y)) = epow p a (lin c w x) * epow p a (lin c w y) by
    rw [lin_mul, epow_add p ha])

theorem powerCharacter_val {a : O} (ha : a - 1 ∈ maximalIdeal O) (w : Fin r → ℤ_[p]) (x : G) :
    ((exponentialCharacter₄ c ha w x : Oˣ) : O) = epow p a (lin c w x) := rfl

theorem powerCharacter_inv_val {a : O} (ha : a - 1 ∈ maximalIdeal O) (w : Fin r → ℤ_[p]) (x : G) :
    (((exponentialCharacter₄ c ha w x)⁻¹ : Oˣ) : O) = epow p a (-lin c w x) := rfl

def fu (χG : G →* Oˣ) (ξv θv : Fin r → ℤ_[p]) (cc u : O) (x : G) : O :=
  (χG x : O) * epow p (1 + u) (-lin c ξv x) * epow p cc (-lin c θv x)

def dfun (χG : G →* Oˣ) (ξv : Fin r → ℤ_[p]) (x : G) : O :=
  ((PadicInt.toZMod (lin c ξv x)).val : O) * χG x

theorem isLetter_oneUnitFunction {χG : G →* Oˣ} (hsm : ∀ x, ((χG x : Oˣ) : O) - 1 ∈ maximalIdeal O) (ξv θv : Fin r → ℤ_[p])
    {cc u : O} (hcc : cc - 1 ∈ maximalIdeal O) (hu : u ∈ maximalIdeal O) : CyclicPatchedModules.IsLetter (fu c χG ξv θv cc u) := by
  have h1 := isLetter_epow c (a := 1 + u) (by simpa using hu) (-ξv)
  have h2 := isLetter_epow c hcc (-θv)
  simp only [lin_neg] at h1 h2
  exact ((isLetter_unit c χG hsm).mul h1).mul h2

theorem isLetter_derivFun {χG : G →* Oˣ} (hsm : ∀ x, ((χG x : Oˣ) : O) - 1 ∈ maximalIdeal O) (ξv : Fin r → ℤ_[p]) :
    CyclicPatchedModules.IsLetter (dfun c χG ξv) :=
  (isLetter_bar c ξv).mul (isLetter_unit c χG hsm)

theorem hF_gen [IsFiniteZpModule p G] (μ : Iwasawa O G) {χG : G →* Oˣ} (hsm : ∀ x, ((χG x : Oˣ) : O) - 1 ∈ maximalIdeal O)
    (ξv θv : Fin r → ℤ_[p]) {cc : O} {j : ℕ} (hj : 1 ≤ j) (hcc : cc - 1 ∈ maximalIdeal O ^ j) :
    ∀ u ∈ maximalIdeal O ^ j, ∀ u' ∈ maximalIdeal O ^ j,
      CyclicPatchedModules.integ μ (fu c χG ξv θv cc u) - CyclicPatchedModules.integ μ (fu c χG ξv θv cc u') + CyclicPatchedModules.integ μ (dfun c χG ξv) * (u - u') ∈
        Ideal.span {u - u'} * maximalIdeal O ^ j := by
  intro u hu u' hu'
  have hm : maximalIdeal O ^ j ≤ maximalIdeal O := by
    calc maximalIdeal O ^ j ≤ maximalIdeal O ^ 1 := Ideal.pow_le_pow_right hj
      _ = maximalIdeal O := pow_one _
  have hcc1 := hm hcc
  have La : CyclicPatchedModules.IsLetter (fu c χG ξv θv cc u) := isLetter_oneUnitFunction c hsm ξv θv hcc1 (hm hu)
  have Lb : CyclicPatchedModules.IsLetter (fu c χG ξv θv cc u') := isLetter_oneUnitFunction c hsm ξv θv hcc1 (hm hu')
  have Ld : CyclicPatchedModules.IsLetter (dfun c χG ξv) := isLetter_derivFun c hsm ξv
  have key := La.integ_congr_mod μ (Lb.add (Ld.smul (-(u - u')))) (𝔟 := Ideal.span {u - u'} * maximalIdeal O ^ j)
    (fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fu, dfun]
      exact key_pt hj hu hu' (dvd_mem (epow_sub_one_dvd p hcc1 _) hcc) (lin c ξv x) (χG x))
  rw [Lb.integ_add μ (Ld.smul _), Ld.integ_smul μ] at key
  convert key using 1
  ring

theorem h0_gen [IsFiniteZpModule p G] (μ : Iwasawa O G) {χG : G →* Oˣ} (hsm : ∀ x, ((χG x : Oˣ) : O) - 1 ∈ maximalIdeal O)
    (ξv θv : Fin r → ℤ_[p]) {cc : O} {m : ℕ} (hcc : cc - 1 ∈ maximalIdeal O ^ m) (hcc1 : cc - 1 ∈ maximalIdeal O) :
    CyclicPatchedModules.integ μ (fu c χG ξv θv cc 0) - CyclicPatchedModules.integ μ (fun x => (χG x : O)) ∈ maximalIdeal O ^ m := by
  refine (isLetter_oneUnitFunction c hsm ξv θv hcc1 (Submodule.zero_mem _)).integ_congr_mod μ (isLetter_unit c χG hsm) fun x => ?_
  simp only [fu, add_zero]
  rw [epow_one_base, mul_one,
    show (χG x : O) * epow p cc (-lin c θv x) - χG x = χG x * (epow p cc (-lin c θv x) - 1) by ring]
  exact Ideal.mul_mem_left _ _ (dvd_mem (epow_sub_one_dvd p hcc1 _) hcc)

end Main

end HenselAux
end ArtinAllFieldsProofs.CharacterZeros

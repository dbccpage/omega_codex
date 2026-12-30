import Gln.ForMathlib.Circuit.PowerOfTwoBoundCost
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.ThinCycles
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.Tree
later_mathlib

open Finset
open Fintype (card)
open Circuit (propIndicator)

theorem ZMod.exists_eq_sum_neg_two_pow {b : ℕ} (a : ZMod (2 ^ b)) :
    ∃ digit : Fin b → Prop, a = ∑ d : Fin b, (-2) ^ d.1 * propIndicator (digit d) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  suffices ∃ digit : Fin b → Prop,
      2 ^ b ∣ ∑ d : Fin b, (-2) ^ d.1 * propIndicator (digit d) - a from
    this.imp fun _ dvd => ((intCast_eq_intCast_iff_dvd_sub ..).2 (mod_cast dvd)).trans (by simp)
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have last : a = propIndicator (a % 2 = 1) + -2 * -(a / 2) := by grind [propIndicator]
    obtain ⟨digit, t, ht⟩ := ih (-(a / 2))
    refine ⟨Fin.cons (a % 2 = 1) digit, -t, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, Fin.cons_succ]
    simp only [Fin.cons_zero, Fin.val_zero]
    linear_combination -2 * ht - last

namespace PlaneNet

variable {P a n q r : ℕ}

def potential : Multiset (Sym2 (Fin P)) →+ ℕ :=
  ∑ I : Fin P × Fin P, Multiset.countPAddMonoidHom (∃ v ∈ ·, v ∈ Set.Icc I.1 I.2)

theorem card_le_of_count_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (rare : ∀ e, m.count e ≤ w) :
    m.card ≤ w * P ^ 2 := by
  have pairs : card (Sym2 (Fin P)) ≤ card (Fin P × Fin P) :=
    Fintype.card_le_of_surjective _ Sym2.mk_surjective
  grw [← Multiset.sum_count_eq_card fun e _ => mem_univ e, rare, sum_const, card_univ, pairs]
  simp [sq, mul_comm]

theorem potential_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (few : ∀ v, degree v m ≤ w) :
    potential m ≤ P ^ 4 * w := by
  have rare (e) : m.count e ≤ w := by
    grw [m.count_eq_card_filter_eq, ← few e.out.1,
      m.monotone_filter_right (q := (e.out.1 ∈ ·)) (by grind [Sym2.out_fst_mem])]
    exact (m.countP_eq_card_filter _).ge
  calc potential m ≤ ∑ _ : Fin P × Fin P, m.card := by
        rw [potential, AddMonoidHom.finsetSum_apply]
        exact sum_le_sum fun _ _ => m.countP_le_card _
    _ ≤ _ := by
        grw [card_le_of_count_le rare]
        simp
        lia

section Cycle
variable {m₀ : Multiset (Sym2 (Fin 4))} (thin : m₀ ∈ thinCycles n) {c : Fin 4 → Fin P}
  (hc : StrictMono c)
include thin

theorem apply_add_le_of_mem_thinCycles (Φ : Multiset (Sym2 (Fin 4)) →+ ℕ) {δ : ℕ}
    (gap : ∀ p, Φ (sides p) + δ ≤ Φ diagonals) : Φ m₀ + n * δ ≤ Φ (n • diagonals) := by
  obtain ⟨κ, few : ∑ p, κ p ≤ n, rfl⟩ := thin
  obtain ⟨t, ht⟩ := exists_add_of_le (le_of_add_le_right (gap 0))
  have side (p) : Φ (sides p) ≤ t := by linarith [gap p]
  simp only [map_sum, map_nsmul, smul_eq_mul]
  grw [side, ← sum_mul, few, ht, mul_add, add_comm]

include hc

theorem degree_cycle_le (v) : degree v (mapEnds c m₀) ≤ degree v (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have side (p) : degree v (mapEnds c (sides p)) ≤ degree v (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  exact apply_add_le_of_mem_thinCycles (δ := 0) thin ((degree v).comp (mapEnds c)) side

theorem potential_cycle_add_le :
    potential (mapEnds c m₀) + n ≤ potential (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  let meeting (m) (I : Fin P × Fin P) := (mapEnds c m).countP (∃ v ∈ ·, v ∈ Set.Icc I.1 I.2)
  have le (p I) : meeting (sides p) I ≤ meeting diagonals I := by
    fin_cases p <;> simp [meeting, Multiset.countP_cons, ← Multiset.cons_zero] <;> grind
  let span := ![(c 0, c 1), (c 1, c 2)]
  have one_side (p) : meeting (sides p) (span p) = 1 := by
    fin_cases p <;> simp [meeting, span, Multiset.countP_cons, ← Multiset.cons_zero] <;> grind
  have both_diagonals (p) : meeting diagonals (span p) = 2 := by
    fin_cases p <;> simp [meeting, span, Multiset.countP_cons, ← Multiset.cons_zero] <;> grind
  have gap (p) := calc potential (mapEnds c (sides p))
    _ = ∑ I, meeting (sides p) I := AddMonoidHom.finsetSum_apply ..
    _ < ∑ I, meeting diagonals I :=
        sum_lt_sum (fun I _ => le p I)
          ⟨span p, mem_univ _, by linarith [one_side p, both_diagonals p]⟩
    _ = potential (mapEnds c diagonals) := by simp [potential, meeting]
  simpa only [mul_one] using!
    apply_add_le_of_mem_thinCycles (δ := 1) thin (potential.comp (mapEnds c)) gap

end Cycle

theorem exists_diagonals_or_isNonCrossing (n : ℕ) (m : Multiset (Sym2 (Fin P))) :
    (∃ c, StrictMono c ∧ ∃ m', m = mapEnds c (n • diagonals) + m') ∨
      ∃ m₁ m₂, m = m₁ + m₂ ∧ IsNonCrossing {e | e ∈ m₁} ∧ m₂.card ≤ n * P ^ 2 := by
  by_cases planar : IsNonCrossing {e | e ∈ m.filter (n ≤ m.count ·)}
  ·
    exact .inr ⟨_, _, (m.filter_add_not _).symm, planar,
      card_le_of_count_le (by grind [Multiset.count_filter])⟩
  obtain ⟨u, v, u', v', _, _, _, first, second⟩ : ∃ u v u' v', u < v ∧ v < u' ∧ u' < v' ∧
      n ≤ m.count s(u, u') ∧ n ≤ m.count s(v, v') := by
    grind [IsNonCrossing, Multiset.mem_filter]
  have contained : n • ({s(u, u')} + {s(v, v')}) ≤ m := Multiset.le_iff_count.2 fun e => by
    simp [Multiset.count_singleton, -Multiset.singleton_add]
    grind
  exact .inl ⟨![u, v, u', v'], by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, *],
    le_iff_exists_add.1 (by simpa [Multiset.map_nsmul] using contained)⟩

variable {D : Type} [Fintype D] {N N' M b k t w : ℕ} {F G : List D → ZMod (2 ^ b)}
  {g : List D → ℤ}

def IsSumOfPlanarCounts (N M q : ℕ) (F : List D → ZMod (2 ^ b)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e i : J → ℕ) (g : J → List D → ℤ), card J ≤ 2 ^ N ∧
    (∀ ν, (i ν = q ∧ e ν < b ∨ i ν = M ∧ e ν ≤ 1) ∧ IsPlanarCount (i ν) q (g ν)) ∧
      ∀ x, x.length = q → F x = ∑ ν, (-2) ^ e ν * g ν x

theorem IsSumOfPlanarCounts.sum {ι : Type} [Fintype ι] {F : ι → _}
    (h : ∀ i, IsSumOfPlanarCounts N M q (F i))
    (few : card ι ≤ 2 ^ k) (le : k + N ≤ N') (eq : ∀ x, x.length = q → G x = ∑ i, F i x) :
    IsSumOfPlanarCounts N' M q G := by
  choose J _ e i g (card_le : ∀ i, card (J i) ≤ 2 ^ N) fills sum_eq using h
  refine ⟨Sigma J, inferInstance, _, _, _, ?_, fun ν => fills ν.1 ν.2,
    by simp +contextual [eq, sum_eq, Fintype.sum_sigma]⟩
  grw [Fintype.card_sigma, card_le, sum_const, card_univ, smul_eq_mul, few, ← le, pow_add]

theorem IsPlanarCount.isSumOfPlanarCounts (h : IsPlanarCount M q g) {μ : ℤ} (small : |μ| ≤ 2 ^ k) :
    IsSumOfPlanarCounts (b := b) (k + 2) M q (μ * g ·) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, μ = a + 2 ^ k * -2 := ⟨(μ + 2 ^ k * 2).toNat, by grind⟩
  have count : a + 2 ^ k ≤ 2 ^ (k + 2) := by zify; grind
  let e : Fin a ⊕ Fin (2 ^ k) → ℕ := Sum.elim 0 1
  have le_one (ν) : e ν ≤ 1 := by cases ν <;> simp [e]
  refine ⟨_, inferInstance, e, _, fun _ => g, by simpa, (⟨.inr ⟨rfl, le_one ·⟩, h⟩), fun x _ => ?_⟩
  simp [e, add_mul, mul_assoc]

open Classical in
theorem IsPlanarContraction.isSumOfPlanarCounts (h : IsPlanarContraction .univ q q F)
    (hb : b ≤ 2 ^ t) : IsSumOfPlanarCounts (t * q) M q F := by
  obtain ⟨Γ, T, -, value⟩ := h
  choose digit expand using fun a : ZMod (2 ^ b) => a.exists_eq_sum_neg_two_pow
  let T' (d : Γ.Vertex → Fin b) (u l) : ℤ := propIndicator (digit (T u l) (d u))
  let g (d) := Function.extend List.ofFn (Γ.value (T' d)) 0
  have value' (d x) : g d (.ofFn x) = Γ.value (T' d) x := List.ofFn_injective.extend_apply ..
  have filled (d) : IsPlanarCount q q (g d) := ⟨Γ, T' d, fun _ _ => Set.mem_range_self _, value' d⟩
  let e (d : Γ.Vertex → Fin b) := ∑ u, (d u).1
  have few : card {d // e d < b} ≤ 2 ^ (t * q) := by
    grw [Fintype.card_subtype_le, Fintype.card_fun, Fintype.card_fin, hb, Γ.card_le, pow_mul]
  refine ⟨_, _, (e ·.1), fun _ => q, (g ·.1), few, fun d => ⟨.inl ⟨rfl, d.2⟩, filled d⟩,
    fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := exists_ofFn_eq hx
  have tables : T = fun u l => ∑ i : Fin b, (-2) ^ i.1 * propIndicator (digit (T u l) i) := by
    simp only [← expand]
  have vanishes (d) (le : b ≤ e d) : (-2 : ZMod (2 ^ b)) ^ e d = 0 := by
    rw [neg_pow, pow_eq_zero_of_le (a := 2) le (mod_cast ZMod.natCast_self (2 ^ b)), mul_zero]
  calc F (.ofFn x) = ∑ d, (-2) ^ e d * (g d (.ofFn x) : ZMod (2 ^ b)) := by
        rw [value, tables]
        simp [value', T', e, PlaneGraph.value, prod_univ_sum, prod_mul_distrib, mul_sum,
          prod_pow_eq_pow_sum, sum_comm (γ := Γ.Edge → D)]
    _ = _ := by
        push_cast
        exact sum_congr_set {d | e d < b} _ _ (fun _ _ => rfl) (by simp +contextual [vanishes])

section PatchLemma
variable {m m' : Multiset (Sym2 (Fin P))}

variable (D) in
def NetworksAreSumsOfPlanarCounts (b N M q : ℕ) (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ T : (Fin P → Option D) → ℤ, IsNetwork m T → ∀ μ : ℤ,
    IsSumOfPlanarCounts (b := b) N M q fun x => μ * T (legInputs P x)

theorem NetworksAreSumsOfPlanarCounts.add (splits : NetworksAreSumsOfPlanarCounts D b N M q m)
    (le : m'.card + N ≤ N') :
    NetworksAreSumsOfPlanarCounts D b N' M q (m + m') := by
  classical
  intro T h μ
  obtain ⟨U, network, rfl⟩ := isNetwork_add_iff.1 h
  have fixed (z) := network.comp fun v a => (a, bitsAt (endsOf m') v z)
  exact .sum (fun z => splits _ (fixed z) μ) (by simp) le (by simp [mul_sum])

variable (hq : q ∈ Set.Ioc 0 P)
include hq

theorem IsNetwork.isPlanarContraction_of_isNonCrossing {R : Type} [CommRing R]
    {T : (Fin P → Option D) → ℤ}
    (h : IsNetwork m T) (few : ∀ v, degree v m ≤ w) (hD : 2 ^ (2 * w) ≤ card D)
    (planar : IsNonCrossing {e | e ∈ m}) (μ : R) :
    IsPlanarContraction .univ q q fun x => μ * T (legInputs P x) := by
  let S := Fin (2 ^ w)
  obtain ⟨test, r, eq⟩ := h.exists_sum_indicator_pair_relations (S := S) (Fintype.card_fin _).ge few
  obtain ⟨code⟩ : Nonempty (S × S ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by simpa [S, two_mul, pow_add] using hD)
  let single (v : Fin P) (x : List D) (s : _ → S) : R := propIndicator (test v x[v.1]? (s v))
  let pair (u v) (_ : List D) (s : _ → S) : R := propIndicator (s(u, v) ∈ m → r u v (s u) (s v))
  let factors := pairProducts R D S {e | e ∈ m}
  let first : Fin P := ⟨0, hq.1.trans_le hq.2⟩
  have scalar : (fun _ _ => μ) ∈ factors :=
    mem_pairProducts (u := first) (v := first) (fun _ _ _ => μ) (by simp)
  have singles (v) : single v ∈ factors :=
    mem_pairProducts (v := v) (fun y a _ => propIndicator (test v y a)) (by simp)
  have pairs (u v) : pair u v ∈ factors := by
    by_cases chord : s(u, v) ∈ m
    · exact mem_pairProducts (fun _ a a' => propIndicator (_ → r u v a a')) (by simp [chord])
    · simpa [pair, chord] using! one_mem _
  have product : (fun _ _ => μ) * ((∏ v, single v) * ∏ u, ∏ v, pair u v) ∈ factors :=
    mul_mem scalar (mul_mem (prod_mem fun v _ => singles v)
      (prod_mem fun u _ => prod_mem fun v _ => pairs u v))
  refine (planar.isPlanarContraction_sum code product hq).congr fun x _ => ?_
  simp [eq, single, pair, mul_sum, ← Circuit.propIndicator_and, ← Circuit.propIndicator_forall]

variable [Inhabited D] {a : ℕ} (hD : card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)))
  (hM : (2 * P + 1) ^ 2 ≤ M) (crossing : HasThinApproximation a r (15 * n) (2 ^ b))
  (narrow : (P + 3) ^ 2 * (a + r) ≤ n) (pos : 0 < r)
include hD hM crossing narrow pos

theorem networksAreSumsOfPlanarCounts_of_thinCycles {c : Fin 4 → Fin P} (hc : c.Injective)
    (few : ∀ v, degree v m ≤ n / 2) (many : 97 * n ≤ N)
    (cycles : ∀ m₀ ∈ thinCycles (a + r), NetworksAreSumsOfPlanarCounts D b N M q
      (mapEnds c m₀ + m)) :
    NetworksAreSumsOfPlanarCounts D b (r + N) M q (mapEnds c (a • diagonals) + m) := by
  classical
  intro T h μ
  obtain ⟨wide, short⟩ := hD
  obtain ⟨Φ, U, crossed, rfl : T = Φ U, plug⟩ := h.exists_plug (Fintype.card_fin _).ge few hc
  have large : 9 * (a + r) ≤ n := by lia
  have inputs : ((card D + 1) * 2 ^ (n / 2)) ^ 4 ≤ 2 ^ (15 * n) := by log_bound
  obtain ⟨ι, _, Y, μ', X, Z, count, thin, small,
    identity : μ • U = X + ∑ i, μ' i • Y i + 2 ^ b • Z⟩ := crossing crossed (by simpa) μ
  let term : Option ι → List D → ZMod (2 ^ b)
    | none, x => ∑ y, X y * Φ (Pi.single y 1) (legInputs P x)
    | some i, x => μ' i * Φ (Y i) (legInputs P x)
  have grid (y) : IsPlanarCount M q (Φ (Pi.single y 1) ∘ legInputs P) :=
    .mono (IsSmallNetwork.isPlanarCount
    ⟨P, ⟨hq.2, le_rfl⟩, _, by simpa, _, plug 0 _ (isNetwork_single y), rfl⟩ wide hq.1) hM
  have error : IsSumOfPlanarCounts N M q (term none) :=
    .sum (k := 15 * n) (fun y => (grid y).isSumOfPlanarCounts (small y))
      (by simpa) (by lia) fun _ _ => rfl
  have cycle (i) : IsSumOfPlanarCounts N M q (term (some i)) := by
    obtain ⟨m₀, thin, network⟩ := thin i
    exact cycles m₀ thin _ (plug m₀ (Y i) network) (μ' i)
  refine .sum (F := term) (k := r) (Option.rec error cycle) (by simpa using count) le_rfl
    fun x _ => ?_
  have applied (x) : μ * Φ U x =
      ∑ y, X y * Φ (Pi.single y 1) x + ∑ i, μ' i * Φ (Y i) x + 2 ^ b * Φ Z x := by
    rw [pi_eq_sum_univ' X] at identity
    simpa [-zsmul_eq_mul, -nsmul_eq_mul] using congr(Φ $identity x)
  have modulus : (2 ^ b : ZMod (2 ^ b)) = 0 := mod_cast ZMod.natCast_self _
  rw [← Int.cast_mul, applied]
  simp [term, modulus]

theorem networksAreSumsOfPlanarCounts_of_potential_lt (hb : b ≤ 2 ^ (r * 2))
    (few : ∀ v, degree v m ≤ n / 2) {J : ℕ}
    (low : potential m < (a + r) * J) (many : 3 * r * J + 97 * n ≤ N) :
    NetworksAreSumsOfPlanarCounts D b N M q m := by
  induction J generalizing m N with | zero => simp at low | succ J ih =>
  obtain ⟨c, hc, m, rfl⟩ | ⟨m, m', rfl, planar, rare⟩ := exists_diagonals_or_isNonCrossing (a + r) m
    <;> simp only [map_add (degree _)] at few
  ·
    have cycles (m₀) (thin : m₀ ∈ thinCycles (a + r)) :
        NetworksAreSumsOfPlanarCounts D b (3 * r * J + 97 * n) M q (mapEnds c m₀ + m) :=
      ih (fun v => by grw [map_add, degree_cycle_le thin hc, few])
        (by grind [potential_cycle_add_le thin hc]) le_rfl
    have exchangedPairs :=
      networksAreSumsOfPlanarCounts_of_thinCycles hq hD hM crossing narrow pos hc.injective
      (fun v => le_add_self.trans (few v)) le_add_self cycles
    rw [add_nsmul, map_add, add_right_comm]
    exact exchangedPairs.add (by simp; lia)
  ·
    have trees : NetworksAreSumsOfPlanarCounts D b (r * 2 * q) M q m := fun T h μ =>
      (h.isPlanarContraction_of_isNonCrossing hq (fun v => le_self_add.trans (few v))
        (by grw [← hD.1, n.mul_div_le]) planar _).isSumOfPlanarCounts hb
    exact trees.add (by grw [rare, hq.2, ← many, ← narrow]; lia)

end PatchLemma

theorem eventually_isSumOfPlanarCounts {O : Type} [Tensor.NormedDomain O]
    (h : ¬Tensor.HasNonTreeFunctional O) (B C : ℕ) (hM : (2 * B + 1) ^ 2 ≤ M) :
    ∀ᶠ n in Filter.atTop, ∀ (D : Type) [Fintype D] [Inhabited D],
      card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)) → ∀ q > 0, ∀ f : List D → ℤ, IsSmallNetwork B n q f →
        ∀ b ≤ C * n, ∀ μ : ℤ, IsSumOfPlanarCounts (b := b) (100 * n) M q (μ * f ·) := by
  let L := (B + 3) ^ 2 * (B ^ 4 + 1)
  have L_pos : 0 < L := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop L_pos.ne').eventually
    ((eventually_hasThinApproximation h (C := (15 + C) * (2 * L)) (by positivity)).and
      (Filter.eventually_gt_atTop (C * (2 * L))))]
    with n ⟨crossings, large⟩
  rintro D _ _ hD q hq f ⟨P, ⟨q_le, hP⟩, m, few, T, network, rfl⟩ b hb
  set r := n / L
  have narrow : (P + 3) ^ 2 * (B ^ 4 * r + r) ≤ n := by
    grw [hP, ← n.mul_div_le L]
    lia
  have n_le : n ≤ 2 * L * r := by
    grw [show n < L * (r + 1) from Nat.lt_mul_div_succ n L_pos, show r + 1 ≤ 2 * r by omega]
    lia
  have crossing : HasThinApproximation (B ^ 4 * r) r (15 * n) (2 ^ b) :=
    crossings _ (by lia) _ _ (by grw [hb, mul_assoc, ← n_le, add_mul])
  have digits : b ≤ 2 ^ (r * 2) := by
    grw [hb, n_le, ← mul_assoc, large, pow_mul, ← r.lt_two_pow_self, sq]
  have low : potential m < (B ^ 4 * r + r) * L := by
    grw [potential_le few, hP, show n / 2 ≤ L * r by lia]
    linarith [Nat.mul_pos L_pos large.pos]
  exact networksAreSumsOfPlanarCounts_of_potential_lt ⟨hq, q_le⟩ hD
    (hM := by grw [hP, hM]) crossing narrow large.pos
    digits few low (by linarith [show L * r ≤ n from n.mul_div_le L]) T network

end PlaneNet

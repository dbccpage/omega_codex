import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.LocalParameters
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}
  {α β : Type} [Fintype α] [Fintype β] {r : α → J → ℂ} {r' : β → J → ℂ} {L'' : Submodule ℤ (J → ℂ)}

variable (L L') in
structure Iso : Prop where
  le : L ≤ L'
  ex : ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ L', m • a ∈ L

variable (L L' r) in
structure Reps : Prop extends Iso L L' where
  mem : ∀ i, r i ∈ L'
  inj : ∀ i j, r i - r j ∈ L → i = j
  surj : ∀ y ∈ L', ∃ i, y - r i ∈ L

theorem Iso.tors_eq (h : Iso L L') : tors L' = tors L :=
  h.ex.elim fun m k => Subset.antisymm (fun x ⟨n, a, b⟩ => ⟨m * n, mul_ne_zero k.1 a, mul_smul m n x ▸ k.2 _ b⟩) (tors_mono h.le)
variable (ι) in
theorem Iso.gd [g : Gd ι L] (h : Iso L L') : Gd ι L' :=
  ⟨h.ex.elim fun _ k => g.lat.of_nsmul k.1 k.2 fun _ a => mem_tors (h.le a), h.tors_eq ▸ g.all⟩
theorem Iso.split (h : Iso L L'') (a : L ≤ L') (b : L' ≤ L'') : Iso L L' ∧ Iso L' L'' :=
  h.ex.elim fun m k => ⟨⟨a, m, k.1, fun x h => k.2 x (b h)⟩, b, m, k.1, fun x h => a (k.2 x h)⟩

variable (ι) in
theorem Iso.reps [Gd ι L] (h : Iso L L') : ∃ (α : Type) (_ : Fintype α) (r : α → J → ℂ), Reps L L' r := by
  obtain ⟨m, n, k⟩ := h.ex
  have : Module.Finite ℤ (L'.map L.mkQ) := Module.Finite.iff_fg.2 ((h.gd ι).lat.fg.map _)
  have : Finite (L'.map L.mkQ) := Module.finite_of_fg_torsion _ <| by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨m, by simpa⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero L (x := (m : ℤ) • x)).2 (by simpa using k x hx))⟩
  choose r a b using fun x : L'.map L.mkQ => Submodule.mem_map.1 x.2
  exact ⟨_, .ofFinite _, r, h, a, fun i j e => Subtype.ext (by rw [← b, ← b]; exact (Submodule.Quotient.eq L).2 e),
    fun y hy => ⟨_, (Submodule.Quotient.eq L).1 (b ⟨_, y, hy, rfl⟩).symm⟩⟩

variable (ι L r) in
def Tr (δ : ℂ) : Prop := ∀ G, (∀ i, At ι L (r i) G) → ‖ι (∑ i, G (r i))‖ ≤ ‖ι δ‖

namespace Reps
variable (h : Reps L L' r)
include h

theorem tor (i) : r i ∈ tors L := h.tors_eq ▸ mem_tors (h.mem i)

theorem equiv (k : Reps L L' r') : ∃ e : α ≃ β, ∀ i, r i - r' (e i) ∈ L := by
  choose e he using fun i => k.surj _ (h.mem i)
  choose f hf using fun i => h.surj _ (k.mem i)
  exact ⟨⟨e, f, fun i => (h.inj _ _ (by simpa using add_mem (he i) (hf (e i)))).symm, fun i => (k.inj _ _ (by simpa using add_mem (hf i) (he (f i)))).symm⟩, he⟩

theorem per (a : Per L G) : (Per L' fun z => ∑ i, G (z + r i)) ∧ Per L' fun z => ∏ i, G (z + r i) := by
  simp only [Per, ← forall_and]
  intro z l hl
  obtain ⟨e, he⟩ := equiv (r := (l + r ·)) ⟨h.1, fun i => add_mem hl (h.mem i), by simpa using h.inj,
    fun y hy => by simpa [sub_sub] using h.surj _ (sub_mem hy hl)⟩ h
  have (i : α) : G (z + l + r i) = G (z + r (e i)) := a.eq (by simpa [add_assoc] using he i)
  exact ⟨Fintype.sum_equiv e _ _ this, Fintype.prod_equiv e _ _ this⟩

theorem trans (k : Reps L' L'' r') (I : Iso L L'') : Reps L L'' fun i : β × α => r' i.1 + r i.2 := by
  refine ⟨I, fun i => add_mem (k.mem _) (k.le (h.mem _)), fun ⟨a, b⟩ ⟨c, d⟩ e => ?_, fun y hy => ?_⟩
  · obtain rfl := k.inj a c (by convert sub_mem (h.le e) (sub_mem (h.mem b) (h.mem d)) using 1; dsimp only; abel)
    rw [h.inj b d (by simpa using e)]
  · obtain ⟨a, ha⟩ := k.surj y hy
    obtain ⟨b, hb⟩ := h.surj _ ha
    exact ⟨(a, b), by rwa [sub_sub] at hb⟩

theorem zero : ∃ o, r o ∈ L ∧ ∀ i ≠ o, r i ∉ L := by
  obtain ⟨o, ho⟩ : ∃ o, r o ∈ L := by simpa using h.surj 0 (zero_mem _)
  exact ⟨o, ho, fun i n m => n (h.inj _ _ (sub_mem m ho))⟩

theorem at_zero (a : ∀ i, At ι L (r i) G) : At ι L 0 G := h.zero.elim fun o k => (a o).zero.of_eq fun z => (a o).1 z _ k.1

variable [Gd ι L]

theorem descend (a : At ι L x G) (per : Per L' G) : At ι L' x G :=
  a.descend (h.gd ι).lat h.le h.tors_eq (fun y hy => (h.surj y hy).imp fun i k => ⟨h.mem i, k⟩) per

theorem at_tr (b : Tr ι L r δ) (a : ∀ i, At ι L (r i) G) : At ι L' 0 fun z => δ⁻¹ * ∑ i, G (z + r i) := by
  refine h.descend ((at_sum zero_tors fun i _ => (a i).zero).div ?_) fun z l hl => congrArg (δ⁻¹ * ·) ((h.per (h.at_zero a).1).1 z l hl)
  filter_upwards [eventually_all.2 fun i => (a i).zero.ev] with y k
  exact b (fun z => G (y + z)) fun i =>
    (At.move (G := fun z => G (z + r i)) (y := y - r i) (by simpa using k i) (h.tor i)).of_eq fun z => congrArg G (by abel)

theorem push (b : Tr ι L r (F 0)) (n : F 0 ≠ 0) (f : ∀ i, At ι L (r i) F ∧ (r i ∉ L → F (r i) = 0)) (g : ∀ i, At ι L (r i) G ∧ G (r i) = 0) :
    ∃ G', At ι L' 0 G' ∧ dd G' = dd G := by
  have a i := (f i).1.mul (g i).1
  obtain ⟨o, ho, k⟩ := h.zero
  refine ⟨_, h.at_tr b a, ?_⟩
  rw [differentialAtZero_const_mul (at_sum zero_tors fun i _ => (a i).zero), differentialAtZero_sum fun i => (a i).zero]
  simp only [differentialAtZero_mul (f _).1.zero (g _).1.zero, zero_add, (g _).2, zero_smul, add_zero]
  rw [Fintype.sum_eq_single o fun i n => by simp [(f i).2 (k i n)], (f o).1.1.eq (x := r o) (y := 0) (by simpa)]
  simp [(g o).1.1 _ _ ho, n]
end Reps

variable [Gd ι L]

theorem Iso.lift [Gd ι L'] (I : Iso L L') (hy : y ∈ conn ι L') : ∃ l ∈ L', y + l ∈ conn ι L := by
  obtain ⟨α, _, r, h⟩ := I.reps ι
  obtain ⟨o, ho, -⟩ := h.zero
  by_contra! n
  obtain ⟨g, g0, k⟩ := exists_bump (ι := ι) (L := L) ((finite_range r).union (finite_range (y + r ·)))
    (union_subset (range_subset_iff.2 h.tor) (range_subset_iff.2 fun i => add_mem_tors (I.tors_eq ▸ conn_tors hy) (h.tor i)))
  have a i := (at_const (δ := 1) (h.tor i) (by simp)).sub (k _ (.inl ⟨i, rfl⟩)).1
  have z i : g (y + r i) = 0 := (k _ (.inr ⟨i, rfl⟩)).2 (n _ (h.mem i))
  have := (h.descend (at_prod zero_tors fun i _ => (a i).zero) (h.per (a o).1).2).close hy
  rw [Finset.prod_eq_zero (f := fun i => 1 - g (0 + r i)) (Finset.mem_univ o) (((a o).1 0 _ ho).trans (by simp [g0]))] at this
  simp [z] at this

theorem Iso.parts (I : Iso L L') (ι : ℂ →+* ℂ_[p]) [Gd ι L] : Iso L (L' ⊓ conn ι L) ∧ Iso (L' ⊓ conn ι L) L' := I.split (le_inf I.le le_conn) inf_le_left

theorem Iso.etale (I : Iso L L') (a : At ι (L' ⊓ conn ι L) 0 G) : ∃ G', At ι L' 0 G' ∧ dd G' = dd G := by
  have := (I.parts ι).1.gd ι
  obtain ⟨α, _, r, h⟩ := (I.parts ι).2.reps ι
  have t := range_subset_iff.2 h.tor
  obtain ⟨F, F0, k⟩ := exists_bump (ι := ι) (finite_range r) t
  rw [forall_mem_range] at k
  have z i (n : r i ∉ L' ⊓ conn ι L) := (k i).2 fun m => ((I.parts ι).1.lift m).elim fun l e =>
    n ⟨h.mem i, ((conn ι L).add_mem_iff_left e.1.2).1 e.2⟩
  have a' := a.sub_const_mem_stalk a.le
  obtain ⟨c, c0, d⟩ := a'.2
  obtain ⟨g, hg⟩ := exists_ratio c ((finite_range r).insert 0) (insert_subset zero_tors t)
  rw [forall_mem_insert, forall_mem_range] at hg
  have u := hg.1.2.1.2 c0
  have b i := ((hg.2 i).2.2 _ a'.1 d).mul (k i).1
  refine (h.push (F := F) (fun G a => by rw [F0, map_one, norm_one]; exact sum_le zero_le_one fun i _ => (a i).le) (by simp [F0])
    (fun i => ⟨(k i).1, z i⟩) fun i => ⟨(b i).smul (δ := (g 0)⁻¹) (by simp [u]), ?_⟩).imp fun _ e => ⟨e.1, e.2.trans ?_⟩
  · by_cases m : r i ∈ L' ⊓ conn ι L
    · simp [a.1.eq (x := r i) (y := 0) (by rwa [sub_zero])]
    · simp [z i m]
  · rw [differentialAtZero_const_mul (h.at_zero b), differentialAtZero_mul (a'.mul hg.1.1) (h.at_zero fun i => (k i).1), differentialAtZero_mul a' hg.1.1]
    simp [F0, ne_of_norm u]

theorem differences {q : ℕ} (hq : (q + 1).Prime) (hy : y ∈ conn ι L) (qy : (q + 1) • y ∈ L) {t} (ht : At ι L 0 t) (t0 : t 0 = 0) (ty : t y ≠ 0)
    (lip : ∀ {x G}, At ι L x G → ‖ι (G (x + y) - G x)‖ ≤ ‖ι (t y)‖) :
    (∀ G, At ι L 0 G → ‖ι (∑ i ∈ .range (q + 1), G (i • y))‖ ≤ ‖ι (t y)‖ ^ q ∧ ∀ i : ℕ, (∀ j < i, G (j • y) = 0) → ‖ι (G (i • y))‖ ≤ ‖ι (t y)‖ ^ i) ∧
      ∀ i ≤ q, ∀ j < i, ‖ι (t (i • y) - t (j • y))‖ = ‖ι (t y)‖ := by
  have ρ1 : ‖ι (t y)‖ < 1 := by simpa [t0] using ht.close hy
  have D {G} (a : At ι L 0 G) : At ι L 0 ((t y)⁻¹ • fwdDiff y G) := ((hy G a).zero.sub a).div (a.ev.mono fun _ => lip)
  have Δ {G} (a : At ι L 0 G) i : ‖ι ((fwdDiff y)^[i] G 0)‖ ≤ ‖ι (t y)‖ ^ i := by
    induction i generalizing G with
    | zero => simpa using a.le
    | succ i ih => simpa [pow_succ', inv_mul_le_iff₀, ty] using ih (D a)
  have sum (G : (J → ℂ) → ℂ) n : ∑ i ∈ .range n, G (i • y) = ∑ i ∈ .range n, (fwdDiff y)^[i] G 0 * n.choose (i + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ_comm, ih, ← zero_add (n • y), shift_eq_sum_fwdDiff_iter y G]
      simp [Nat.choose_succ_succ', mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_range_succ, mul_comm, add_right_comm]
  have tr {G} (a : At ι L 0 G) : ‖ι (∑ i ∈ .range (q + 1), G (i • y) - G 0 * (q + 1 : ℕ))‖ ≤ max (‖ι (t y)‖ * ‖ι (q + 1 : ℕ)‖) (‖ι (t y)‖ ^ q) := by
    rw [sum, Finset.sum_range_succ', zero_add, Nat.choose_one_right, Function.iterate_zero_apply, add_sub_cancel_right]
    refine sum_le (by positivity) fun i hi => ?_
    obtain rfl | l := (Nat.add_one_le_of_lt (Finset.mem_range.1 hi)).eq_or_lt
    · exact le_max_of_le_right (by simpa using Δ a (i + 1))
    obtain ⟨c, e⟩ := hq.dvd_choose_self (k := i + 1 + 1) (by omega) (by omega)
    rw [e, mul_comm _ c, Nat.cast_mul, map_mul, norm_mul]
    exact le_max_of_le_left (mul_le_mul ((Δ a _).trans (pow_le_of_le_one (norm_nonneg _) ρ1.le i.succ_ne_zero))
      (mul_le (natCast_mem (complexPadicIntegers ι) c)) (norm_nonneg _) (norm_nonneg _))
  obtain ⟨u, au, u0, tel⟩ : ∃ u, At ι L 0 u ∧ u 0 = 1 ∧ ∀ n, t (n • y) = t y * ∑ i ∈ .range n, u (i • y) :=
    ⟨_, D ht, by simp [fwdDiff, t0, ty], fun n => by
      induction n with
      | zero => simp [t0]
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, succ_nsmul]; simp [fwdDiff, ty]⟩
  have small : ‖ι (q + 1 : ℕ)‖ ≤ ‖ι (t y)‖ ^ q := by
    have := tr au
    rw [(mul_eq_zero.1 ((tel (q + 1)).symm.trans ((ht.1.eq (by rwa [sub_zero])).trans t0))).resolve_left ty, u0, one_mul, zero_sub, map_neg, norm_neg] at this
    exact (le_max_iff.1 this).resolve_left (mul_lt_of_lt_one_left (norm_pos_iff.2 ((map_ne_zero ι).2 (Nat.cast_ne_zero.2 hq.ne_zero))) ρ1).not_ge
  refine ⟨fun G a => ⟨?_, fun i z => ?_⟩, fun i hi j hj => ?_⟩
  · simpa only [sub_add_cancel] using add_le ((tr a).trans (max_le ((mul_le_of_le_one_left (norm_nonneg _) ρ1.le).trans small) le_rfl)) ((mul_le a.le).trans small)
  · have := Δ a i
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by rw [zero_add, z j (Finset.mem_range.1 hj), smul_zero]] at this
    simpa using this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj.le
  rw [tel, tel, ← mul_sub, Finset.sum_range_add, add_sub_cancel_left, map_mul, norm_mul, unit_of_sub (a := Finset.sum _ _) (b := d), mul_one]
  · simpa [u0] using sum_lt (s := .range d) fun i _ => au.close (nsmul_mem hy (j + i))
  refine eq_of_le_of_not_lt (natCast_mem (complexPadicIntegers ι) d) fun l => ?_
  obtain ⟨a, b, e⟩ := (Nat.coprime_of_lt_prime (n := d) (by omega) (by omega) hq).isCoprime
  have := add_lt ((mul_le (intCast_mem (complexPadicIntegers ι) a)).trans_lt (small.trans_lt (pow_lt_one₀ (norm_nonneg _) ρ1 (by omega))))
    ((mul_le (intCast_mem (complexPadicIntegers ι) b)).trans_lt l)
  rw [show (a * (q + 1 : ℕ) + b * d : ℂ) = 1 by exact_mod_cast e] at this
  simp at this

theorem prime_step [Gd ι L'] {q : ℕ} (hq : (q + 1).Prime) (hy : y ∈ conn ι L) (qy : (q + 1) • y ∈ L) (ny : y ∉ L)
    (h : Reps L L' fun i : Fin (q + 1) => i.1 • y) : ∃ δ ≠ 0, Tr ι L (fun i : Fin (q + 1) => i.1 • y) δ ∧ ‖ι δ‖ * vol ι L ≤ vol ι L' := by
  rw [vol]; generalize par ι L = T
  obtain ⟨a, ha⟩ := not_forall.1 (mt (T.zeros y) ny)
  have : Nonempty J := ⟨a⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun a => ‖ι (T.t a y)‖
  have ty : T.t b y ≠ 0 := fun e => ha (by simpa [e] using hb a)
  have ht := T.reg b
  obtain ⟨tr, dist⟩ := differences hq hy qy ht (T.zero b) ty fun {x G} a => by
    obtain ⟨g, hg, e⟩ := T.span a.zero
    rw [zero_add] at e
    rw [add_comm, e]
    exact sum_le (norm_nonneg _) fun a _ => (mul_le (hy _ (hg a)).le).trans (hb a)
  have on {G} (a : At ι L 0 G) (i : ℕ) : At ι L (i • y) G := nsmul_mem hy i G a
  let P i z := ∏ j ∈ .range i, (T.t b z - T.t b ((j + 1) • y))
  have aP i : At ι L 0 (P i) := at_prod zero_tors fun j _ => ht.sub_const_mem_stalk (on ht _).le
  have zP {i j} (l : j < i) : P i ((j + 1) • y) = 0 := Finset.prod_eq_zero (Finset.mem_range.2 l) (sub_self _)
  have zP' {i j} (l : j ≤ i) : P i (j • y) * T.t b (j • y) = 0 := by
    cases j
    · simp [T.zero]
    · rw [zP l, zero_mul]
  have dP i : dd (fun z => P i z * T.t b z) = P i 0 • dd (T.t b) := by rw [differentialAtZero_mul (aP i) ht]; simp [T.zero]
  have d0 i (l : i < q) : ‖ι (T.t b ((i + 1) • y))‖ = ‖ι (T.t b y)‖ := by simpa [T.zero] using dist (i + 1) l 0 (by omega)
  have nP i z (h : ∀ j < i, ‖ι (T.t b z - T.t b ((j + 1) • y))‖ = ‖ι (T.t b y)‖) : ‖ι (P i z)‖ = ‖ι (T.t b y)‖ ^ i := by
    rw [map_prod, norm_prod, Finset.prod_eq_pow_card fun j hj => h j (Finset.mem_range.1 hj), Finset.card_range]
  have n0 := nP q 0 (by simpa [T.zero] using d0)
  clear_value P
  have ne : P q 0 ≠ 0 := fun e => by simpa [e, ty] using n0.symm
  have B : Tr ι L (fun i : Fin (q + 1) => i.1 • y) (P q 0) := fun G a => by simpa only [Finset.sum_range, n0] using (tr G (h.at_zero a)).1
  have push {G} (a : At ι L 0 G) (z : ∀ j ≤ q, G (j • y) = 0) := h.push B ne (fun i => ⟨on (aP q) i, by
    obtain ⟨_ | i, l⟩ := i
    · simp
    · exact fun _ => zP (by omega)⟩) fun i => ⟨on a i, z i i.is_le⟩
  have newton a i (l : i ≤ q) : ∃ (G : _) (c : ℂ), At ι L 0 G ∧ (∀ j ≤ i, G (j • y) = 0) ∧ dd G = dd (T.t a) + c • dd (T.t b) := by
    induction i with
    | zero => exact ⟨_, 0, T.reg a, by simp [T.zero], by simp⟩
    | succ i ih =>
      obtain ⟨G, c, aG, z, e⟩ := ih (by omega)
      obtain ⟨w, hw⟩ : ∃ w, P i ((i + 1) • y) * T.t b ((i + 1) • y) = w := ⟨_, rfl⟩
      have nw : ‖ι w‖ = ‖ι (T.t b y)‖ ^ (i + 1) := by rw [← hw, map_mul, norm_mul, d0 i l, nP i _ fun j _ => dist _ l _ (by omega), pow_succ]
      have w0 : w ≠ 0 := fun e => by simpa [e, ty] using nw.symm
      have a' := ((aP i).mul ht).smul (δ := G ((i + 1) • y) / w) <| by
        rw [map_div₀, norm_div, nw]; exact div_le_one_of_le₀ ((tr G aG).2 _ fun j _ => z j (by omega)) (by positivity)
      refine ⟨_, c - G ((i + 1) • y) / w * P i 0, aG.sub a', fun j hj => ?_, by rw [differentialAtZero_sub aG a', differentialAtZero_const_mul ((aP i).mul ht), dP, e]; module⟩
      obtain l | rfl : j ≤ i ∨ j = i + 1 := by omega
      · simp only [z j l, zP' l]; simp
      · simp only [hw]; simp [w0]
  have (a : J) : ∃ (G : _) (c : ℂ), At ι L' 0 G ∧ (a = b → c = 0) ∧ dd G = (if a = b then P q 0 else 1) • (dd (T.t a) + c • dd (T.t b)) := by
    by_cases n : a = b
    · exact (push ((aP q).mul ht) fun _ => zP').imp fun G k => ⟨0, by simp [k, n, dP]⟩
    · obtain ⟨G, c, aG, z, e⟩ := newton a q le_rfl
      exact (push aG z).imp fun G k => ⟨c, by simp [k, n, e]⟩
  choose f c af c0 e using this
  refine ⟨_, ne, B, le_of_eq_of_le ?_ (jac_le af)⟩
  rw [← norm_mul, ← map_mul, jac, jac, ← det_eq_of_forall_row_eq_smul_add_const (A := of fun a => dd (T.t a) + c a • dd (T.t b))
    (B := of fun a => dd (T.t a)) c b (c0 b rfl) fun _ _ => rfl, ← Fintype.prod_ite_eq' b fun _ => P q 0, ← det_mul_column, funext e]
  rfl

theorem Reps.trace_vol [Gd ι L'] (h : Reps L L' r) (c : L' ≤ conn ι L) (a : At ι L 0 G) : ‖ι (∑ i, G (r i))‖ * vol ι L ≤ vol ι L' := by
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing L α G with | _ n ih
  obtain rfl | lt := h.le.eq_or_lt
  · exact mul_le_of_le_one_left vol_pos.le (sum_le zero_le_one fun i _ => (c (h.mem i) G a).le)
  obtain ⟨y, hy, pr⟩ : ∃ y ∈ L', (addOrderOf (L.mkQ y)).Prime := by
    obtain ⟨y, hy, n⟩ := SetLike.exists_of_lt lt
    obtain ⟨m, m0, k⟩ := h.ex
    have f : IsOfFinAddOrder (L.mkQ y) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, by omega, (Submodule.Quotient.mk_eq_zero L).2 (k y hy)⟩
    obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (n := addOrderOf (L.mkQ y)) (by simpa)
    exact ⟨_, nsmul_mem hy (addOrderOf (L.mkQ y) / q), by rwa [map_nsmul, addOrderOf_nsmul_addOrderOf_sub f.addOrderOf_pos.ne' d]⟩
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero pr.ne_zero
  obtain ⟨I, I'⟩ := h.split (L' := L ⊔ ℤ ∙ y) le_sup_left (sup_le h.le (by simpa))
  have R : Reps L (L ⊔ ℤ ∙ y) fun i : Fin (q + 1) => i.1 • y := by
    refine ⟨I, fun i => nsmul_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) _,
      fun i j e => Fin.ext (nsmul_injOn_Iio_addOrderOf (i.2.trans_eq hq.symm) (j.2.trans_eq hq.symm) ((Submodule.Quotient.eq L).2 e)), fun z hz => ?_⟩
    obtain ⟨l, hl, _, hm, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hm
    classical
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 ((addOrderOf_pos_iff.1 pr.pos).mem_zmultiples_iff_mem_range_addOrderOf.1 ⟨m, rfl⟩)
    exact ⟨⟨i, hq ▸ Finset.mem_range.1 hi⟩, by rw [add_sub_assoc]; exact add_mem hl ((Submodule.Quotient.eq L).1 e.symm)⟩
  generalize L ⊔ ℤ ∙ y = M at *
  have := I.gd ι
  obtain ⟨δ, ne, B, v⟩ := prime_step (hq ▸ pr) (c hy) ((Submodule.Quotient.mk_eq_zero L).1 (by rw [← hq]; exact addOrderOf_nsmul_eq_zero (L.mkQ y)))
    (by simpa using pr.ne_one) R
  obtain ⟨β, _, r', k⟩ := I'.reps ι
  obtain ⟨e, he⟩ := h.equiv (R.trans k h.1)
  have := k.zero.nonempty
  refine le_trans ?_ (ih (Fintype.card β) ?_ k (fun z hz => conn_map .id I.le (c hz)) (R.at_tr B fun i => c (nsmul_mem hy _) G a) rfl)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v (norm_nonneg _))
    rw [← mul_assoc, ← norm_mul, ← map_mul, mul_comm _ δ, ← Finset.mul_sum, mul_inv_cancel_left₀ ne, ← Fintype.sum_prod_type', ← e.sum_comp]
    simp only [a.1.eq (he _)]
  · rw [← hn, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ← hq]
    exact lt_mul_of_one_lt_right Fintype.card_pos pr.one_lt

theorem trace_le (A : Module.End ℂ (J → ℂ)) (n : A.det ≠ 0) (I : Iso L (L.comap (A.restrictScalars ℤ)))
    (h : Reps L (L.comap (A.restrictScalars ℤ) ⊓ conn ι L) r) : Tr ι L r A.det := fun G a => by
  have := h.gd ι
  refine le_of_mul_le_mul_right ((h.trace_vol inf_le_right (h.at_zero a)).trans ?_) vol_pos
  obtain ⟨B, hB⟩ := (A.isUnit_iff_isUnit_det.2 n.isUnit).exists_right_inv
  choose f af e using fun a => I.etale ((par ι _).reg a)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (jac_le fun a => (af a).pull B fun l hl => show (A * B) l ∈ L by rwa [hB]) (norm_nonneg _))
  rw [← norm_mul, ← map_mul, jac_comp af, ← mul_assoc, ← map_mul, hB, map_one, one_mul, jac, funext e]; rfl

end ArtinSoluble.Z.K.ResidueDiscFormalGroup

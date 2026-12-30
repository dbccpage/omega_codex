import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Convergence
open Filter Topology Finset IsLocalRing
noncomputable section
namespace ArtinSoluble.L.Bdry
variable {α R R' S S' B : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [CommRing B] {I : Ideal R} {T : R}
  {I' : Ideal R'} {T' : R'} {x y : Bdry I T} {c m : ℕ}

theorem mem_map_iff_of_pi [IsNoetherianRing S] (j : S →+* R) (e : R ≃+ (α → S)) (he : ∀ s a i, e (j s * a) i = s * e a i)
    (J : Ideal S) (a : R) : a ∈ J.map j ↔ ∀ i, e a i ∈ J := by
  constructor
  · intro h i
    suffices ∀ b, e (a * b) i ∈ J by simpa using this 1
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact fun b => he s b i ▸ J.mul_mem_right _ hs
    | zero => simp
    | add _ _ _ _ h k => exact fun b => by simpa [add_mul] using add_mem (h b) (k b)
    | smul r a _ h => exact fun b => by rw [smul_eq_mul, mul_comm r, mul_assoc]; exact h _
  · intro h
    obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun S).1 (h i)
    rw [show a = ∑ k, j (s k) * e.symm (c · k) from e.injective (funext fun i => by
      rw [← hc, map_sum, Finset.sum_apply]; simp only [he]; simp [mul_comm])]
    exact sum_mem fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Submodule.subset_span ⟨k, rfl⟩))

theorem exists_addHom [IsNoetherianRing R] [Regular I T] (J : Ideal B) [IsAdicComplete J B] (l : ℕ → R →+ B)
    (hT : ∀ i a, l (i + 1) (T * a) = l i a) (hI : ∀ i k, ∀ a ∈ I ^ k, l i a ∈ J ^ k) : ∃ L : Bdry I T →+ B,
    (∀ a i, L (algebraMap R _ a * inv I T ^ i) = l i a) ∧ ∀ k, ∀ x ∈ ideal I T ^ k, L x ∈ J ^ k := by
  have h1 a {i j} (h : i ≤ j) : l j (T ^ (j - i) * a) = l i a := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih => rw [Nat.sub_add_comm h, pow_succ', mul_assoc, hT, ih]
  let P k (x : Bdry I T) (b : B) := ∃ a i, x - algebraMap R _ a * inv I T ^ i ∈ ideal I T ^ k ∧ l i a - b ∈ J ^ k
  have h0 {k x b} (h : P k x b) (hx : x ∈ ideal I T ^ k) : b ∈ J ^ k := by
    obtain ⟨a, i, h, h'⟩ := h
    exact (Submodule.sub_mem_iff_right _ (hI i k a (term_mem_iff.1 ((Submodule.sub_mem_iff_right _ hx).1 h)))).1 h'
  have hs {k x b x' b'} (h : P k x b) (h' : P k x' b') : P k (x - x') (b - b') := by
    obtain ⟨a, i, u, v⟩ := h; obtain ⟨a', i', u', v'⟩ := h'
    refine ⟨T ^ (max i i' - i) * a - T ^ (max i i' - i') * a', max i i', ?_, ?_⟩
    · rw [map_sub, sub_mul, term_eq _ (le_max_left _ _), term_eq _ (le_max_right _ _), sub_sub_sub_comm]; exact sub_mem u u'
    · rw [map_sub, h1 _ (le_max_left _ _), h1 _ (le_max_right _ _), sub_sub_sub_comm]; exact sub_mem v v'
  have he x : ∃ b, ∀ k, P k x b := by
    choose a i h using approx x
    refine (Iwasawa.Adic.exists_lim J (fun k => l (i k) (a k)) fun k n e => ?_).imp fun b hb k => ⟨_, _, h k, hb k⟩
    exact h0 (hs ⟨_, _, h k, by simp⟩ ⟨_, _, Ideal.pow_le_pow_right e (h n), by simp⟩) (by simp)
  choose L hL using he
  have hu {x b} (h : ∀ k, P k x b) : L x = b :=
    sub_eq_zero.1 (Iwasawa.Adic.eq_zero J fun k => h0 (hs (hL x k) (h k)) (by simp))
  exact ⟨.ofMapSub L fun x y => hu fun k => hs (hL x k) (hL y k), fun a i => hu fun k => ⟨a, i, by simp, by simp⟩,
    fun k x => h0 (hL x k)⟩

theorem eq_of_terms [IsNoetherianRing R] (J : Ideal B) [IsHausdorff J B] (F F' : Bdry I T → B)
    (h : ∀ k x y, x - y ∈ ideal I T ^ k → F x - F y ∈ J ^ k) (h' : ∀ k x y, x - y ∈ ideal I T ^ k → F' x - F' y ∈ J ^ k)
    (e : ∀ (a : R) (i : ℕ), F (algebraMap R _ a * inv I T ^ i) = F' (algebraMap R _ a * inv I T ^ i)) (x) : F x = F' x := by
  refine sub_eq_zero.1 (Iwasawa.Adic.eq_zero J fun k => ?_)
  obtain ⟨a, i, ha⟩ := approx x k
  simpa [e] using sub_mem (h _ _ _ ha) (h' _ _ _ ha)

theorem Extends.term {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'} (h : Extends F f) (hT : f T = T') (a : R) (i : ℕ) :
    F (algebraMap R _ a * inv I T ^ i) = algebraMap R' _ (f a) * inv I' T' ^ i := by
  have e := congrArg F (T_mul_inv I T)
  rw [map_mul, h.eq, hT, map_one] at e
  rw [map_mul, map_pow, h.eq, (isUnit_T I' T').mul_left_cancel (e.trans (T_mul_inv I' T').symm)]

variable [IsLocalRing S] [IsLocalRing S']

variable (I T) in
structure Coord (j : S →+* R) where
  Φ : R ≃+* PowerSeries S
  Φ_T : Φ T = .X
  Φ_j : ∀ s, Φ (j s) = .C s
  I_eq : I = (maximalIdeal S).map j

namespace Coord
variable {j : S →+* R} (K : Coord I T j) {j' : S' →+* R'}

def co (n : ℤ) : R →+ S := .mk' (fun a => if n < 0 then 0 else PowerSeries.coeff n.toNat (K.Φ a)) (by split_ifs <;> simp)

theorem co_neg {n : ℤ} (h : n < 0) (a) : K.co n a = 0 := if_pos h
theorem co_nat (n : ℕ) (a) : K.co n a = PowerSeries.coeff n (K.Φ a) := by
  simp only [co, AddMonoidHom.mk'_apply]; rw [if_neg (by omega), Int.toNat_natCast]
theorem co_T_mul (n : ℤ) (a) : K.co (n + 1) (T * a) = K.co n a := by
  simp only [co, AddMonoidHom.mk'_apply, map_mul, K.Φ_T]
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega | (congr 2; omega)

theorem co_map (K' : Coord I' T' j') (f : R →+* R') (g : S →+* S') (hT : f T = T') (hj : ∀ s, f (j s) = j' (g s)) (n a) :
    K'.co n (f a) = g (K.co n a) := by
  rcases lt_or_ge n 0 with h | h
  · simp [co_neg _ h]
  lift n to ℕ using h
  have key a : ∃ b s, a = T * b + j s := ⟨K.Φ.symm _, _, K.Φ.injective <| by
    rw [map_add, map_mul, K.Φ_T, K.Φ_j, K.Φ.apply_symm_apply]; exact PowerSeries.eq_X_mul_shift_add_const _⟩
  simp only [co_nat]
  induction n generalizing a with
  | zero => obtain ⟨b, s, rfl⟩ := key a; simp [hT, hj, Φ_T, Φ_j]
  | succ n ih => obtain ⟨b, s, rfl⟩ := key a; simp [hT, hj, Φ_T, Φ_j, ih]

variable [IsNoetherianRing S]

theorem mem_iff_nat {k : ℕ} {a : R} : a ∈ I ^ k ↔ ∀ n, PowerSeries.coeff n (K.Φ a) ∈ maximalIdeal S ^ k := by
  conv_lhs => rw [K.I_eq, ← Ideal.map_pow]
  exact mem_map_iff_of_pi j (K.Φ.toAddEquiv.trans ⟨⟨fun f n => PowerSeries.coeff n f, PowerSeries.mk,
    fun _ => by ext; simp, fun _ => by simp⟩, fun _ _ => rfl⟩) (fun s a i => show PowerSeries.coeff i (K.Φ (j s * a)) =
      s * PowerSeries.coeff i (K.Φ a) by simp [K.Φ_j]) _ a

theorem co_mem {k : ℕ} {a : R} (h : a ∈ I ^ k) (n) : K.co n a ∈ maximalIdeal S ^ k := by
  change ite _ _ _ ∈ _
  split_ifs; exacts [zero_mem _, K.mem_iff_nat.1 h _]

include K in
theorem regular : Regular I T := ⟨fun k a h => K.mem_iff_nat.2 fun n => by rw [← co_nat, ← co_T_mul]; exact K.co_mem h _⟩

theorem exists_div {k d : ℕ} {a : R} (h : ∀ n < d, PowerSeries.coeff n (K.Φ a) ∈ maximalIdeal S ^ k) :
    ∃ b, a - T ^ d * b ∈ I ^ k ∧ PowerSeries.constantCoeff (K.Φ b) = PowerSeries.coeff d (K.Φ a) := by
  refine ⟨K.Φ.symm (.mk fun n => PowerSeries.coeff (n + d) (K.Φ a)), K.mem_iff_nat.2 fun n => ?_, by simp⟩
  by_cases e : d ≤ n <;> simp [K.Φ_T, PowerSeries.coeff_X_pow_mul', e]
  exact h n (not_le.1 e)

variable [IsNoetherianRing R]

include K in
theorem exists_order (h : x ∉ ideal I T) : ∃ (k : ℤ) (u : Bdry I T), u.OrderZero ∧ x = ↑((isUnit_T I T).unit ^ k) * u := by
  classical
  obtain ⟨a, i, ha⟩ := approx_one x
  have : ∃ n, PowerSeries.coeff n (K.Φ a) ∉ maximalIdeal S ^ 1 := not_forall.1 fun k => h <|
    (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (by simpa using algebraMap_mem (T := T) (K.mem_iff_nat.2 k)))).1 ha
  obtain ⟨b, hb, e⟩ := K.exists_div fun n hn => not_not.1 (Nat.find_min this hn)
  have hn := Nat.find_spec this
  generalize Nat.find this = n at hb e hn
  have hu : IsUnit b := .of_map K.Φ _ (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa [e] using hn))
  obtain ⟨u, rfl⟩ := ((isUnit_T I T).unit ^ (n - i : ℤ)).isUnit.dvd (a := x)
  refine ⟨_, u, ⟨hu.unit, (Ideal.unit_mul_mem_iff_mem _ ((isUnit_T I T).unit ^ (n - i : ℤ)).isUnit).1 ?_⟩, rfl⟩
  have e : (↑((isUnit_T I T).unit ^ (n - i : ℤ)) : Bdry I T) = algebraMap R _ T ^ n * inv I T ^ i := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow]; rfl
  rw [pow_one] at hb
  convert add_mem ha (Ideal.mul_mem_right (inv I T ^ i) _ (Ideal.mem_map_of_mem (algebraMap R (Bdry I T)) hb)) using 1
  simp only [e, map_sub, map_mul, map_pow, IsUnit.unit_spec]; ring

variable [IsAdicComplete (maximalIdeal S) S]

theorem exists_coeff (n : ℤ) : ∃ L : Bdry I T →+ S, (∀ a (i : ℕ), L (algebraMap R _ a * inv I T ^ i) = K.co (n + i) a) ∧
    ∀ k, ∀ x ∈ ideal I T ^ k, L x ∈ maximalIdeal S ^ k :=
  have := K.regular
  exists_addHom _ (fun i => K.co (n + i)) (fun i a => by rw [Nat.cast_succ, ← add_assoc, co_T_mul]) fun _ _ _ h => K.co_mem h _

def coeff (n : ℤ) : Bdry I T →+ S := (K.exists_coeff n).choose

theorem coeff_term (n : ℤ) (a : R) (i : ℕ) : K.coeff n (algebraMap R _ a * inv I T ^ i) = K.co (n + i) a :=
  (K.exists_coeff n).choose_spec.1 a i
theorem coeff_mem {k : ℕ} (h : x ∈ ideal I T ^ k) (n) : K.coeff n x ∈ maximalIdeal S ^ k :=
  (K.exists_coeff n).choose_spec.2 k x h
theorem coeff_algebraMap (n : ℤ) (a : R) : K.coeff n (algebraMap R _ a) = K.co n a := by simpa using K.coeff_term n a 0

theorem mem_of_sub {k i n : ℕ} {a : R} (h : x - algebraMap R _ a * inv I T ^ i ∈ ideal I T ^ k)
    (hx : K.coeff (n - i) x ∈ maximalIdeal S ^ k) : PowerSeries.coeff n (K.Φ a) ∈ maximalIdeal S ^ k := by
  simpa [coeff_term, co_nat] using sub_mem hx (K.coeff_mem h (n - i))

theorem eq_zero (h : ∀ n, K.coeff n x = 0) : x = 0 := Iwasawa.Adic.eq_zero (ideal I T) fun k => by
  obtain ⟨a, i, ha⟩ := approx x k
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (algebraMap_mem
    (K.mem_iff_nat.2 fun n => K.mem_of_sub ha (by simp [h]))))).1 ha

theorem exists_eq_algebraMap (h : ∀ n < 0, K.coeff n x = 0) : ∃ a, x = algebraMap R _ a := by
  refine ⟨K.Φ.symm (.mk fun n => K.coeff n x), sub_eq_zero.1 (K.eq_zero fun n => ?_)⟩
  rw [map_sub, coeff_algebraMap]
  rcases lt_or_ge n 0 with e | e
  · simp [h n e, K.co_neg e]
  · lift n to ℕ using e; simp [co_nat]

theorem coeff_inv_pow_mul (n : ℤ) (i : ℕ) (x) : K.coeff n (inv I T ^ i * x) = K.coeff (n + i) x :=
  eq_of_terms (maximalIdeal S) (fun x => K.coeff n (inv I T ^ i * x)) (K.coeff (n + i))
    (fun k x y h => by simpa [mul_sub] using K.coeff_mem (Ideal.mul_mem_left _ (inv I T ^ i) h) n)
    (fun k x y h => by simpa using K.coeff_mem h _)
    (fun a l => by rw [mul_left_comm, ← pow_add, coeff_term, coeff_term, Nat.cast_add, add_assoc]) x

theorem coeff_map [IsNoetherianRing S'] [IsNoetherianRing R'] [IsAdicComplete (maximalIdeal S') S'] (K' : Coord I' T' j')
    {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'} (hF : Extends F f) (g : S →+* S') [IsLocalHom g] (hT : f T = T')
    (hj : ∀ s, f (j s) = j' (g s)) (n x) : K'.coeff n (F x) = g (K.coeff n x) :=
  eq_of_terms (maximalIdeal S') (fun x => K'.coeff n (F x)) (fun x => g (K.coeff n x))
    (fun k x y h => by simpa using K'.coeff_mem (hF.mem_pow h) n)
    (fun k x y h => by simpa using Iwasawa.pow_le_comap (map_maximalIdeal_le g) k (K.coeff_mem h n))
    (fun a i => by rw [hF.term hT, coeff_term, coeff_term, K.co_map K' f g hT hj]) x

theorem map_coeff_eq [IsNoetherianRing S'] (K' : Coord I' T' j') {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'}
    (hF : Extends F f) (g : S →+* S') [IsLocalHom g] (hT : f T = T') (hj : ∀ s, f (j s) = j' (g s)) {b : R'}
    (h : F x = algebraMap R' _ b) (n) : g (K.coeff n x) = K'.co n b := by
  refine sub_eq_zero.1 (Iwasawa.Adic.eq_zero (maximalIdeal S') fun k => ?_)
  have := K'.regular
  obtain ⟨a, i, ha⟩ := approx x k
  have h1 : T' ^ (i - 0) * b - f a ∈ I' ^ k := by
    rw [← term_mem_iff (T := T') (j := i), map_sub, sub_mul, term_eq b i.zero_le, ← hF.term hT, pow_zero, mul_one, ← h, ← map_sub]
    exact hF.mem_pow ha
  have h2 (i : ℕ) : K'.co (n + i) (T' ^ i * b) = K'.co n b := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, ← add_assoc, pow_succ', mul_assoc, co_T_mul, ih]
  simpa [h2, coeff_term, K.co_map K' f g hT hj] using
    sub_mem (Ideal.mem_comap.1 (Iwasawa.pow_le_comap (map_maximalIdeal_le g) k (K.coeff_mem ha n))) (K'.co_mem h1 (n + i))

theorem over_iff : Over c m x ↔ ∀ (k : ℕ) (n : ℤ), n + (c * k + m : ℕ) < 0 → K.coeff n x ∈ maximalIdeal S ^ (k + 1) := by
  have := K.regular
  refine Bdry.over_iff.trans (forall_congr' fun k => ?_)
  generalize c * k + m = d
  refine ⟨fun ⟨a, ha⟩ n hn => by simpa [coeff_term, K.co_neg hn] using K.coeff_mem ha n, fun h => ?_⟩
  obtain ⟨a, i, ha⟩ := approx x (k + 1)
  rcases le_total i d with e | e
  · exact ⟨_, (term_eq a e).symm ▸ ha⟩
  obtain ⟨b, hb, -⟩ := K.exists_div (d := i - d) fun n hn => K.mem_of_sub ha (h _ (by omega))
  have := add_mem ha ((term_mem_iff (T := T) (j := i)).2 hb)
  exact ⟨b, by rwa [map_sub, sub_mul, term_eq b e, sub_add_sub_cancel] at this⟩

theorem hasSum {C A : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] {e : R → A} {t : C}
    (h : Conv I T (c + 1) e t) (hx : Over c m x) : HasSum (fun n : ℤ => t ^ n • e (j (K.coeff n x))) (val e t x) := by
  have := K.regular
  let y (n : ℤ) := algebraMap R _ (j (K.coeff n x) * T ^ n.toNat) * inv I T ^ (-n).toNat
  have h1 l n : K.coeff l (y n) = if n = l then K.coeff n x else 0 := by
    rw [coeff_term]
    simp only [co, AddMonoidHom.mk'_apply, map_mul, map_pow, K.Φ_T, K.Φ_j, PowerSeries.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | rfl
  refine (h.tendsto (l := atTop) (x := fun s : Finset ℤ => ∑ n ∈ s, y n) (hx.mono c.le_succ le_rfl) fun i => ?_).congr fun s => ?_
  · filter_upwards [eventually_ge_atTop (Icc (-(c * (i + m) + m : ℕ) : ℤ) i)] with s hs
    rw [K.over_iff] at hx ⊢
    intro k n hn
    rw [Nat.succ_mul] at hn
    simp only [coeff_inv_pow_mul, map_sub, map_sum, h1, sum_ite_eq']
    split_ifs with e
    · simp
    have e := mt (fun h => hs (mem_Icc.2 h)) e
    refine sub_mem (zero_mem _) ?_
    rcases le_total k (i + m) with hk | hk
    · exact Ideal.pow_le_pow_right (by omega) (hx (i + m) _ (by omega))
    · exact hx k _ (by omega)
  · rw [h.val_sum s (x := y) (m := s.sup fun n => (-n).toNat) fun n hn =>
      ((over_inv_pow _).smul _).mono le_rfl (le_sup (f := fun n : ℤ => (-n).toNat) hn)]
    refine sum_congr rfl fun n _ => ?_
    obtain ⟨e, rfl⟩ := h.hom
    rw [h.val_term, mul_comm, map_mul, map_pow, h.e_T, ← map_pow, ← Algebra.smul_def, smul_smul, inv_mul_eq_div,
      ← zpow_natCast_sub_natCast₀ h.ne_zero, Int.toNat_sub_toNat_neg]

end Coord
end ArtinSoluble.L.Bdry

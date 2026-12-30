import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Finsupp Module
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem exists_valuation_eq_zpow_uniformizer {W : ValuationSubring E} {s a : E} {r : E →ₗ[k] k} (h : p2L W s r) (a0 : a ≠ 0) {n m : ℕ} (u : a * s ^ n ∈ W) (v : a⁻¹ * s ^ m ∈ W) : ∃ e : ℤ, W.valuation a = W.valuation s ^ e := by
  have s0 := h.ne
  obtain ⟨e, e1, e2⟩ := Int.exists_least_of_bdd (P := fun e : ℤ => a * s ^ e ∈ W) ⟨-m, fun z o => by_contra fun l => h.s0 (by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = -m - 1 - j := ⟨(-m - 1 - z).toNat, by omega⟩
    convert mul_mem (mul_mem o v) (pow_mem h.s1 j) using 1
    simp only [zpow_sub₀ s0, zpow_neg, zpow_natCast, zpow_one]; field_simp)⟩ ⟨n, by simpa using u⟩
  have := h.u _ fun o => absurd (e2 (e - 1) o) (by omega)
  rw [mul_assoc, ← zpow_add_one₀ s0, sub_add_cancel] at this
  rw [← W.valuation_le_one_iff] at this e1
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mul_ne_zero a0 (zpow_ne_zero _ s0))))] at this
  have := le_antisymm e1 this
  rw [map_mul, map_zpow₀] at this
  exact ⟨-e, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left this⟩
theorem mul_zpow_mem_of_le {W : ValuationSubring E} {s a : E} {r : E →ₗ[k] k} (h : p2L W s r) {n m : ℤ} (u : a * s ^ n ∈ W) (l : n ≤ m) : a * s ^ m ∈ W := by
  obtain ⟨j, rfl⟩ := Int.le.dest l
  rw [zpow_add₀ h.ne, ← mul_assoc, zpow_natCast]
  exact mul_mem u (pow_mem h.s1 j)
theorem nonneg_of_zpow_mem {W : ValuationSubring E} {s : E} {r : E →ₗ[k] k} (h : p2L W s r) {n : ℤ} (u : s ^ n ∈ W) : 0 ≤ n := by_contra fun l =>
  h.s0 (by simpa using mul_zpow_mem_of_le h (a := 1) (n := n) (m := -1) (by simpa) (by omega))
theorem finsupp_induction_add_single {Q : Type} (P : (Q →₀ ℤ) → Prop) {D : Q →₀ ℤ} (h : P D) (g : ∀ D', D ≤ D' → ∀ y, P D' → P (D' + single y 1)) {D' : Q →₀ ℤ} (l : D ≤ D') : P D' := by
  have : ∀ (n : ℕ) (A : Q →₀ ℤ), 0 ≤ A → A.degree = n → P (D + A) := fun n => by
    induction n with
    | zero =>
      intro A a e
      rwa [show A = 0 from Finsupp.ext fun y => by_contra fun o => o ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => a i).1 e y (mem_support_iff.2 o)), add_zero]
    | succ n i =>
      intro A a e
      obtain ⟨y, o⟩ := DFunLike.ne_iff.1 (show A ≠ 0 by rintro rfl; rw [map_zero] at e; omega)
      have b : 0 ≤ A - single y 1 := fun z => by
        have : 0 ≤ A z := a z
        have o : A y ≠ 0 := o
        simp only [coe_sub, Pi.sub_apply, single_apply, coe_zero, Pi.zero_apply]
        split_ifs with c
        · subst c; omega
        · omega
      simpa [add_assoc] using g _ (le_add_of_nonneg_right b) y (i _ b (by rw [map_sub, e, degree_single]; omega))
  have a := sub_nonneg.2 l
  simpa using this _ _ a (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => a i)).symm
variable {Q : Type} {W : Q → ValuationSubring E} {s : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
variable (K W) in
def principalPartsGlobal (A : Q → E) : Prop := ∃ φ ∈ K, ∀ z, φ - A z ∈ W z
variable (K) in
def riemannRochSpaceOfDivisor (hL : ∀ q, p2L (W q) (s q) (r q)) (D : Q →₀ ℤ) : Submodule k E where
  carrier := {a | a ∈ K ∧ ∀ q, a * s q ^ D q ∈ W q}
  add_mem' a b := ⟨add_mem a.1 b.1, fun q => by rw [add_mul]; exact add_mem (a.2 q) (b.2 q)⟩
  zero_mem' := ⟨zero_mem _, fun _ => by simp⟩
  smul_mem' c _ a := ⟨K.smul_mem a.1, fun q => by rw [smul_mul_assoc]; exact (hL q).sm c (a.2 q)⟩
variable (hL : ∀ q, p2L (W q) (s q) (r q)) {D D' A : Q →₀ ℤ} {a : E}
theorem riemannRochSpace_mono₂ (l : D ≤ D') : riemannRochSpaceOfDivisor K hL D ≤ riemannRochSpaceOfDivisor K hL D' := fun _ m => ⟨m.1, fun q => mul_zpow_mem_of_le (hL q) (m.2 q) (l q)⟩
include hL in
theorem principalPartsGlobal_smul {B : Q → E} (h : principalPartsGlobal W K B) (c : k) : principalPartsGlobal W K (c • B) :=
  let ⟨φ, m, e⟩ := h
  ⟨c • φ, K.smul_mem m, fun z => by rw [Pi.smul_apply, ← smul_sub]; exact (hL z).sm c (e z)⟩
theorem finrank_riemannRochSpace_add_degree_le (l : D ≤ D') (f : Module.Finite k (riemannRochSpaceOfDivisor K hL D)) : Module.Finite k (riemannRochSpaceOfDivisor K hL D') ∧ finrank k (riemannRochSpaceOfDivisor K hL D') + D.degree ≤ finrank k (riemannRochSpaceOfDivisor K hL D) + D'.degree := by
  refine finsupp_induction_add_single (fun D' => Module.Finite k (riemannRochSpaceOfDivisor K hL D') ∧ finrank k (riemannRochSpaceOfDivisor K hL D') + D.degree ≤ finrank k (riemannRochSpaceOfDivisor K hL D) + D'.degree) ⟨f, le_rfl⟩ (fun D' _ y ⟨f, i⟩ => ?_) l
  have z : ∀ a ∈ riemannRochSpaceOfDivisor K hL (D' + single y 1), r y (a * s y ^ D' y) = 0 → a ∈ riemannRochSpaceOfDivisor K hL D' := fun a m o => ⟨m.1, fun q => by
    have := m.2 q
    by_cases c : y = q
    · subst c
      simpa [o] using (hL y).step (b := a * s y ^ D' y) (by simpa [zpow_add_one₀ (hL y).ne, mul_assoc] using this)
    · simpa [c] using this⟩
  obtain ⟨b, e⟩ : ∃ b, riemannRochSpaceOfDivisor K hL (D' + single y 1) ≤ riemannRochSpaceOfDivisor K hL D' ⊔ Submodule.span k {b} := by
    by_cases c : ∀ a ∈ riemannRochSpaceOfDivisor K hL (D' + single y 1), r y (a * s y ^ D' y) = 0
    · exact ⟨0, fun a m => Submodule.mem_sup_left (z a m (c a m))⟩
    push Not at c
    obtain ⟨b, m, o⟩ := c
    refine ⟨b, fun a n => ?_⟩
    rw [← sub_add_cancel a ((r y (a * s y ^ D' y) / r y (b * s y ^ D' y)) • b)]
    exact Submodule.add_mem_sup (z _ (sub_mem n (Submodule.smul_mem _ _ m)) (by rw [sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ o, sub_self]))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))
  refine ⟨Submodule.finiteDimensional_of_le e, ?_⟩
  have u := (Submodule.finrank_mono e).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have v : finrank k (Submodule.span k {b}) ≤ 1 := by simpa using finrank_span_le_card (R := k) ({b} : Set E)
  rw [map_add, degree_single]
  omega
theorem mul_mem_riemannRochSpace_iff₂ (m : a ∈ K) (a0 : a ≠ 0) (e : ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) (b : E) : a * b ∈ riemannRochSpaceOfDivisor K hL D ↔ b ∈ riemannRochSpaceOfDivisor K hL (D + A) := by
  refine and_congr ⟨fun o => by simpa [a0] using mul_mem (inv_mem m) o, mul_mem m⟩ (forall_congr' fun q => ?_)
  rw [← (W q).valuation_le_one_iff, ← (W q).valuation_le_one_iff, Finsupp.add_apply, zpow_add₀ (hL q).ne]
  simp only [map_mul, e, map_zpow₀]
  rw [mul_rotate, mul_assoc]
theorem finrank_riemannRochSpace_add_principal (m : a ∈ K) (a0 : a ≠ 0) (e : ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) : finrank k (riemannRochSpaceOfDivisor K hL D) = finrank k (riemannRochSpaceOfDivisor K hL (D + A)) := by
  rw [show riemannRochSpaceOfDivisor K hL (D + A) = (riemannRochSpaceOfDivisor K hL D).comap ((Units.mk0 a a0).mulLeftLinearEquiv k E).toLinearMap from Submodule.ext fun b => (mul_mem_riemannRochSpace_iff₂ hL m a0 e b).symm,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
include hL in
theorem principalPartsGlobal_of_residue_sum [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra.EssFiniteType k K] (td : Algebra.trdeg k K = 1) (sK : ∀ q, s q ∈ K) {d : Derivation k E E} {x t : E} (xK : x ∈ K) (dx : d x = 1)
    (dK : ∀ a ∈ K, d a ∈ K) (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c) (tK : t ∈ K) (t0 : t ≠ 0) (tW : ∀ q, t / d (s q) ∈ W q)
    (pq : ∀ y z, ∀ a ∈ K, ∀ b ∈ K, ∃ c c' : k, (c ≠ 0 ∨ c' ≠ 0) ∧ principalPartsGlobal W K (c • (Pi.single y a : Q → E) + c' • (Pi.single z b : Q → E))) :
    (∀ a ∈ K, {q | a ∉ W q}.Finite) ∧ (∀ y, ¬ principalPartsGlobal W K (Pi.single y (s y)⁻¹)) ∧ (∀ y z (j : ℕ), ∃ c : k, principalPartsGlobal W K (Pi.single z ((s z)⁻¹ ^ (j + 1)) + c • (Pi.single y (s y)⁻¹ : Q → E))) ∧
      ∀ q, (s q)⁻¹ * (t / d (s q)) ∉ W q := by
  obtain ⟨f1, f2⟩ := exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := E) K td
  have f3 := fun q a (m : a ∈ K) => f2 (W q) ⟨_, sK q⟩ _ (hL q) ⟨a, m⟩
  have d0 : ∀ q, d (s q) ≠ 0 := fun q z => by
    obtain ⟨b, e⟩ := (f3 q _ xK).2
    have := congrArg d e
    rw [p2L.der] at this
    exact one_ne_zero (dx.symm.trans (this.trans (mul_eq_zero_of_right _ z)))
  have hD : ∀ q, ∀ a ∈ K, a ∈ W q → d a / d (s q) ∈ W q := fun q a u v => (hL q).reg d v (f3 q a u).2
  have hb : ∀ q, ∀ a ∈ K, ∃ n, a * s q ^ n ∈ W q := fun q a u => (f3 q a u).1
  have sj := fun q (j : ℕ) => pow_mem (inv_mem (sK q)) (j + 1)
  have pr : ∀ y, ∀ a ∈ K, ¬ principalPartsGlobal W K (Pi.single y a) → ∀ z (j : ℕ), ∃ c : k, principalPartsGlobal W K (Pi.single z ((s z)⁻¹ ^ (j + 1)) + c • (Pi.single y a : Q → E)) := fun y a m n z j => by
    obtain ⟨c, c', o, g⟩ := pq z y _ (sj z j) a m
    have c0 : c ≠ 0 := fun e => n (by simpa [e, o.resolve_left (not_not.2 e)] using principalPartsGlobal_smul hL g c'⁻¹)
    exact ⟨c⁻¹ * c', by simpa only [smul_add, inv_smul_smul₀ c0, mul_smul] using principalPartsGlobal_smul hL g c⁻¹⟩
  have hR : ∀ q, ∃ N, ∀ j, ∃ ρ ∈ K, (ρ - (s q)⁻¹ ^ (j + 1)) * s q ^ N ∈ W q ∧ ∀ q' ≠ q, ρ ∈ W q' := fun q => by
    by_cases c : ∀ a ∈ K, principalPartsGlobal W K (Pi.single q a)
    · exact ⟨0, fun j => (c _ (sj q j)).imp fun ρ o => ⟨o.1, by simpa using o.2 q, fun q' n => by simpa [n] using o.2 q'⟩⟩
    push Not at c
    obtain ⟨a, m, n⟩ := c
    obtain ⟨N, e⟩ := hb q a m
    refine ⟨N, fun j => ?_⟩
    obtain ⟨c, ρ, u, o⟩ := pr q a m n q j
    refine ⟨ρ, u, ?_, fun q' n => by simpa [n] using o q'⟩
    convert add_mem (mul_mem (o q) (pow_mem (hL q).s1 N)) ((hL q).sm c e) using 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, ← smul_mul_assoc]; ring
  have fi : ∀ a ∈ K, {q | a ∉ W q}.Finite := fun a u => ((f1 ⟨a, u⟩).preimage (f := fun q => (W q).comap (algebraMap K E)) fun q _ q' _ e => by
      by_contra o
      obtain ⟨N, hN⟩ := hR q
      obtain ⟨ρ, r0, r1, r2⟩ := hN N
      have : ρ ∈ W q := (SetLike.ext_iff.1 e ⟨ρ, r0⟩).2 (r2 q' (Ne.symm o))
      apply (hL q).s0
      convert sub_mem (mul_mem this (pow_mem (hL q).s1 N)) r1 using 1
      rw [sub_mul, sub_sub_cancel, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (hL q).ne, one_pow, mul_one]).subset fun q o => ⟨(hL q).c, o⟩
  have RS : ∀ q, ∀ u ∈ K, (∀ z ≠ q, u ∈ W z) → r q (u * (t / d (s q))) = 0 := fun q u o w => by
    have := p2_sum hL sK d0 hD hb hc hR ({q} ∪ ((fi _ (mul_mem o tK)).union (fi _ xK)).toFinset) (mul_mem o tK) xK fun q y => by simp at y; exact y.2
    simp only [dx, mul_one, mul_div_assoc] at this
    rwa [Finset.sum_eq_single_of_mem q (by simp) fun z _ n => (hL z).r0 _ (mul_mem (w z n) (tW z))] at this
  have inj : ∀ q φ, φ - (s q)⁻¹ ∈ W q → ¬ ∀ n, r q (φ ^ (n + 1) * (t / d (s q))) = 0 := fun q φ y z => by
    obtain ⟨N, e⟩ := hb q _ (inv_mem (div_mem tK (dK _ (sK q))))
    exact div_ne_zero t0 (d0 q) ((hL q).inj y (tW q) e z)
  have ng : ∀ y, ¬ principalPartsGlobal W K (Pi.single y (s y)⁻¹) := fun y ⟨φ, m, e⟩ =>
    inj y φ (by simpa using e y) fun n => RS y _ (pow_mem m _) fun z o => pow_mem (by simpa [o] using e z) _
  have pp := fun y => pr y _ (inv_mem (sK y)) (ng y)
  refine ⟨fi, ng, pp, fun q o => inj q (s q)⁻¹ (by simp) fun n => ?_⟩
  obtain ⟨c, φ, m, e⟩ := pp q q n
  rw [← RS q φ m fun z o => by simpa [o] using e z, eq_comm, ← sub_eq_zero, ← map_sub]
  refine (hL q).r0 _ ?_
  convert add_mem (mul_mem (e q) (tW q)) ((hL q).sm c o) using 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, ← smul_mul_assoc]; ring
variable (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c) (ng : ∀ y, ¬ principalPartsGlobal W K (Pi.single y (s y)⁻¹))
include hc ng
theorem riemannRochSpace_single_eq_span_one (y : Q) : riemannRochSpaceOfDivisor K hL (single y 1) = Submodule.span k {1} := by
  refine le_antisymm (fun a m => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (riemannRochSpace_mono₂ hL (D := 0) (single_nonneg.2 zero_le_one) ⟨one_mem _, by simp⟩))
  have u : ∀ z, a - (r y a • Pi.single y (s y)⁻¹ : Q → E) z ∈ W z := fun z => by
    have := m.2 z
    by_cases c : y = z
    · subst c
      simpa using (hL y).step (b := a) (by simpa using this)
    · simpa [c, Ne.symm c] using this
  have o : r y a = 0 := by_contra fun o => ng y (by simpa [o] using principalPartsGlobal_smul hL ⟨a, m.1, u⟩ (r y a)⁻¹)
  obtain ⟨c, rfl⟩ := hc a m.1 (by simpa [o] using u)
  exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
theorem finite_riemannRochSpace (y : Q) (D : Q →₀ ℤ) : Module.Finite k (riemannRochSpaceOfDivisor K hL D) :=
  have := (finrank_riemannRochSpace_add_degree_le (K := K) hL (le_sup_right : _ ≤ D ⊔ single y 1) (by rw [riemannRochSpace_single_eq_span_one hL hc ng y]; infer_instance)).1
  Submodule.finiteDimensional_of_le (riemannRochSpace_mono₂ hL (le_sup_left : _ ≤ D ⊔ single y 1))
variable (pp : ∀ y z (j : ℕ), ∃ c : k, principalPartsGlobal W K (Pi.single z ((s z)⁻¹ ^ (j + 1)) + c • (Pi.single y (s y)⁻¹ : Q → E)))
include pp
theorem finrank_riemannRochSpace_of_single_le {y : Q} (l : single y 1 ≤ D) : finrank k (riemannRochSpaceOfDivisor K hL D) = D.degree := by
  have o : finrank k (riemannRochSpaceOfDivisor K hL (single y 1)) = 1 := by rw [riemannRochSpace_single_eq_span_one hL hc ng, finrank_span_singleton one_ne_zero]
  have u := (finrank_riemannRochSpace_add_degree_le hL l (finite_riemannRochSpace hL hc ng y _)).2
  rw [o, degree_single] at u
  refine le_antisymm (by omega) (finsupp_induction_add_single (fun D => D.degree ≤ finrank k (riemannRochSpaceOfDivisor K hL D)) (by simp [o]) (fun D l z i => ?_) l)
  have n : ∀ q, 0 ≤ D q := fun q => ((single_nonneg.2 zero_le_one).trans l) q
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (n z)
  obtain ⟨c, φ, m, e⟩ := pp y z j
  have w : ∀ q, (φ - (Pi.single z ((s z)⁻¹ ^ (j + 1)) : Q → E) q) * s q ^ D q ∈ W q := fun q => by
    have a : (Pi.single y (s y)⁻¹ : Q → E) q * s q ^ D q ∈ W q := by
      by_cases c : q = y
      · subst c
        exact mul_zpow_mem_of_le (hL q) (n := 1) (by simp [(hL q).ne]) (by simpa using l q)
      · simp [c]
    convert add_mem (mul_zpow_mem_of_le (hL q) (n := 0) (by rw [zpow_zero, mul_one]; exact e q) (n q)) ((hL q).sm c a) using 1
    rw [Pi.add_apply, Pi.smul_apply, ← smul_mul_assoc]; ring
  have s0 := (hL z).ne
  have := finite_riemannRochSpace hL hc ng y (D + single z 1)
  have := Submodule.finrank_lt_finrank_of_lt ((riemannRochSpace_mono₂ (K := K) hL (le_add_of_nonneg_right (single_nonneg.2 zero_le_one) : D ≤ D + single z 1)).lt_of_ne fun o => (hL z).s0 (by
    have : φ ∈ riemannRochSpaceOfDivisor K hL D := o.ge ⟨m, fun q => by
      by_cases c : z = q
      · subst c
        convert add_mem (mul_mem (w z) (hL z).s1) (one_mem _) using 1
        simp only [Finsupp.add_apply, single_eq_same, Pi.single_eq_same, zpow_add_one₀ s0, hj, zpow_natCast, inv_pow]; field_simp; ring
      · simpa [c, Ne.symm c] using w q⟩
    convert sub_mem (this.2 z) (w z) using 1
    simp only [Pi.single_eq_same, hj, zpow_natCast, inv_pow]; field_simp; ring))
  rw [map_add, degree_single]
  omega
include hL in
theorem degree_principal_divisor_eq_zero (m : a ∈ K) (a0 : a ≠ 0) (e : ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) : A.degree = 0 := by_contra fun n => by
  obtain ⟨y, -⟩ := DFunLike.ne_iff.1 (show A ≠ 0 by rintro rfl; exact n (map_zero _))
  have u := finrank_riemannRochSpace_of_single_le hL hc ng pp (le_sup_left : _ ≤ single y 1 ⊔ (single y 1 - A))
  rw [finrank_riemannRochSpace_add_principal hL m a0 e, finrank_riemannRochSpace_of_single_le hL hc ng pp (sub_le_iff_le_add.1 le_sup_right), map_add] at u
  omega
theorem finrank_riemannRochSpace_of_degree_pos (dv : ∀ a ∈ K, a ≠ 0 → ∃ A : Q →₀ ℤ, ∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) (l : 0 < D.degree) : finrank k (riemannRochSpaceOfDivisor K hL D) = D.degree := by
  obtain ⟨y, -⟩ := DFunLike.ne_iff.1 (show D ≠ 0 by rintro rfl; simp at l)
  have u := (finrank_riemannRochSpace_add_degree_le hL (le_sup_left : _ ≤ D ⊔ single y 1) (finite_riemannRochSpace hL hc ng y _)).2
  rw [finrank_riemannRochSpace_of_single_le hL hc ng pp le_sup_right] at u
  obtain ⟨a, m, a0⟩ := (riemannRochSpaceOfDivisor K hL D).ne_bot_iff.1 fun o => by rw [o, finrank_bot] at u; omega
  obtain ⟨A, e⟩ := dv a m.1 a0
  have d : (D + A).degree = D.degree := by rw [map_add, degree_principal_divisor_eq_zero hL hc ng pp m.1 a0 e, add_zero]
  have n : ∀ q, 0 ≤ (D + A) q := fun q => nonneg_of_zpow_mem (hL q) (by simpa using ((mul_mem_riemannRochSpace_iff₂ hL m.1 a0 e 1).1 (by rwa [mul_one])).2 q)
  obtain ⟨z, o⟩ := DFunLike.ne_iff.1 (show D + A ≠ 0 from fun o => by rw [o, map_zero] at d; omega)
  rw [finrank_riemannRochSpace_add_principal hL m.1 a0 e, finrank_riemannRochSpace_of_single_le hL hc ng pp (y := z) fun q => ?_, d]
  have := n q
  have o : (D + A) z ≠ 0 := o
  rw [single_apply]
  split_ifs with c
  · subst c; omega
  · exact this
end ProPGrothendieck.CurveTowers.A.H

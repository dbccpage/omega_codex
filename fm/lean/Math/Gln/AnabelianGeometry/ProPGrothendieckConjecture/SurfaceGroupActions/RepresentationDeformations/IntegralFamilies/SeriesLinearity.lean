import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
section
variable {σ C : Type} [Field C]
theorem mk_kill (i : σ) (φ : MvPowerSeries σ C) : X i ∣ φ ↔ killCompl (Function.Embedding.subtype (· ≠ i)) φ = 0 := by
  refine ⟨fun ⟨a, e⟩ => by rw [e, map_mul, killCompl_X_eq_zero (by simp), zero_mul], fun h => X_dvd_iff.2 fun m o => ?_⟩
  obtain ⟨x, rfl⟩ := (Finsupp.mem_range_embDomain_iff (Function.Embedding.subtype (· ≠ i)) m).2 fun j u => ⟨⟨j, fun e => Finsupp.mem_support_iff.1 u (e ▸ o)⟩, rfl⟩
  rw [← coeff_killCompl, h, map_zero]
theorem mk_ne (i : σ) : (X i : MvPowerSeries σ C) ≠ 0 := fun e => by simpa using congrArg (coeff (Finsupp.single i 1)) e
theorem mk_prime (i : σ) : Prime (X i : MvPowerSeries σ C) :=
  ⟨mk_ne i, fun u => by simpa using u.map constantCoeff, fun a b => by simp only [mk_kill, map_mul, mul_eq_zero, imp_self]⟩
theorem not_X_dvd_X_of_ne {i j : σ} (h : j ≠ i) : ¬ (X i : MvPowerSeries σ C) ∣ X j := fun d => mk_ne _ ((killCompl_X (e := .subtype (· ≠ i)) ⟨j, h⟩).symm.trans ((mk_kill i _).1 d))
theorem exists_X_dvd_sub_X_mul {a b c : σ} (h : b ≠ a) (h' : c ≠ a) (n : b ≠ c) {A B : MvPowerSeries σ C} (d : X a ∣ X b * A - X c * B) : ∃ u, X a ∣ A - X c * u := by
  have e := fun j => killCompl_X (R := C) (e := .subtype (· ≠ a)) j
  rw [mk_kill, map_sub, map_mul, map_mul, show killCompl _ (X b) = _ from e ⟨b, h⟩, show killCompl _ (X c) = _ from e ⟨c, h'⟩, sub_eq_zero] at d
  obtain ⟨u, w⟩ := ((mk_prime _).2.2 _ _ ⟨_, d⟩).resolve_left (not_X_dvd_X_of_ne fun o => n (congrArg Subtype.val o))
  exact ⟨rename (Function.Embedding.subtype (· ≠ a)) u, by rw [mk_kill, map_sub, map_mul, killCompl_rename_app, show killCompl _ (X c) = _ from e ⟨c, h'⟩, w, sub_self]⟩
end
theorem exists_eq_mul_of_prime_not_dvd {R : Type} [CommRing R] [NoZeroDivisors R] {s m A B x y : R} (s0 : s ≠ 0) (a : s * A = m * x) (b : s * B = m * y) (u : Prime x) (v : ¬ x ∣ y) : ∃ t, m = s * t := by
  have := NoZeroDivisors.to_isCancelMulZero R
  obtain ⟨t, rfl⟩ := (u.2.2 A y ⟨B, mul_left_cancel₀ s0 (by linear_combination y * a - x * b)⟩).resolve_right v
  exact ⟨t, mul_right_cancel₀ u.1 (by linear_combination -a)⟩
theorem mk_four {g : ℕ} (h : 2 ≤ g) (i j k : Fin g ⊕ Fin g) : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
  obtain ⟨m, -, o⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, k}) (t := Finset.univ) (Finset.card_le_three.trans_lt (by simp; omega))
  exact ⟨m, by simpa using o⟩
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
theorem exists_mul_self_eq_one_eq_X_swap_mul (i : Fin g ⊕ Fin g) : ∃ e : PS p _, e * e = 1 ∧ fx p i = X i.swap * e := by
  rcases i with i | i
  exacts [⟨-1, by simp, by simp [fx]⟩, ⟨1, by simp, by simp [fx]⟩]
theorem mk_as (i : Fin g ⊕ Fin g) : Associated (X i.swap) (fx p i) := let ⟨e, a, b⟩ := exists_mul_self_eq_one_eq_X_swap_mul (p := p) i; ⟨⟨e, e, a, a⟩, b.symm⟩
theorem mk_fp (i : Fin g ⊕ Fin g) : Prime (fx p i) := (mk_as i).prime (mk_prime _)
theorem mk_fn {i j : Fin g ⊕ Fin g} (h : j ≠ i) : ¬ fx p i ∣ fx p j := fun d =>
  not_X_dvd_X_of_ne (Sum.swap_leftInverse.injective.ne h) ((mk_as i).dvd.trans (d.trans (mk_as j).dvd'))
theorem koszul_exact_at_index (h : 2 ≤ g) (o : Fin g ⊕ Fin g) (β : Fin g ⊕ Fin g → PS p (Fin g ⊕ Fin g)) (d : ∀ j k, j ≠ o → k ≠ o → j ≠ k → fx p o ∣ fx p j * β k - fx p k * β j) :
    ∃ w : _ → PS p _, ∀ j ≠ o, β j = w o * fx p j - w j * fx p o := by
  classical
  obtain ⟨k, k1, -⟩ := mk_four h o o o
  obtain ⟨j, j1, j2, -⟩ := mk_four h o k k
  obtain ⟨e, e1, e2⟩ := exists_mul_self_eq_one_eq_X_swap_mul (p := p) j
  obtain ⟨f, f1, f2⟩ := exists_mul_self_eq_one_eq_X_swap_mul (p := p) k
  have s := @Sum.swap_leftInverse.injective.ne (Fin g ⊕ Fin g) _ _
  obtain ⟨u, w⟩ := exists_X_dvd_sub_X_mul (s j1) (s k1) (s j2) (A := β k) (B := f * e * β j) (by
    convert ((mk_as o).dvd.trans (d j k j1 k1 j2)).mul_left e using 1
    rw [e2, f2]; linear_combination -(X j.swap * β k) * e1)
  replace w : fx p o ∣ β k - fx p k * (f * u) := by convert (mk_as o).dvd'.trans w using 2; rw [f2]; linear_combination X k.swap * u * f1
  choose! t ht using fun i (n : i ≠ o) => show fx p o ∣ β i - fx p i * (f * u) from (em (i = k)).elim (· ▸ w) fun m =>
    ((mk_fp o).2.2 (fx p k) _ (by convert (w.mul_left (fx p i)).sub (d i k n k1 m) using 1; ring)).resolve_left (mk_fn k1)
  exact ⟨fun i => if i = o then f * u else -t i, fun i n => by simp only [if_pos, if_neg n]; linear_combination ht i n⟩
variable {V σ : Type} (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p])
def mkL : (V → PS p σ) →ₗ[PS p σ] V → PS p σ where
  toFun := cf T
  map_add' a b := funext fun v => funext fun I => congrFun (T.map_add (a · I) (b · I)) v
  map_smul' r a := funext fun v => funext fun I => by
    classical
    show T (fun y => coeff I (r * a y)) v = coeff I (r * cf T a v)
    simp only [coeff_mul]
    rw [show (fun y => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, coeff x.1 r * coeff x.2 (a y)) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, coeff x.1 r • fun y => a y x.2 from
      funext fun y => by rw [Finset.sum_apply]; rfl, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul]; rfl
theorem mk_0 (v : V) : cf T (fun _ => (0 : PS p σ)) v = 0 := congrFun (mkL T).map_zero v
variable [Group V] [TopologicalSpace V]
omit [Group V] in
theorem mk_cm {a : V → PS p σ} (h : ∀ I, Continuous fun v => a v I) {b : V → PS p σ} (h' : ∀ I, Continuous fun v => b v I) (I) : Continuous fun v => (a v * b v) I := by
  classical
  show Continuous fun v => coeff I (a v * b v)
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun x _ => (h _).mul (h' _)
theorem mk_dense [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (D : Subgroup V)
    (c : IsClosed (D : Set V)) (m : ∀ i, Sum.elim a b i ∈ D) (y) : y ∈ D :=
  ProSigmaSurfaceGroups.mem_of_isClosed_of_surface_generators_mem (P := {p}) ⟨h.1, h.2.1, fun G _ _ c => h.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩
    (fun U _ u v => let ⟨_, e⟩ := hP U.toSubgroup U.isOpen U.isNormal'; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))) D c
    (fun i => m (.inl i)) (fun i => m (.inr i)) y
theorem mk_zero [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (ch : V →* PS p σ) {c : V → PS p σ}
    (e : ∀ x y, c (x * y) = c x + ch x * c y) (k : ∀ I, Continuous fun v => c v I) (m : ∀ i, c (Sum.elim a b i) = 0) : c = 0 := by
  have o : c 1 = 0 := by simpa using e 1 1
  exact funext (mk_dense hP h ⟨⟨⟨{v | c v = 0}, fun {x y} u v => (e x y).trans (by rw [u, v]; simp)⟩, o⟩, fun {x} u => by
    have := e x⁻¹ x
    rwa [inv_mul_cancel, o, show c x = 0 from u, mul_zero, add_zero, eq_comm] at this⟩ (by
      convert isClosed_iInter fun I => isClosed_eq (k I) (continuous_const (y := 0))
      exact Set.ext fun v => ⟨fun e => Set.mem_iInter.2 (congrFun e), fun e => funext fun I => (Set.mem_iInter.1 e I :)⟩) m)
theorem mk_two [Finite σ] (h : IsInnerOnFamilies T) (ch : V →* PS p σ) (h1 : ∀ I, (Continuous fun v => ch v I) ∧ ∀ v, ‖ch v I‖ ≤ 1 ∧ ch v 0 = 1) {y} (n : ch y ≠ 1) {c : V → PS p σ}
    (e : ∀ x y, c (x * y) = c x + ch x * c y) (h2 : ∀ I, (Continuous fun v => c v I) ∧ ∀ v, ‖c v I‖ ≤ 1 ∧ c v 0 = 0) :
    cf T ch = 0 ∧ ∃ s l m : PS p σ, s ≠ 0 ∧ ∀ v, s * cf T c v = l * c v + m * (ch v - 1) := by
  have o : c 1 = 0 := by simpa using e 1 1
  obtain ⟨ρ, r⟩ : ∃ ρ : V →* Matrix (Fin 2) (Fin 2) (PS p σ), ∀ v, ρ v = !![ch v, c v; 0, 1] :=
    ⟨⟨⟨fun v => !![ch v, c v; 0, 1], by rw [map_one, o, one_fin_two]⟩, fun x y => by simp [e, add_comm]⟩, fun _ => rfl⟩
  obtain ⟨s, Z, s0, w⟩ := h σ (Fin 2) ρ fun k l I => by
    have := (h1 I).2 1
    rw [map_one] at this
    simp only [r, one_fin_two]
    fin_cases k <;> fin_cases l
    exacts [⟨(h1 I).1, fun q => ⟨((h1 I).2 q).1, sub_eq_zero.2 (((h1 I).2 q).2.trans this.2.symm)⟩⟩, ⟨(h2 I).1, fun q => ⟨((h2 I).2 q).1, sub_eq_zero.2 ((h2 I).2 q).2⟩⟩,
      ⟨continuous_const, fun _ => ⟨norm_zero.trans_le zero_le_one, sub_self _⟩⟩, ⟨continuous_const, fun _ => ⟨this.1, sub_self _⟩⟩]
  simp only [Fin.forall_fin_two, r, Matrix.sub_apply, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mk_0] at w
  have z : Z 1 0 = 0 := (mul_eq_zero.1 (by linear_combination -(w y).2.1)).resolve_right (sub_ne_zero.2 n)
  exact ⟨funext fun v => (mul_eq_zero.1 (by linear_combination (w v).1.1 - c v * z)).resolve_left s0, s, Z 0 0 - Z 1 1, -Z 0 1, s0,
    fun v => by linear_combination (w v).1.2⟩
omit [Group V] [TopologicalSpace V] in
theorem mk_alg (g2 : 2 ≤ g) (o : Fin g ⊕ Fin g) {z : Fin g ⊕ Fin g → V} {d : V → PS p _} {c N : Fin g ⊕ Fin g → Fin g ⊕ Fin g → V → PS p _} (u1 : ∀ i, d (z i) = X i)
    (u3 : ∀ i j k, c i j (z k) = (if k = i then fx p j else 0) - if k = j then fx p i else 0) (t : ∀ i j, ∃ s l m : PS p _, s ≠ 0 ∧ ∀ v, s * N i j v = l * c i j v + m * d v)
    (r : ∀ j k v, fx p o * c j k v = fx p j * c o k v - fx p k * c o j v) (q : ∀ j k v, fx p o * N j k v = fx p j * N o k v - fx p k * N o j v) :
    ∃ (s : PS p _) (w : Fin g ⊕ Fin g → PS p _), ∀ i j v, N i j v = s * c i j v + d v * (w i * fx p j - w j * fx p i) := by
  have := NoZeroDivisors.to_isCancelMulZero (PS p (Fin g ⊕ Fin g))
  have h : ∀ i j, i ≠ j → ∃ s β : PS p _, ∀ v, N i j v = s * c i j v + d v * β := fun i j n => by
    obtain ⟨s, l, m, s0, w⟩ := t i j
    obtain ⟨k, k1, k2, -⟩ := mk_four g2 i j j
    obtain ⟨r, r1, r2, r3⟩ := mk_four g2 i j k
    obtain ⟨β, rfl⟩ := exists_eq_mul_of_prime_not_dvd (m := m) s0 ((w (z k)).trans (by rw [u1, u3, if_neg k1, if_neg k2, sub_self, mul_zero, zero_add]))
      ((w (z r)).trans (by rw [u1, u3, if_neg r1, if_neg r2, sub_self, mul_zero, zero_add])) (mk_prime k) (not_X_dvd_X_of_ne r3)
    obtain ⟨l, rfl⟩ := exists_eq_mul_of_prime_not_dvd (m := l) (A := N i j (z i) - β * X i) (B := β * X j - N i j (z j)) s0
      (by rw [mul_sub, w, u1, u3, if_pos rfl, if_neg n]; ring) (by rw [mul_sub, w, u1, u3, if_neg n.symm, if_pos rfl]; ring) (mk_fp j) (mk_fn n)
    exact ⟨l, β, fun v => mul_left_cancel₀ s0 (by rw [w]; ring)⟩
  choose! s β h using h
  have e : ∀ j k, j ≠ o → k ≠ o → j ≠ k → fx p j * β o k - fx p k * β o j = fx p o * β j k ∧ s o k = s o j := fun j k x y n => by
    obtain ⟨m, m1, m2, m3⟩ := mk_four g2 o j k
    have e1 := q j k (z m)
    have e2 := q j k (z o)
    simp only [h _ _ n, h _ _ x.symm, h _ _ y.symm, u1, u3, if_neg m1, if_neg m2, if_neg m3, if_neg x.symm, if_neg y.symm, if_pos] at e1 e2
    have e3 : fx p j * β o k - fx p k * β o j = fx p o * β j k := mul_left_cancel₀ (mk_ne m) (by linear_combination -e1)
    exact ⟨e3, mul_left_cancel₀ (mul_ne_zero (mk_fp j).1 (mk_fp k).1) (by linear_combination -e2 - X o * e3)⟩
  obtain ⟨w, hw⟩ := koszul_exact_at_index g2 o (β o) fun j k x y z => ⟨_, (e j k x y z).1⟩
  obtain ⟨k, k1, -⟩ := mk_four g2 o o o
  have f : ∀ j v, N o j v = s o k * c o j v + d v * (w o * fx p j - w j * fx p o) := fun j v => by
    obtain rfl | n := eq_or_ne j o
    · exact mul_left_cancel₀ (mk_fp j).1 (by linear_combination q j j v - s j k * r j j v)
    · rw [h _ _ n.symm, hw j n, show s o j = s o k from (eq_or_ne j k).elim (· ▸ rfl) fun z => (e j k n k1 z).2.symm]
  exact ⟨s o k, w, fun i j v => mul_left_cancel₀ (mk_fp o).1 (by rw [q, f j, f i]; linear_combination -(s o k) * r i j v)⟩
theorem mk_rel [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch c} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch c)
    (o j k) : fx p o • c j k = fx p j • c o k - fx p k • c o j := by
  have k1 := fun r i j => mk_cm (a := fun _ => r) (fun _ => continuous_const) fun I => ((u.2.2 i j).2.1 I).1
  refine funext fun v => sub_eq_zero.1 (congrFun (mk_zero hP sf ch (c := fun v => fx p o * c j k v - (fx p j * c o k v - fx p k * c o j v)) (fun x y => ?_)
    (fun I => (k1 _ j k I).sub ((k1 _ o k I).sub (k1 _ o j I))) fun i => ?_) v)
  · simp only [(u.2.2 _ _).1]; ring
  · simp only [(u.2.2 _ _).2.2]; split_ifs <;> ring
theorem s1 : S1 := by
  intro p _ V _ _ _ _ _ _ g a b hP sf ch c T u iv
  let o : Fin g ⊕ Fin g := .inl ⟨0, by have := sf.1; omega⟩
  have t := fun i j => mk_two T iv ch u.2.1 (y := Sum.elim a b o) (by rw [u.1]; simpa using mk_ne o) (u.2.2 i j).1 (u.2.2 i j).2.1
  refine ⟨(t o o).1, mk_alg sf.1 o (d := fun v => ch v - 1) (N := fun i j => cf T (c i j)) (fun i => by rw [u.1, add_sub_cancel_left]) (fun i j => (u.2.2 i j).2.2)
    (fun i j => (t i j).2) (fun j k => congrFun (mk_rel hP sf u o j k)) fun j k v => ?_⟩
  have := congrArg (mkL T) (mk_rel hP sf u o j k)
  rw [map_sub, map_smul, map_smul, map_smul] at this
  exact congrFun this v
end ProPGrothendieck.SurfaceGroupOuterActions.M

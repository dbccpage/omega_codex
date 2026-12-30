import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.CircleDiscRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
namespace ArtinSoluble.L.Blk.BlockVolumeForm
open Circ
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

open Filter Topology IsUltrametricDist
open scoped BoundedContinuousFunction

namespace LineBundleLiouville
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] {x y u v : Circ C} {N M : ℤ} {J : Submodule (reg C) (Circ C)}

theorem exists_mult (m : ℤ → ℤ) : ∃ D : Circ R →+ Circ R, ∀ x n, coeff n (D x) = m n • coeff n x := by
  choose D _ h using fun x : Circ R =>
    exists_hasSum (squeeze_zero_norm (fun n => IsUltrametricDist.norm_zsmul_le _ (m n)) (tendsto_zero_iff_norm_tendsto_zero.1 x.tendsto_coeff))
  exact ⟨.mk' D fun x y => by ext; simp only [map_add, h, smul_add], h⟩

noncomputable def mult (m : ℤ → ℤ) : Circ R →+ Circ R := (exists_mult m).choose

@[simp] theorem coeff_mult (m) (x : Circ R) (n) : coeff n (mult m x) = m n • coeff n x := (exists_mult m).choose_spec x n
theorem norm_mult (m) (x : Circ R) : ‖mult m x‖ ≤ ‖x‖ := Circ.norm_le_iff.2 fun n =>
  coeff_mult m x n ▸ (IsUltrametricDist.norm_zsmul_le _ _).trans (coeff_le x n)

noncomputable abbrev der : Circ R →+ Circ R := mult id
noncomputable abbrev plus : Circ R →+ Circ R := mult fun n => if n < 0 then 0 else 1

theorem plus_mem (x : Circ R) : plus x ∈ reg R := fun n h => by simp [h]

theorem der_mul (x y : Circ R) : der (x * y) = der x * y + x * der y := Circ.ext fun n => by
  rw [coeff_mult, map_add, zsmul_eq_mul]
  exact ((hasSum_coeff_mul x y n).mul_left _).unique
    (((hasSum_coeff_mul (der x) y n).add (hasSum_coeff_mul x (der y) n)).congr_fun fun a => by simp; ring)

theorem exists_first (h : x ≠ 0) : ∃ n, ‖coeff n x‖ = ‖x‖ ∧ ∀ m < n, ‖coeff m x‖ < ‖x‖ := by
  obtain ⟨a, ha⟩ : ∃ a, coeff a x ≠ 0 := by simpa [Circ.ext_iff] using h
  have F := eventually_cofinite.1 (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_coeff _ (norm_pos_iff.2 ha))
  obtain ⟨n, hn, m⟩ := Set.exists_max_image _ (fun n => toLex (‖coeff n x‖, -n)) F ⟨a, lt_irrefl _⟩
  have (b : ℤ) : ‖coeff b x‖ < ‖coeff n x‖ ∨ ‖coeff b x‖ = ‖coeff n x‖ ∧ -b ≤ -n :=
    (em _).elim (fun h => .inl (lt_of_lt_of_le h (not_lt.1 hn))) fun h => Prod.Lex.toLex_le_toLex.1 (m b h)
  have e := (coeff_le x n).antisymm (Circ.norm_le_iff.2 fun b => (this b).elim (·.le) (·.1.le))
  exact ⟨n, e, fun b hb => e ▸ (this b).resolve_right (by omega)⟩

def Like (N : ℤ) (x : Circ C) : Prop := ‖x - single N 1‖ < 1

theorem like_single (N) : Like N (single N (1 : C)) := by simp [Like]
theorem Like.le (h : Like N x) : ‖x‖ ≤ 1 := by
  simpa using (norm_add_le_max (x - single N 1) (single N 1)).trans (max_le (le_of_lt h) (by simp))

theorem Like.mul (h : Like N x) (k : Like M y) : Like (N + M) (x * y) := by
  rw [Like, ← one_mul (1 : C), ← single_mul, show x * y - _ = x * (y - single M 1) + single M 1 * (x - single N 1) by ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le_of_le h.le le_rfl).trans_lt (by rwa [one_mul]))
    ((norm_mul_le_of_le (like_single M).le le_rfl).trans_lt (by rwa [one_mul])))

theorem le_one_of (h : ‖y‖ < 1) (k : ‖x - 1‖ ≤ ‖y * x‖) : Like 0 x := by
  have a := k.trans (norm_mul_le _ _)
  have b : ‖x‖ ≤ ‖x - 1‖ ∨ ‖x‖ ≤ 1 := by simpa using norm_add_le_max (x - 1) 1
  have : ‖x‖ ≤ 1 := b.elim (fun b => by nlinarith) id
  rw [Like, single_one]; nlinarith [norm_nonneg y]

theorem exists_like {m : ℕ} (a b : Fin m → Circ C) (h : ∑ i, b i * a i = 1) : ∃ (N : _) (c : Fin m → reg C), Like N (∑ i, (c i).1 * a i) := by
  obtain ⟨P, hP⟩ := (DenseRange.piMap fun _ : Fin m => Circ.dense (R := C)).exists_mem_open
    (s := {b | Like 0 (∑ i, b i * a i)}) (isOpen_lt (by fun_prop) _root_.continuous_const) ⟨b, by simp [Like, h]⟩
  obtain ⟨N, hN⟩ := (Finset.univ.biUnion fun i => (P i).coeff.support).bddBelow
  refine ⟨-N, fun i => ⟨single (-N) 1 * ofPoly (P i), fun n hn => by_contra fun ne => ?_⟩, by
    simpa [Finset.mul_sum, mul_assoc] using (like_single (-N)).mul hP⟩
  have := @hN (n + N) (Finset.mem_biUnion.2 ⟨i, by simpa [coeff_single_mul] using ne⟩)
  omega

structure IsGen (J : Submodule (reg C) (Circ C)) (N : ℤ) (u v : Circ C) : Prop where
  near : Like N u
  top : ∀ n > N, coeff n u = 0
  inv : v * u = 1
  le : ‖v‖ ≤ 1
  span : J = .span _ {u}

theorem Like.shift (h : Like N x) : ‖1 - single (-N) 1 * x‖ < 1 := by simpa [Like, norm_sub_rev] using (like_single (-N)).mul h

theorem exists_gen (hx : x ∈ J) (h : Like N x) (min : ∀ y ∈ J, ¬ Like (-1 + N) y) : ∃ u v, IsGen J N u v := by
  obtain ⟨u, hu, l, top⟩ : ∃ u ∈ J, Like N u ∧ ∀ n > N, coeff n u = 0 := by
    obtain ⟨w, e⟩ : ∃ w, 1 + plus ((1 - single (-N) 1 * x) * w) = w :=
      ⟨_, ContractingWith.fixedPoint_isFixedPt (K := ‖1 - single (-N) 1 * x‖₊) (f := fun w => 1 + plus ((1 - single (-N) 1 * x) * w))
        ⟨h.shift, lipschitzWith_iff_norm_sub_le.2 fun a b => by
          rw [add_sub_add_left_eq_sub, ← map_sub, ← mul_sub]; exact (norm_mult _ _).trans (norm_mul_le _ _)⟩⟩
    refine ⟨w * x, J.smul_mem ⟨w, e ▸ add_mem (one_mem _) (plus_mem _)⟩ hx,
      zero_add N ▸ (le_one_of h.shift (eq_sub_of_add_eq' e ▸ norm_mult _ _)).mul h, fun n hn => ?_⟩
    have := congrArg (coeff (n - N)) e
    rw [sub_mul, one_mul, ← single_one, map_add, coeff_single, coeff_mult, if_neg (by omega), if_neg (by omega)] at this
    simpa [mul_assoc, coeff_single_mul, mul_comm w x] using this
  obtain ⟨v, e, le⟩ : ∃ v, v * u = 1 ∧ ‖v‖ ≤ 1 := by
    obtain ⟨v, e⟩ := (isUnit_one_sub_of_norm_lt_one l.shift).exists_left_inv
    exact ⟨v * single (-N) 1, by linear_combination e, ((le_one_of l.shift (congrArg norm (by linear_combination e)).le).mul (like_single _)).le⟩
  have neg {y} (h : y * u ∈ J) : ∃ z, z * u ∈ J ∧ ∀ n, coeff n z = if n < 0 then coeff n y else 0 :=
    ⟨y - plus y, by rw [sub_mul]; exact J.sub_mem h (J.smul_mem ⟨_, plus_mem y⟩ hu), fun n => by split_ifs with h <;> simp [h]⟩
  refine ⟨u, v, l, top, e, le, le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hu)⟩
  obtain ⟨y, rfl⟩ : ∃ z, z * u = y := ⟨y * v, by rw [mul_assoc, e, mul_one]⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨y, fun a ha => by_contra fun ne => ?_⟩, rfl⟩
  obtain ⟨z, hz, cz⟩ := neg hy
  have z0 : z ≠ 0 := fun h => ne (by simpa [h, ha] using (cz a).symm)
  obtain ⟨n, max, first⟩ := exists_first z0
  have c0 : coeff n z ≠ 0 := norm_pos_iff.1 (max ▸ norm_pos_iff.2 z0)
  have n0 : n < 0 := by_contra fun h => c0 (by rw [cz, if_neg h])
  obtain ⟨w, hw, cw⟩ := neg (y := single (-1 - n) (coeff n z)⁻¹ * z) (by rw [mul_assoc]; exact J.smul_mem ⟨_, single_mem (by omega) _⟩ hz)
  refine min _ hw (.mul ?_ l)
  by_cases d : w - single (-1) 1 = 0
  · simp [Like, d]
  obtain ⟨m, hm, -⟩ := exists_first d
  rw [Like, ← hm, map_sub, cw, coeff_single_mul, coeff_single]
  split_ifs with a b b
  · simp [← b, c0]
  · rw [sub_zero, norm_mul, norm_inv, max, inv_mul_lt_one₀ (norm_pos_iff.2 z0)]; exact first _ (by omega)
  · omega
  · simp

theorem of_dual {m : ℕ} (a b : Fin m → Circ C) (h : ∑ i, b i * a i = 1) (int : ∀ i k, b i * a k ∈ reg C) :
    (∃ N u v, IsGen (.span _ (Set.range a)) N u v) ∧ ∀ u v, v * u = 1 → Submodule.span (reg C) (Set.range a) = .span _ {u} →
      ∀ n ≤ 0, coeff n (∑ i, b i * der (a i)) = coeff n (v * der u) := by
  have int i {x} (h : x ∈ Submodule.span (reg C) (Set.range a)) : b i * x ∈ reg C := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simp only [Finset.mul_sum, mul_smul_comm]
    exact sum_mem fun k _ => mul_mem (c k).2 (int i k)
  refine ⟨?_, fun u v e s n hn => ?_⟩
  · obtain ⟨N, c, hc⟩ := exists_like a b h
    obtain ⟨M, d, hd⟩ := exists_like b a (by simpa only [mul_comm] using h)
    obtain ⟨N, ⟨x, hx, l⟩, min⟩ := Int.exists_least_of_bdd (P := fun N => ∃ x ∈ Submodule.span (reg C) (Set.range a), Like N x)
      ⟨-M, fun N ⟨x, hx, l⟩ => le_of_not_gt fun lt => by
        have r : (∑ i, (d i).1 * b i) * x ∈ reg C := by simp only [Finset.sum_mul, mul_assoc]; exact sum_mem fun i _ => mul_mem (d i).2 (int i hx)
        simpa [r (M + N) (by omega)] using (coeff_le _ (M + N)).trans_lt (hd.mul l)⟩
      ⟨N, _, (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, rfl⟩, hc⟩
    exact ⟨N, exists_gen hx l fun y hy k => by have := min _ ⟨y, hy, k⟩; omega⟩
  rw [← one_mul (v * _), ← h, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c, hc : c.1 * u = _⟩ := Submodule.mem_span_singleton.1 (s.le (Submodule.subset_span ⟨i, rfl⟩))
  rw [← hc, ← sub_eq_zero, ← map_sub, der_mul, show _ - _ = b i * u * der c.1 by linear_combination -b i * c.1 * der u * e]
  refine (hasSum_coeff_mul _ _ n).unique (hasSum_zero.congr_fun fun k => ?_)
  rcases (by omega : k < 0 ∨ n - k < 0 ∨ n - k = 0) with h | h | h
  exacts [by simp [int i (s.ge (Submodule.mem_span_singleton_self u)) k h], by simp [c.2 _ h], by simp [h]]

theorem IsGen.eq_one [CharZero C] (h : IsGen J N u v) (z : ∀ n ≤ 0, coeff n (v * der u) = 0) : J = 1 := by
  have e : u * (v * der u) = der u := by linear_combination der u * h.inv
  generalize v * der u = g at *
  have : ‖g‖ ≤ ‖(u - single N 1) * g‖ := Circ.norm_le_iff.2 fun n => by
    rcases le_or_gt n 0 with a | a
    · simp [z n a]
    · exact le_trans (by simp [sub_mul, e, coeff_single_mul, h.top (n + N) (by omega)]) (coeff_le _ (n + N))
  obtain rfl : g = 0 := by_contra fun ne => (this.trans (norm_mul_le _ _)).not_gt (mul_lt_of_lt_one_left (norm_pos_iff.2 ne) h.near)
  obtain ⟨c, rfl⟩ : ∃ c, u = Circ.const c := ⟨coeff 0 u, Circ.ext fun n => by
    rw [const_eq, coeff_single]
    split_ifs with a
    exacts [a ▸ rfl, by simpa [Ne.symm a] using congrArg (coeff n) e.symm]⟩
  have c0 : c ≠ 0 := fun z => by simpa [z, Like] using h.near
  rw [h.span, Submodule.one_eq_span, ← mul_one (Circ.const c)]
  exact Submodule.span_singleton_smul_eq (c0.isUnit.map regConst) (1 : Circ C)

variable (p) in
include p in
theorem cauchy {s : Finset ℤ} {c : ℤ → C} {B : ℝ} (h : ∀ z : C, ‖z‖ = 1 → ‖∑ n ∈ s, c n * z ^ n‖ ≤ B) {m} (hm : m ∈ s) : ‖c m‖ ≤ B := by
  obtain ⟨l, big, pr⟩ := Nat.exists_infinite_primes (s.sup (fun n => (n - m).natAbs) + p + 1)
  have : NeZero l := ⟨pr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : C, IsPrimitiveRoot ζ l :=
    (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) l).elim fun _ h => ⟨_, h.map_of_injective (algebraMap _ C).injective⟩
  have z1 := (hζ.isOfFinOrder pr.ne_zero).norm_eq_one
  have l1 : ‖(l : C)‖ = 1 := by
    rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff, Nat.coprime_primes Fact.out pr]; omega
  have : ‖∑ k ∈ .range l, ∑ n ∈ s, c n * (ζ ^ (n - m)) ^ k‖ ≤ B :=
    norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 1 norm_one)) fun k _ => by
      have e (n : ℤ) : (ζ ^ n) ^ k = (ζ ^ k) ^ n := by simp only [← zpow_natCast]; exact zpow_comm ..
      simp only [e, zpow_sub₀ (hζ.ne_zero pr.ne_zero), div_pow, ← mul_div_assoc, ← Finset.sum_div]
      simpa [z1] using h (ζ ^ k)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem m hm fun n hn ne => ?_] at this
  · simpa [l1] using this
  rw [← Finset.mul_sum, geom_sum_eq fun e => ?_, ← zpow_natCast, zpow_comm, hζ.zpow_eq_one]
  · simp
  have := Int.natAbs_le_of_dvd_ne_zero ((hζ.zpow_eq_one_iff_dvd _).1 e) (by omega)
  have := Finset.le_sup (f := fun n => (n - m).natAbs) hn
  omega

theorem exists_ring (α : Cˣ) {ε : ℝ} (hε : 0 < ε) : ∃ (S : Type) (_ : NormedCommRing S) (_ : NormedAlgebra (PadicAlgCl p) S) (_ : NormOneClass S)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (j : C →+* S) (β : Sˣ) (f g : S →+* C), Continuous j ∧ IsLin p j ∧
    (Continuous f ∧ ∀ c, f (j c) = c) ∧ (Continuous g ∧ ∀ c, g (j c) = c) ∧ Units.map f.toMonoidHom β = α ∧ Units.map g.toMonoidHom β = 1 ∧
    ∀ s, (∀ f : S →+* C, (Continuous f ∧ ∀ c, f (j c) = c) → ‖f s‖ ≤ 1) → ‖f s - g s‖ ≤ ε := by
  obtain ⟨η, η0, ηε, η1⟩ : ∃ η, 0 < η ∧ η ≤ ε ∧ η ≤ 1 := ⟨_, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, r1, r2, r3⟩ : ∃ r : C, ‖(1 : C)‖ ≤ η * ‖r‖ ∧ ‖α.1‖ ≤ η * ‖r‖ ∧ ‖α.1⁻¹‖ ≤ η * ‖r‖ := by
    simp only [← div_le_iff₀' η0, ← max_le_iff]
    exact (NormedSpace.exists_lt_norm (PadicAlgCl p) C _).imp fun _ => le_of_lt
  have le := mul_le_of_le_one_left (norm_nonneg r) η1
  have r4 : ‖(1 : C)⁻¹‖ ≤ η * ‖r‖ := by rwa [inv_one]
  have r5 : ‖r‖⁻¹ ≤ ‖r‖ := have := norm_one.ge.trans (r1.trans le); (inv_le_one_of_one_le₀ this).trans this
  have r0 : r ≠ 0 := by rintro rfl; norm_num at r1
  let X := {z : C // z ≠ 0 ∧ ‖z‖ ≤ ‖r‖ ∧ ‖z⁻¹‖ ≤ ‖r‖}
  let x : X := ⟨α, α.ne_zero, r2.trans le, r3.trans le⟩
  let y : X := ⟨1, one_ne_zero, r1.trans le, r4.trans le⟩
  have : Nonempty X := ⟨x⟩
  let E (z : X) : (X →ᵇ C) →+* C := .mk' ⟨⟨(· z), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl
  let Z : (X →ᵇ C)ˣ := .mkOfMulEqOne (.ofNormedAddCommGroup (·.1) continuous_subtype_val _ (·.2.2.1))
    (.ofNormedAddCommGroup (·.1⁻¹) (continuous_subtype_val.inv₀ (·.2.1)) _ (·.2.2.2)) (BoundedContinuousFunction.ext fun z => mul_inv_cancel₀ z.2.1)
  have hZ (n : ℤ) z : (Z ^ n).1 z = z.1 ^ n := (congrArg Units.val (map_zpow (Units.map (E z).toMonoidHom) Z n)).trans (Units.val_zpow_eq_zpow_val _ _)
  clear_value Z
  let L := AddMonoidAlgebra.lift C (X →ᵇ C) ℤ ((Units.coeHom _).comp (zpowersHom _ Z))
  have hL P z : L P z = ∑ n ∈ P.coeff.support, P.coeff n * z.1 ^ n := by simp [L, AddMonoidAlgebra.lift_apply, Finsupp.sum, hZ]
  let S := L.range.topologicalClosure
  have mem (n : ℤ) : (Z ^ n).1 ∈ S := subset_closure ⟨.single n 1, (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)⟩
  let e (z : X) := (E z).comp S.val.toRingHom
  have he z : Continuous (e z) ∧ ∀ c, e z (algebraMap C S c) = c := ⟨(continuous_eval_const (F := X →ᵇ C) z).comp continuous_subtype_val, fun _ => rfl⟩
  refine ⟨S, inferInstance, .restrictScalars _ C _, ⟨norm_one (α := X →ᵇ C)⟩, isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
    BoundedContinuousFunction.norm_le_of_nonempty.2 fun z => (norm_add_le_max _ _).trans (max_le_max (a.1.norm_coe_le_norm z) (b.1.norm_coe_le_norm z)),
    isClosed_closure.completeSpace_coe, algebraMap C S, .mkOfMulEqOne ⟨_, mem 1⟩ ⟨_, mem (-1)⟩ (Subtype.ext (by simp)), e x, e y,
    continuous_algebraMap _ _, fun _ => rfl, he x, he y, Units.ext ((hZ 1 x).trans (zpow_one _)), Units.ext ((hZ 1 y).trans (zpow_one _)), fun s h => ?_⟩
  refine le_trans (closure_minimal (t := {s : X →ᵇ C | ‖s x - s y‖ ≤ η * ‖s‖}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) s.2)
    ((mul_le_of_le_one_right η0.le (BoundedContinuousFunction.norm_le_of_nonempty.2 fun z => h _ (he z))).trans ηε)
  rintro _ ⟨P, rfl⟩
  change ‖L P x - L P y‖ ≤ η * ‖L P‖
  rw [hL, hL, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n hn => ?_
  rcases eq_or_ne n 0 with rfl | n0
  · rw [zpow_zero, zpow_zero, sub_self, norm_zero]; positivity
  have key (z : C) (a : ‖z‖ ≤ η * ‖r‖) (b : ‖z⁻¹‖ ≤ η * ‖r‖) : ‖P.coeff n * z ^ n‖ ≤ η * ‖L P‖ := by
    obtain ⟨w, hw⟩ : ∃ w : X, ‖z ^ n‖ ≤ η * ‖w.1 ^ n‖ := by
      have pw {z : C} (a : ‖z‖ ≤ η * ‖r‖) {n : ℕ} (h : n ≠ 0) : ‖z‖ ^ n ≤ η * ‖r‖ ^ n := by grw [a, mul_pow, pow_le_of_le_one η0.le η1 h]
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      exacts [⟨⟨r, by simp [r0, r5]⟩, by simpa using pw a (n := n) (by omega)⟩, ⟨⟨r⁻¹, by simp [r0, r5]⟩, by simpa using pw b (n := n) (by omega)⟩]
    have := cauchy p (c := fun n => P.coeff n * w.1 ^ n) (B := ‖L P‖) (fun z hz => by
      simpa only [hL, mul_zpow, mul_assoc] using (L P).norm_coe_le_norm ⟨w.1 * z, by simpa [hz, norm_pos_iff.1 (hz ▸ one_pos : 0 < ‖z‖)] using w.2⟩) hn
    grw [← this, norm_mul, norm_mul, hw, mul_left_comm]
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (key _ r2 r3) ((norm_neg _).trans_le (key _ r1 r4)))

end LineBundleLiouville

theorem liouville (J : Cˣ → Submodule (reg C) (Circ C))
    (h : ∀ (S : Type) [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      (j : C →+* S), Continuous j → IsLin p j → ∀ α : Sˣ, ∃ (N : ℕ) (a b : Fin N → Circ S),
        ∑ i, b i * a i = 1 ∧ (∀ i k, b i * a k ∈ reg S) ∧ ∀ (f : S →+* C) (hf : Continuous f), (∀ c, f (j c) = c) →
          Submodule.span (reg C) (Set.range (Circ.map f hf ∘ a)) = J (Units.map f.toMonoidHom α))
    (h1 : J 1 = 1) (α : Cˣ) : J α = 1 := by
  have key {ε : ℝ} (hε : 0 < ε) : (∃ N u v, LineBundleLiouville.IsGen (J α) N u v) ∧ ∀ N u v, LineBundleLiouville.IsGen (J α) N u v → ∀ n ≤ 0, ‖coeff n (v * LineBundleLiouville.der u)‖ ≤ ε := by
    obtain ⟨S, _, _, _, _, _, j, β, f, g, jc, jl, hf, hg, fβ, gβ, est⟩ := LineBundleLiouville.exists_ring (p := p) α hε
    obtain ⟨M, a, b, one, int, sp⟩ := h S j jc jl β
    have G f hf e := sp f hf e ▸ LineBundleLiouville.of_dual (Circ.map f hf ∘ a) (Circ.map f hf ∘ b) (by simpa using congrArg (Circ.map f hf) one)
      fun i k => by simpa only [coe_regMap, map_mul, Function.comp] using (regMap f hf ⟨_, int i k⟩).2
    refine ⟨fβ ▸ (G f hf.1 hf.2).1, fun N u v k n hn => ?_⟩
    have val (f : S →+* C) (hf : Continuous f ∧ ∀ c, f (j c) = c) {u v} (e : v * u = 1) (s : J (Units.map f.toMonoidHom β) = .span _ {u}) :
        f (coeff n (∑ i, b i * LineBundleLiouville.der (a i))) = coeff n (v * LineBundleLiouville.der u) := by
      rw [← (G f hf.1 hf.2).2 u v e s n hn, ← coeff_map f hf.1, map_sum (Circ.map f _)]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg _ (by ext; simp)))
    have := est (coeff n (∑ i, b i * LineBundleLiouville.der (a i))) fun f hf => by
      obtain ⟨N, u, v, k⟩ := (G f hf.1 hf.2).1
      rw [val f hf k.inv k.span]
      exact (coeff_le _ _).trans ((norm_mul_le_of_le k.le ((LineBundleLiouville.norm_mult _ u).trans k.near.le)).trans (one_mul _).le)
    rwa [val f hf k.inv (fβ ▸ k.span), val g hg (one_mul 1) (by rw [gβ, h1, Submodule.one_eq_span]),
      show LineBundleLiouville.der (1 : Circ C) = 0 by simpa using LineBundleLiouville.der_mul (1 : Circ C) 1, mul_zero, map_zero, sub_zero] at this
  obtain ⟨N, u, v, k⟩ := (key one_pos).1
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  exact k.eq_one fun n hn => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => (key hε).2 N u v k n hn)

end ArtinSoluble.L.Blk.BlockVolumeForm

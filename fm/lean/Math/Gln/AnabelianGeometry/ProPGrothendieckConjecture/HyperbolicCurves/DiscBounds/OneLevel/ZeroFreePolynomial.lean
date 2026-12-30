import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
section
variable {O : Subgroup Q} {𝓛 : Set (Q → ℂ_[p])} (h : ∀ l ∈ 𝓛, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l)
def valuesDivisibleSubgroup (n : ℕ) : Subgroup Q where
  carrier := {u | u ∈ O ∧ ∃ v ∈ O, ∀ l ∈ 𝓛, l u = p ^ n * l v}
  one_mem' := ⟨O.one_mem, 1, O.one_mem, fun l m => by simp [trivial_cocycle_map_one (h l m)]⟩
  mul_mem' := fun ⟨a, v, b, c⟩ ⟨a', v', b', c'⟩ => ⟨mul_mem a a', v * v', mul_mem b b', fun l m => by rw [trivial_cocycle_map_mul (h l m) a a', trivial_cocycle_map_mul (h l m) b b', c l m, c' l m, mul_add]⟩
  inv_mem' := fun ⟨a, v, b, c⟩ => ⟨inv_mem a, v⁻¹, inv_mem b, fun l m => by rw [additive_cocycle_inv (h l m) a, additive_cocycle_inv (h l m) b, c l m, mul_neg]⟩
theorem k0_pow {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {u} (m : u ∈ O) (k : ℕ) : l (u ^ k) = k * l u := by
  induction k with
  | zero => simp [trivial_cocycle_map_one z]
  | succ k ih => rw [pow_succ, trivial_cocycle_map_mul z (pow_mem m k) m, ih]; push_cast; ring
theorem k0_zero : valuesDivisibleSubgroup h 0 = O := Subgroup.ext fun u => ⟨fun m => m.1, fun m => ⟨m, u, m, fun _ _ => by simp⟩⟩
theorem k0_le (n : ℕ) : valuesDivisibleSubgroup h (n + 1) ≤ valuesDivisibleSubgroup h n := fun _ ⟨a, v, b, c⟩ => ⟨a, v ^ p, pow_mem b p, fun l m => by rw [c l m, k0_pow (h l m) b]; ring⟩
theorem pow_mem_valuesDivisibleSubgroup_succ (n : ℕ) : ∀ a ∈ valuesDivisibleSubgroup h n, a ^ p ∈ valuesDivisibleSubgroup h (n + 1) := fun _ ⟨a, v, b, c⟩ => ⟨pow_mem a p, v, b, fun l m => by rw [k0_pow (h l m) a, c l m]; ring⟩
theorem k0_of_eq {n : ℕ} {u w : Q} (m : u ∈ O) (k : w ∈ valuesDivisibleSubgroup h n) (e : ∀ l ∈ 𝓛, l u = l w) : u ∈ valuesDivisibleSubgroup h n :=
  ⟨m, k.2.imp fun _ a => ⟨a.1, fun l o => (e l o).trans (a.2 l o)⟩⟩
theorem k0_cm (n : ℕ) : ∀ a ∈ O, ∀ b ∈ O, (a * b)⁻¹ * (b * a) ∈ valuesDivisibleSubgroup h n := fun a m b o => k0_of_eq h (mul_mem (inv_mem (mul_mem m o)) (mul_mem o m)) (one_mem _) fun l k => by
  rw [trivial_cocycle_map_mul (h l k) (inv_mem (mul_mem m o)) (mul_mem o m), additive_cocycle_inv (h l k) (mul_mem m o), trivial_cocycle_map_mul (h l k) m o, trivial_cocycle_map_mul (h l k) o m, trivial_cocycle_map_one (h l k)]; ring
theorem k0_open [IsTopologicalGroup Q] [CompactSpace Q] (o : IsOpen (O : Set Q)) {k : ℕ} {x : Fin k → Q}
    (g1 : ∀ a : Fin k → ℤ_[p], ∃ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i))
    (g2 : ∀ u ∈ O, ∃ a : Fin k → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i)) (n : ℕ) : IsOpen (valuesDivisibleSubgroup h n : Set Q) := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  choose c c1 c2 using g1
  have : Finite (O ⧸ (valuesDivisibleSubgroup h n).subgroupOf O) := Finite.of_surjective (fun a : Fin k → Fin (p ^ n) => QuotientGroup.mk ⟨c fun i => (a i : ℕ), c1 _⟩) (by
    rintro ⟨u, m⟩
    obtain ⟨a, ha⟩ := g2 u m
    choose b hb using fun i => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n (a i))
    refine ⟨fun i => ⟨(a i).appr n, PadicInt.appr_lt _ _⟩, QuotientGroup.eq.2 ⟨mul_mem (inv_mem (c1 _)) m, c b, c1 _, fun l k => ?_⟩⟩
    show l (_⁻¹ * u) = _
    rw [trivial_cocycle_map_mul (h l k) (inv_mem (c1 _)) m, additive_cocycle_inv (h l k) (c1 _), c2 _ l (h l k), c2 _ l (h l k), ha l (h l k), neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, ← map_sub, ← hb, map_mul, map_pow, map_natCast]; ring)
  have := ((valuesDivisibleSubgroup h n).subgroupOf O).finiteIndex_of_finite_quotient
  have cl : IsClosed ((valuesDivisibleSubgroup h n).subgroupOf O : Set O) := by
    have : IsClosed (⋂ l ∈ 𝓛, {z : O × O | l z.1 = p ^ n * l z.2}) := isClosed_biInter fun l k =>
      isClosed_eq ((h l k).2.1.domRestrict.comp continuous_fst) (continuous_const.mul ((h l k).2.1.domRestrict.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ this using 1
    ext u
    simp only [Set.mem_image, Set.mem_iInter]
    exact ⟨fun ⟨_, v, b, e⟩ => ⟨(u, ⟨v, b⟩), e, rfl⟩, fun ⟨z, e, f⟩ => ⟨u.2, z.2, z.2.2, f ▸ e⟩⟩
  have op := Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl
  convert o.isOpenMap_subtype_val _ op using 1
  ext u
  exact ⟨fun m => ⟨⟨u, m.1⟩, m, rfl⟩, fun ⟨v, m, e⟩ => e ▸ m⟩
end
section
variable [IsTopologicalGroup Q] [CompactSpace Q] {N : Subgroup Q} (N' : OpenSubgroup Q) (le : N'.toSubgroup ≤ N)
include le
theorem k0_chi (cm : ∀ a ∈ N, ∀ b ∈ N, (a * b)⁻¹ * (b * a) ∈ N') (pw : ∀ a ∈ N, a ^ p ∈ N') {u : Q} (m : u ∈ N) (n : u ∉ N') :
    ∃ (χ : Q → Qb p) (M : OpenSubgroup Q), IsLocallyConstant χ ∧ (∀ u ∈ N, χ u ^ p = 1 ∧ ∀ v ∈ N, χ (u * v) = χ u * χ v) ∧ (∀ w, w ∈ M ↔ w ∈ N ∧ χ w = 1) ∧ N' ≤ M ∧ u ∉ M := by
  classical
  have : (N'.toSubgroup.subgroupOf N).Normal := ⟨fun a ha g => by
    have := N'.toSubgroup.mul_mem (Subgroup.mem_subgroupOf.1 ha) (cm _ g⁻¹.2 _ (g * a).2)
    rw [Subgroup.mem_subgroupOf]
    convert this using 1
    simp⟩
  let _ : CommGroup (N ⧸ N'.toSubgroup.subgroupOf N) := { QuotientGroup.Quotient.group _ with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact QuotientGroup.eq.2 (cm a a.2 b b.2) }
  have := N'.toSubgroup.finiteIndex_of_finite_quotient
  have : NeZero (Monoid.exponent (N ⧸ N'.toSubgroup.subgroupOf N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (N ⧸ N'.toSubgroup.subgroupOf N) (Qb p) (a := QuotientGroup.mk ⟨u, m⟩) fun e => n ((QuotientGroup.eq_one_iff (⟨u, m⟩ : N)).1 e)
  let ψ : N →* (Qb p)ˣ := φ.comp (QuotientGroup.mk' _)
  have k : ∀ a : N, a.1 ∈ N' → ψ a = 1 := fun a h => (congrArg φ ((QuotientGroup.eq_one_iff a).2 h)).trans φ.map_one
  let χ : Q → Qb p := fun q => if h : q ∈ N then ψ ⟨q, h⟩ else 0
  have e : ∀ a : N, χ a = ψ a := fun a => dif_pos a.2
  have l : N'.toSubgroup ≤ ψ.ker.map N.subtype := fun w h => ⟨⟨w, le h⟩, k _ h, rfl⟩
  refine ⟨χ, ⟨ψ.ker.map N.subtype, Subgroup.isOpen_mono l N'.isOpen⟩, (IsLocallyConstant.iff_exists_open _).2 fun q => ⟨{x | q⁻¹ * x ∈ N'}, N'.isOpen.preimage (by fun_prop), by simp, fun x hx => ?_⟩,
    fun a h => ⟨?_, fun b o => ?_⟩, fun w => ⟨?_, fun h => ⟨⟨w, h.1⟩, Units.ext ((e ⟨w, h.1⟩).symm.trans h.2), rfl⟩⟩, l, ?_⟩
  · by_cases h : q ∈ N
    · have := e (⟨q, h⟩ * ⟨_, le hx⟩)
      rw [map_mul, k ⟨_, le hx⟩ hx, mul_one, ← e] at this
      simpa using this
    · exact (dif_neg fun o => h (by simpa using (mul_mem_cancel_right o).1 (le hx))).trans (show χ q = 0 from dif_neg h).symm
  · rw [e ⟨a, h⟩, ← Units.val_pow_eq_pow_val, ← map_pow, k _ (pw a h), Units.val_one]
  · exact (e (⟨a, h⟩ * ⟨b, o⟩)).trans (by rw [map_mul, Units.val_mul, ← e, ← e])
  · rintro ⟨a, h, rfl⟩
    exact ⟨a.2, (e a).trans (congrArg Units.val h)⟩
  · rintro ⟨a, h, rfl⟩
    exact hφ h
end
theorem k0_inf [IsTopologicalGroup Q] [CompactSpace Q] {N N' : OpenSubgroup Q} (le : N' ≤ N) (R : OpenSubgroup Q → Prop) (a : R N) (b : ∀ M M', R M → R M' → R (M ⊓ M'))
    (c : ∀ u ∈ N, u ∉ N' → ∃ M, R M ∧ N' ≤ M ∧ u ∉ M) : R N' := by
  classical
  have := Fintype.ofFinite (Q ⧸ N'.toSubgroup)
  have k : ∀ s : Finset (Q ⧸ N'.toSubgroup), ∃ M, R M ∧ N' ≤ M ∧ M ≤ N ∧ ∀ q ∈ s, q.out ∈ M → q.out ∈ N' := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨N, a, le, le_rfl, by simp⟩
    | insert q s _ ih =>
      obtain ⟨M, r, l, l', i⟩ := ih
      by_cases h : q.out ∈ M → q.out ∈ N'
      · exact ⟨M, r, l, l', Finset.forall_mem_insert _ _ _ |>.2 ⟨h, i⟩⟩
      · obtain ⟨M', r', o, o'⟩ := c _ (l' (Classical.not_imp.1 h).1) (Classical.not_imp.1 h).2
        exact ⟨M ⊓ M', b _ _ r r', le_inf l o, inf_le_left.trans l', Finset.forall_mem_insert _ _ _ |>.2 ⟨fun z => (o' z.2).elim, fun x hx z => i x hx z.1⟩⟩
  obtain ⟨M, r, l, -, i⟩ := k .univ
  refine le_antisymm (fun u hu => ?_) l ▸ r
  obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul N'.toSubgroup u
  have := i u (Finset.mem_univ _)
  rw [e] at this
  exact (mul_mem_cancel_right w.2).1 (this (mul_mem hu (l w.2)))
theorem k0_poly (g : (Qb p)[X]) (o : g.coeff 0 = 1) (h : ∀ z, ‖z‖ ≤ 1 → g.eval z ≠ 0) (i : ℕ) : ‖(g - 1).coeff i‖ < 1 := by
  induction' hn : g.natDegree using Nat.strong_induction_on with n ih generalizing g i
  by_cases d : g.degree = 0
  · rw [eq_C_of_degree_eq_zero d, o]; simp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g d
  have a1 : 1 < ‖a‖ := lt_of_not_ge fun l => h a l ha
  have a0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans a1)
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 ha
  have q0 : q ≠ 0 := by rintro rfl; simp at o
  have k := fun j => ih _ (by rw [← hn, natDegree_mul (X_sub_C_ne_zero a) q0, natDegree_C_mul (neg_ne_zero.2 a0)]; simp) (C (-a) * q) (by simpa using o)
    (fun z l e => h z l (by simpa [a0] using .inr (by simpa [a0] using e))) j rfl
  have k' : ∀ j, ‖q.coeff j‖ < 1 := fun j => by
    have : ‖(C (-a) * q).coeff j‖ ≤ 1 := by
      rw [← sub_add_cancel (C (-a) * q) 1, coeff_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (k j).le (by rw [coeff_one]; split_ifs <;> simp))
    rw [coeff_C_mul, norm_mul, norm_neg] at this
    by_contra n
    nlinarith [not_lt.1 n]
  rw [show (X - C a) * q - 1 = (C (-a) * q - 1) + X * q by simp; ring, coeff_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (k i) ?_)
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul]; exact k' i
end ProPGrothendieck.HyperbolicCurves

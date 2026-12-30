import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Stable

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero Series Point MulAction Polynomial

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {P Q : Point k E} {f : E} {Δ : k[X]}

theorem span_derivatives_eq_top (hΔ : Δ ≠ 0) :
    Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤ ↔ ∀ a, Δ.rootMultiplicity a ≤ 2 := by
  have (a : k) : 2 < Δ.rootMultiplicity a ↔ Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} ≤ .span {X - C a} := by
    simp [lt_rootMultiplicity_iff_isRoot_iterate_derivative hΔ, Ideal.span_le, Set.insert_subset_iff, Ideal.mem_span_singleton,
      dvd_iff_isRoot, Nat.le_add_one_iff, or_assoc]
  obtain ⟨p, hp⟩ : ∃ p, Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = .span {p} :=
    Submodule.IsPrincipal.principal _
  simp only [← not_lt, this, hp, Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_eq_top]
  exact ⟨fun h a e => not_isUnit_X_sub_C a (isUnit_of_dvd_unit e h), fun h => isUnit_iff_degree_eq_zero.2 <|
    by_contra fun e => let ⟨a, ha⟩ := IsAlgClosed.exists_root p e; h a (dvd_iff_isRoot.2 ha)⟩

theorem exists_eval_derivative (s : Finset k) (α β : k → k) :
    ∃ p : k[X], ∀ a ∈ s, p.eval a = α a ∧ p.derivative.eval a = β a := by
  classical
  have (α : k → k) : ∃ p : k[X], ∀ a ∈ s, p.eval a = α a :=
    ⟨_, fun _ => Lagrange.eval_interpolate_at_node α (Set.injOn_id _)⟩
  obtain ⟨p, hp⟩ := this α
  obtain ⟨q, hq⟩ := this fun a => (β a - p.derivative.eval a) / (Lagrange.nodal s id).derivative.eval a
  refine ⟨p + q * Lagrange.nodal s id, fun a ha => ?_⟩
  have h₁ : (Lagrange.nodal s id).eval a = 0 := Lagrange.eval_nodal_at_node (v := id) ha
  have h₂ : (Lagrange.nodal s id).derivative.eval a ≠ 0 := by
    simpa [Lagrange.nodalWeight_eq_eval_derivative_nodal ha] using Lagrange.nodalWeight_ne_zero (Set.injOn_id _) ha
  simp [hp a ha, hq a ha, h₁, h₂]

theorem Point.valuation_mean {m : ℤ} (hf : P.valuation f = exp m) (hm : (Nat.card (stabilizer G P) : ℤ) ∣ m)
    (h : ∀ γ : G, γ • P ≠ P → f ∈ (γ • P).stalk (m - 1)) : P.valuation (mean k G f) = exp m := by
  classical
  have (γ : G) : γ • f ∈ P.stalk m ∧ P.coeff m (γ • f) = if γ • P = P then P.coeff m f else 0 := by
    split_ifs with e
    · obtain ⟨l, rfl⟩ := hm
      refine ⟨smul_mem_of_fixed e hf.le, (coeff_smul_of_fixed (G := G) ⟨γ, e⟩ hf.le).trans ?_⟩
      rw [zpow_mul, zpow_natCast, ← map_pow, pow_card_eq_one']; simp
    · have := (smul_mem_iff γ).2 (h γ⁻¹ (by rwa [Ne, inv_smul_eq_iff, eq_comm]))
      exact ⟨mem_of_le this, coeff_eq_zero this⟩
  refine valuation_eq (mean_mem fun γ => (this γ).1) ?_
  simpa [mean_apply, this, ← Finset.sum_filter, coeff_ne_zero hf] using ⟨1, one_smul G P⟩

namespace Gluing
variable {X : Gluing k E} {j : Coordinate k G n E} {W : Cover G n k}

theorem smul_mem_branches (h : ∀ (γ : G) P, X.partner (γ • P) = γ • X.partner P) (γ : G) :
    γ • P ∈ X.branches ↔ P ∈ X.branches := by simp [mem_branches, h]

theorem smul_canonical (h : ∀ (γ : G) P, X.partner (γ • P) = γ • X.partner P) (γ : G) :
    X.canonical j.x (γ • P) = X.canonical j.x P := by classical simp [canonical, smul_mem_branches h]

namespace IsAdmissible
variable (h : X.IsAdmissible G)
include h

theorem exists_free (c : Component k E) : ∃ v, ∀ γ : G, γ • (⟨c, v⟩ : Point k E) = ⟨c, v⟩ → γ = 1 :=
  (X.branchesOn c).exists_notMem.imp fun _ e => h.free _ (by simpa using e)

theorem faithful {P : Point k E} {γ : G} (hγ : γ • P = P) {t : E}
    (ht : P.valuation t = exp (-1)) (h₁ : γ • t - t ∈ P.stalk (-2)) : γ = 1 := by
  refine congrArg Subtype.val (tangentCharacter_injective (P := P) (h.exists_free _) (a₁ := ⟨γ, hγ⟩) (a₂ := 1) ?_)
  simpa [coeff_ne_zero ht] using (coeff_smul_of_fixed (G := G) ⟨γ, hγ⟩ ht.le).symm.trans (coeff_congr h₁)

theorem stabilizer_partner (P : Point k E) : stabilizer G (X.partner P) = stabilizer G P := by
  ext γ; simp [← h.partner_smul, partner_eq_iff]

theorem smul_mem_regular (γ : G) (hf : f ∈ X.regular P) : γ • f ∈ X.regular (γ • P) := by
  obtain ⟨a, b, c⟩ := X.mem_regular.1 hf
  simp [mem_regular, h.partner_smul, a, b, Point.smul_eval γ a, Point.smul_eval γ b, c]

theorem sub_eval_mem (hG : ∀ γ : G, γ • f = f) (hf : f ∈ P.stalk 0) :
    f - algebraMap k E (P.eval f) ∈ P.stalk (-Nat.card (stabilizer G P)) := by
  by_contra e
  obtain ⟨l, hl, hv⟩ := exists_valuation_eq e
  have := (mem_iff_le hv).1 (Point.sub_eval_mem hf)
  have := Int.le_of_dvd (by omega) (card_stabilizer_dvd (h.exists_free _) (fun γ => by simp [smul_sub, hG]) hv).neg_right
  omega

end IsAdmissible

theorem IsSimplyBranched.exists_isBranchPolynomial (hX : X.IsAdmissible G) (h : X.IsSimplyBranched G j.x) :
    ∃ Δ, X.IsBranchPolynomial j.x Δ := by
  classical
  obtain ⟨Δ, h₁, h₂⟩ : ∃ Δ : k[X], Δ.Monic ∧ Δ.roots =
      ((X.critical j.x).image (·.eval j.x)).1 + (X.branches.image (·.eval j.x)).1 :=
    ⟨_, monic_multisetProd_X_sub_C _, roots_multiset_prod_X_sub_C _⟩
  have pos (P : Point k E) (e : P ∈ X.branches) : 0 < X.canonical j.x P := by
    rw [canonical_of_mem e, h.node P e]; exact_mod_cast Nat.card_pos
  have one {s : Finset (Point k E)} {P} (e : P ∈ s) : (s.image (·.eval j.x)).1.count (P.eval j.x) = 1 :=
    Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_image_of_mem (·.eval j.x) e)
  refine ⟨Δ, h₁, fun a ha => ?_, fun P e => ?_, fun P e hP => ?_⟩
  · rw [← mem_roots h₁.ne_zero, h₂, Multiset.mem_add] at ha
    rcases ha with ha | ha <;> obtain ⟨P, e, rfl⟩ := Finset.mem_image.1 ha
    exacts [⟨P, mem_critical.1 e, rfl⟩, ⟨P, pos P e, rfl⟩]
  · rw [← count_roots, h₂, Multiset.count_add, one e, one (mem_critical.2 (pos P e))]
  rw [← canonical_of_notMem e] at hP
  rw [← count_roots, h₂, Multiset.count_add, one (mem_critical.2 hP), Multiset.count_eq_zero.2 fun ha => ?_]
  obtain ⟨Q, hQ, ha⟩ := Finset.mem_image.1 ha
  obtain ⟨γ, rfl | rfl⟩ := h.conjugate Q P (pos Q hQ) hP ha <;> simp [smul_mem_branches hX.partner_smul, hQ] at e

namespace Models
variable (h : X.Models j W Δ)
include h

theorem ordDiff_eq_one (hP : 0 < X.canonical j.x P) (e : P ∉ X.branches) : P.ordDiff j.x = 1 :=
  le_antisymm (h.simple.smooth P e) (by rwa [canonical_of_notMem e] at hP)

theorem canonical_eq_card (hP : 0 < X.canonical j.x P) : X.canonical j.x P = Nat.card (stabilizer G P) := by
  by_cases e : P ∈ X.branches
  · rw [canonical_of_mem e, h.simple.node P e]
  · rw [canonical_of_notMem e, h.ordDiff_eq_one hP e, (stabilizer G P).eq_bot_iff_forall.2 (h.admissible.free P e)]; simp

theorem ordDiff_partner (P : Point k E) : (X.partner P).ordDiff j.x = P.ordDiff j.x := by
  by_cases e : P ∈ X.branches
  · rw [← add_left_inj 1, h.simple.node P e, h.simple.node _ (partner_mem e), h.admissible.stabilizer_partner]
  · rw [partner_eq e]

theorem canonical_partner (P : Point k E) : X.canonical j.x (X.partner P) = X.canonical j.x P := by
  classical simp [canonical, h.ordDiff_partner]

open Classical in
theorem rootMultiplicity_eq (hP : 0 < X.canonical j.x P) :
    Δ.rootMultiplicity (P.eval j.x) = if P ∈ X.branches then 2 else 1 := by
  split_ifs with e
  exacts [h.branch.node P e, h.branch.smooth P e (by rwa [canonical_of_notMem e] at hP)]

theorem isRoot (hP : 0 < X.canonical j.x P) : Δ.IsRoot (P.eval j.x) :=
  (rootMultiplicity_pos h.branch.monic.ne_zero).1 (by rw [h.rootMultiplicity_eq hP]; split_ifs <;> omega)

theorem one_lt_rootMultiplicity_iff {a : k} : 1 < Δ.rootMultiplicity a ↔ ∃ P ∈ X.branches, P.eval j.x = a := by
  refine ⟨fun ha => ?_, fun ⟨P, e, ha⟩ => by simp [← ha, h.branch.node P e]⟩
  obtain ⟨P, hP, rfl⟩ := h.branch.exists_point a ((rootMultiplicity_pos h.branch.monic.ne_zero).1 (by omega))
  exact ⟨P, by_contra fun e => by simp [h.rootMultiplicity_eq hP, e] at ha, rfl⟩

theorem separable_iff : Δ.Separable ↔ X.branches = ∅ := by
  classical
  simp [← nodup_roots_iff_of_splits h.branch.monic.ne_zero (IsAlgClosed.splits Δ), Multiset.nodup_iff_count_le_one,
    ← not_lt, h.one_lt_rootMultiplicity_iff, Finset.eq_empty_iff_forall_notMem]

theorem valuation_branch (hP : 0 < X.canonical j.x P) : P.valuation (aeval j.x Δ) = exp (-(2 * X.canonical j.x P)) := by
  rw [valuation_aeval j.isNonconstant (finite_of_critical hP) h.branch.monic.ne_zero, h.rootMultiplicity_eq hP, canonical]
  split_ifs with e
  exacts [rfl, by rw [h.ordDiff_eq_one hP e]; rfl]

theorem branch_mem (hP : j.x ∈ P.stalk 0) : aeval j.x Δ ∈ P.stalk (-(2 * X.canonical j.x P)) :=
  (X.canonical_nonneg hP).eq_or_lt.elim (fun _ => mem_of_le (aeval_mem hP Δ)) fun e => (h.valuation_branch e).le

theorem exists_invariant : ∃ η, (∀ γ : G, γ • η = η) ∧ j.expand η ∈ W.dualizing ∧
    ∀ P ∈ X.critical j.x, P.valuation η = exp (X.canonical j.x P) := by
  refine h.exists_generator (FixedPoints.subalgebra k E G).toSubmodule fun P hP => ?_
  rw [Gluing.mem_critical] at hP
  obtain ⟨η, a, b, c⟩ := h.exists_generator_at (finite_of_critical hP)
  refine ⟨mean k G η, fun γ => smul_mean γ η, mean_mem (N := W.dualizing.comap j.expand.toLinearMap) fun γ => ?_,
    coeff_ne_zero <| valuation_mean b (h.canonical_eq_card hP).symm.dvd fun γ e =>
      mem_of_le (c _ e ?_ (by simpa using finite_of_critical hP))⟩
  · simpa [j.expand_smul] using Covers.smul_dualizing γ a
  by_cases b : P ∈ X.branches
  exacts [h.admissible.smul_ne_partner P b γ, by rwa [partner_eq b]]

theorem jump_eq {η : E} (hη : j.expand η ∈ W.dualizing) (e : P ∈ X.branches) {p : k[X]} (hp : p.IsRoot (P.eval j.x)) :
    Nat.card (stabilizer G P) * (P.eval (aeval j.x p * η) - (X.partner P).eval (aeval j.x p * η)) =
      p.derivative.eval (P.eval j.x) * (2 * P.residue j.x η) := by
  have (P : Point k E) (e) := eval_aeval_mul j.isNonconstant (h.finite P e)
    (mem_of_le (h.mem_dualizing.1 hη P (h.finite P e)).1 (X.canonical_bounds ..).2) (p := p)
  have h' := this _ (partner_mem e)
  rw [h.eval_partner_x, h.ordDiff_partner, (h.mem_dualizing.1 hη P (h.finite P e)).2] at h'
  rw [← Int.cast_natCast, ← h.simple.node P e]
  push_cast
  linear_combination this P e hp - h' hp

theorem isAdmissible : W.IsAdmissible Δ := by
  classical
  have hx := j.isNonconstant
  have hΔ := h.branch.monic.ne_zero
  obtain ⟨η, hG, hη, hv⟩ := h.exists_invariant
  have bound (P : Point k E) (hP) := (h.mem_dualizing.1 hη P hP).1
  have res (P : Point k E) (e : P ∈ X.branches) : 2 * P.residue j.x η ≠ 0 :=
    mul_ne_zero two_ne_zero (residue_ne_zero hx (by rw [hv P (h.mem_critical e), canonical_of_mem e]))
  refine ⟨h.branch.monic, j.expand η, hη, j.expand_mem_invariants.2 hG, fun p => ?_, fun w hw hi => ?_, fun f hf => ?_⟩
  · rw [← j.expand_aeval, ← map_mul]
    refine ⟨fun H => ?_, ?_⟩
    · rcases eq_or_ne p 0 with rfl | hp
      · simp
      refine (IsAlgClosed.dvd_iff_roots_le_roots hΔ hp).2 (Multiset.le_iff_count.2 fun a => ?_)
      rw [count_roots, count_roots]
      by_cases! ha : ¬Δ.IsRoot a
      · simp [rootMultiplicity_eq_zero ha]
      obtain ⟨P, hP, rfl⟩ := h.branch.exists_point a ha
      have fin := finite_of_critical hP
      have : p.IsRoot (P.eval j.x) := (eval_aeval fin p).symm.trans <|
        coeff_eq_zero ((mul_mem_iff (hv P (Gluing.mem_critical.2 hP))).1 (j.mem_stalk_of_mem_ring H fin))
      rw [h.rootMultiplicity_eq hP]
      split_ifs with e
      · refine (one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨this, (mul_eq_zero_iff_right (res P e)).1 ?_⟩
        rw [← h.jump_eq hη e this, h.eval_partner H, sub_self, mul_zero]
      · exact (rootMultiplicity_pos hp).2 this
    rintro ⟨q, rfl⟩
    rw [map_mul (aeval j.x)]
    exact h.mem_ring_of_stalk fun P hP => have := ordDiff_nonneg hx hP
      Point.mul_mem (Point.mul_mem (h.branch_mem hP) (aeval_mem hP q) le_rfl) (bound P hP)
  · obtain ⟨w, rfl⟩ := h.exists_of_mem_ring hw
    rw [j.expand_mem_invariants] at hi
    have key (P : Point k E) (hP : 0 < X.canonical j.x P) : ∃ β, ∀ p : k[X],
        p.eval (P.eval j.x) = P.eval w ∧ p.derivative.eval (P.eval j.x) = β → (w - aeval j.x p) * η ∈ X.regular P := by
      have reg (P : Point k E) (hP : 0 < X.canonical j.x P) (p : k[X]) (hp : p.eval (P.eval j.x) = P.eval w) :
          (w - aeval j.x p) * η ∈ P.stalk 0 := by
        have fin := finite_of_critical hP
        have := h.admissible.sub_eval_mem (by simp [smul_sub, hi]) (sub_mem (j.mem_stalk_of_mem_ring hw fin) (aeval_mem fin p))
        rw [map_sub, eval_aeval fin, hp, sub_self, map_zero, sub_zero, ← h.canonical_eq_card hP] at this
        exact Point.mul_mem this (bound P fin)
      by_cases! e : P ∉ X.branches
      · exact ⟨0, fun p hp => regular_of_notMem e ▸ reg P hP p hp.1⟩
      let f := (w - algebraMap k E (P.eval w)) * η
      refine ⟨Nat.card (stabilizer G P) * (P.eval f - (X.partner P).eval f) / (2 * P.residue j.x η), fun p hp =>
        X.mem_regular.2 ⟨reg P hP p hp.1, reg _ (h.canonical_pos (partner_mem e)) p
          (by rw [h.eval_partner_x, h.eval_partner hw, hp.1]), ?_⟩⟩
      have := h.jump_eq hη e (p := p - C (P.eval w)) (by simp [hp])
      rw [derivative_sub, derivative_C, sub_zero, hp.2, div_mul_cancel₀ _ (res P e),
        mul_right_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at this
      simp only [f, map_sub, sub_mul, aeval_C] at this ⊢
      linear_combination this
    have (a : k) (ha : Δ.IsRoot a) : ∃ α β, ∀ p : k[X], p.eval a = α ∧ p.derivative.eval a = β →
        ∀ Q, 0 < X.canonical j.x Q → a = Q.eval j.x → (w - aeval j.x p) * η ∈ X.regular Q := by
      obtain ⟨P, hP, rfl⟩ := h.branch.exists_point a ha
      refine ⟨P.eval w, (key P hP).imp fun β H p hp Q hQ e => ?_⟩
      obtain ⟨γ, rfl | rfl⟩ := h.simple.conjugate P Q hP hQ e <;>
        simpa [smul_sub, hi, hG, ← h.partner_smul, regular_partner] using h.admissible.smul_mem_regular γ (H p hp)
    choose! α β H using this
    obtain ⟨p, hp⟩ := exists_eval_derivative Δ.roots.toFinset α β
    refine ⟨p, ?_⟩
    rw [← j.expand_aeval, ← map_sub, ← map_mul, h.mem_ring]
    intro P fin
    by_cases hP : 0 < X.canonical j.x P
    · exact H _ (h.isRoot hP) p (hp _ (by simpa [hΔ] using h.isRoot hP)) P hP rfl
    · rw [regular_of_notMem (mt h.canonical_pos hP)]
      exact Point.mul_mem (sub_mem (j.mem_stalk_of_mem_ring hw fin) (aeval_mem fin p)) (bound P fin)
  obtain ⟨f, rfl⟩ := h.exists_of_mem_dualizing hf
  obtain ⟨w, a, b⟩ := h.exists_sub_mul_mem hη hv (h.mem_affineForms_one.2 hf)
  exact ⟨_, h.mem_affineForms_zero.1 a, by simpa using b⟩

open Classical in
theorem sum_fibre {R : Type} [CommRing R] (hP : 0 < X.canonical j.x P) :
    ∑ Q ∈ X.critical j.x with Q.eval j.x = P.eval j.x, (X.canonical j.x Q : R) =
      Nat.card G * Δ.rootMultiplicity (P.eval j.x) := by
  have orb (P : Point k E) (hP : 0 < X.canonical j.x P) :
      ∑ Q ∈ Finset.univ.image (fun γ : G => γ • P), (X.canonical j.x Q : R) = Nat.card G := by
    rw [Finset.sum_eq_card_nsmul (b := (X.canonical j.x P : R)) (by simp [smul_canonical h.partner_smul]),
      h.canonical_eq_card hP, ← (stabilizer G P).index_mul_card, index_stabilizer, ← Set.ncard_coe_finset]
    simp [orbit]
  have : {Q ∈ X.critical j.x | Q.eval j.x = P.eval j.x} =
      Finset.univ.image (fun γ : G => γ • P) ∪ Finset.univ.image (fun γ : G => γ • X.partner P) := by
    ext Q
    simp only [Finset.mem_filter, Gluing.mem_critical, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, ← exists_or]
    refine ⟨fun e => h.simple.conjugate P Q hP e.1 e.2.symm, ?_⟩
    rintro ⟨γ, rfl | rfl⟩ <;> simp [← h.partner_smul, h.canonical_partner, h.eval_partner_x,
      smul_canonical h.partner_smul, hP, j.smul_eval γ (finite_of_critical hP)]
  rw [this, h.rootMultiplicity_eq hP]
  split_ifs with e
  · rw [Finset.sum_union, orb P hP, orb _ (h.canonical_pos (partner_mem e)), Nat.cast_two, mul_two]
    simp only [Finset.disjoint_iff_ne, Finset.forall_mem_image]
    exact fun γ _ δ _ H => h.admissible.smul_ne_partner P e (δ⁻¹ * γ) (by rw [mul_smul, H, inv_smul_smul])
  · rw [partner_eq e, Finset.union_self, orb P hP, Nat.cast_one, mul_one]

theorem sum_degree_iff : ∑ c, X.degree c = Nat.card G * (2 * g - 2) ↔ Δ.natDegree + 2 = 2 * g + 2 * n := by
  classical
  have hΔ := h.branch.monic.ne_zero
  have : ∑ P ∈ X.critical j.x, X.canonical j.x P = Nat.card G * Δ.natDegree := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Δ.roots.toFinset) (g := fun P : Point k E => P.eval j.x)
      fun P hP => by simpa [hΔ] using h.isRoot (Gluing.mem_critical.1 hP),
      ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨P, hP, rfl⟩ := h.branch.exists_point a (by simpa [hΔ] using ha)
    rw [count_roots]
    exact h.sum_fibre (R := ℤ) hP
  rw [h.sum_degree, this, mul_left_comm, ← mul_sub, mul_right_inj' (by simp)]
  omega

theorem isStable (hX : X.IsStable G g) (hs : W.dualizing ⊓ invariants G n k ⊓ Series.degreeLE G n k (-3) = ⊥) :
    W.IsStable g Δ := by
  have hc := h.isConnected_iff.1 hX.connected
  refine Cover.isStable_of_field h.isAdmissible (h.sum_degree_iff.1 hX.sum_degree)
    ((span_derivatives_eq_top h.branch.monic.ne_zero).2 fun a => not_lt.1 fun ha => ?_) hc.1 hc.2 hs
    (h.degree_pos_iff.1 hX.degree_pos)
  obtain ⟨P, e, rfl⟩ := (h.one_lt_rootMultiplicity_iff (a := a)).1 (by omega)
  exact ha.ne' (h.branch.node P e)

end Models
end Gluing
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal

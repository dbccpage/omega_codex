import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Rosenlicht

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal.Gluing
open Rigidity WithZero Series Point Filter

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {X : Gluing k E} {P Q : Point k E} {f : E} {j : Coordinate k G n E} {W : Cover G n k}

@[simp] theorem mem_branchesOn {c : Component k E} {v : Place k c.F} : v ∈ X.branchesOn c ↔ ⟨c, v⟩ ∈ X.branches :=
  Finset.mem_preimage

variable (X) in
def divisor (x : E) (c : Component k E) : Divisor k c.F :=
  canonicalDivisor k (c.restrict x) + ∑ v ∈ X.branchesOn c, .single v 1

@[simp] theorem divisor_apply (x : E) (c : Component k E) (v : Place k c.F) : X.divisor x c v = X.canonical x ⟨c, v⟩ := by
  classical
  simp [divisor, canonical, ordDiff, Finsupp.single_apply]

theorem degree_divisor {x : E} (hx : IsNonconstant k x) (c : Component k E) : (X.divisor x c).degree = X.degree c := by
  simp [divisor, degree, degree_canonicalDivisor (hx c)]

theorem sections_neg_ne_bot {x : E} (hx : IsNonconstant k x) {c : Component k E} (h : X.degree c ≤ 0) :
    sections (-X.divisor x c) ≠ ⊥ := fun H => by
  have := riemannRoch (hx c) (-X.divisor x c)
  rw [H, finrank_bot, map_neg, degree_divisor hx] at this
  unfold degree at h this
  obtain ⟨h₁, h₂, h₃⟩ : genus k c.F = 1 ∧ (X.branchesOn c).card = 0 ∧
    Module.finrank k (sections (canonicalDivisor k (c.restrict x) - -X.divisor x c)) = 0 := by omega
  obtain ⟨f, hf, e⟩ := exists_mem_sections_canonicalDivisor h₁.ge (hx c) (Classical.arbitrary _)
  rw [divisor, Finset.card_eq_zero.1 h₂, Finset.sum_empty, add_zero, sub_neg_eq_add, Submodule.finrank_eq_zero] at h₃
  rw [mul_self_eq_zero.1 ((Submodule.mem_bot k).1 (h₃.le (mul_mem_sections hf hf))), map_zero] at e
  exact exp_ne_zero e.symm

namespace Presents
variable (H : X.Presents j W)
include H

theorem exists_values (s : Finset (Point k E)) (a : Point k E → k) (ha : ∀ P, a (X.partner P) = a P) :
    ∃ w, j.expand w ∈ W.ring ∧ ∀ P ∈ s, j.x ∈ P.stalk 0 → P.eval w = a P := by
  classical
  obtain ⟨w, h⟩ := j.isNonconstant.exists_values (s ∪ X.branches) a
  have (P : Point k E) (e) := (h P (H.finite P e)).2 (Finset.mem_union_right _ e)
  exact ⟨w, H.mem_ring_iff.2 ⟨fun P e => (h P e).1, fun P e => by rw [this P e, this _ (partner_mem e), ha]⟩,
    fun P e hP => (h P hP).2 (Finset.mem_union_left _ e)⟩

theorem exists_separating (P : Point k E) (s : Finset (Point k E)) :
    ∃ w, j.expand w ∈ W.ring ∧ ∀ Q ∈ s, j.x ∈ Q.stalk 0 → (Q.eval w = 0 ↔ Q = P ∨ Q = X.partner P) := by
  classical
  obtain ⟨w, a, b⟩ := H.exists_values s (fun Q => if Q = P ∨ Q = X.partner P then 0 else 1)
    fun Q => by simp [partner_eq_iff, or_comm]
  exact ⟨w, a, fun Q e h => by rw [b Q e h]; split_ifs <;> simp [*]⟩

theorem exists_single (hP : j.x ∈ P.stalk 0) {a : E} (ha : a ∈ P.stalk (-1)) (s : Finset (Point k E)) (m : ℤ) :
    ∃ w, j.expand w ∈ W.ring ∧ w - a ∈ P.stalk m ∧ ∀ Q ∈ s, Q ≠ P → j.x ∈ Q.stalk 0 → w ∈ Q.stalk m := by
  classical
  obtain ⟨w, h₁, h₂⟩ := j.isNonconstant.exists_single hP a (min m (-1))
    (m := fun Q => if Q ∈ s ∪ X.branches then min m (-1) else 0)
    ((s ∪ X.branches).eventually_cofinite_notMem.mono fun _ h => by simp only [h]; rfl)
  refine ⟨w, H.mem_ring_of_stalk fun Q hQ => ?_, mem_of_le h₁, fun Q h e hQ => mem_of_le (h₂ Q e hQ) (by simp [h])⟩
  have := X.canonical_bounds Q j.x
  rcases eq_or_ne Q P with rfl | e
  · exact mem_of_le ((Submodule.sub_mem_iff_left _ ha).1 (mem_of_le h₁))
  refine mem_of_le (h₂ Q e hQ) ?_
  split_ifs with h
  · omega
  · rw [canonical_of_notMem (Finset.notMem_union.1 h).2, sub_self]

theorem partner_smul (γ : G) (P : Point k E) : X.partner (γ • P) = γ • X.partner P := by
  classical
  have key (γ : G) (P : Point k E) (e : P ∈ X.branches) : γ • X.partner P = X.partner (γ • P) := by
    have hP := H.finite P e
    have hP' := H.finite_partner hP
    obtain ⟨w, a, b⟩ := H.exists_separating (γ • P) {γ • P, γ • X.partner P}
    obtain ⟨w, rfl⟩ := MulAction.surjective γ w
    replace a : j.expand w ∈ W.ring := by simpa [j.expand_smul] using W.smul_mem γ⁻¹ _ a
    refine ((b _ (by simp) (by simpa)).1 ?_).resolve_left (by simpa using partner_ne e)
    rw [smul_eval γ (j.mem_stalk_of_mem_ring a hP'), H.eval_partner a, ← smul_eval γ (j.mem_stalk_of_mem_ring a hP)]
    exact (b _ (by simp) (by simpa)).2 (.inl rfl)
  by_cases e : P ∈ X.branches
  · exact (key γ P e).symm
  by_cases e' : γ • P ∈ X.branches
  · simpa [inv_smul_eq_iff] using key γ⁻¹ _ e'
  · rw [partner_eq e, partner_eq e']

theorem vectorField_iff : (∀ w ∈ W.ring, j.expand f * Series.deriv w ∈ W.ring) ↔
    ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk (-X.canonical j.x P) := by
  have hx := j.isNonconstant
  refine ⟨fun h P hP => ?_, fun h w hw => ?_⟩
  · obtain ⟨N, hN⟩ := (X.partner P).exists_mem_stalk f
    have := ordDiff_nonneg hx (H.finite_partner hP)
    obtain ⟨w, a, b, c⟩ := H.exists_single hP (P.power_mem _) {X.partner P} (-N - (X.partner P).ordDiff j.x - 2)
    have hv := valuation_derivation hx (valuation_eq_of_sub_mem (P.valuation_power _) b) (by simp)
    replace h := h _ a
    rw [← j.expand_derivation, ← map_mul] at h
    have reg := j.mem_stalk_of_mem_ring h hP
    by_cases e : P ∈ X.branches
    · rw [canonical_of_mem e]
      exact mem_of_le ((mul_mem_iff hv).1 (mem_of_coeff (l := -1) reg ((H.eval_partner h P).symm.trans <| coeff_eq_zero
        (Point.mul_mem (r := -1) hN (derivation_mem hx (c _ (by simp) (partner_ne e) (H.finite_partner hP)))))))
    · rw [canonical_of_notMem e]
      exact mem_of_le ((mul_mem_iff hv).1 reg)
  obtain ⟨w, rfl⟩ := H.exists_of_mem_ring hw
  rw [← j.expand_derivation, ← map_mul]
  exact H.mem_ring_of_stalk fun P hP => Point.mul_mem (h P hP) (derivation_mem_ordDiff hx (j.mem_stalk_of_mem_ring hw hP))

theorem degree_pos_iff : (∀ c, 0 < X.degree c) ↔
    ∀ ξ ∈ degreeLE G n k 2, (∀ w ∈ W.ring, ξ * Series.deriv w ∈ W.ring) → ξ = 0 := by
  classical
  refine ⟨fun h ξ h₁ h₂ => ?_, fun h c => not_le.1 fun hc => sections_neg_ne_bot j.isNonconstant hc ?_⟩
  · obtain ⟨f, rfl⟩ := H.exists_of_mem_ring (w := ξ) (by simpa [deriv_coord] using h₂ _ W.coord_mem)
    rw [eq_zero_of_degree_neg (f := f) (fun c => -X.divisor j.x c) (by simpa [degree_divisor j.isNonconstant]) fun P => ?_,
      map_zero]
    rcases j.finite_or_pole P with hP | ⟨i, rfl⟩
    · simpa using H.vectorField_iff.1 h₂ P hP
    · simpa [H.canonical_pole] using j.expand_mem_degreeLE.1 h₁ i
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  obtain ⟨f, hf⟩ := exists_restrict_eq (Pi.single c a)
  have (P : Point k E) : f ∈ P.stalk (-X.canonical j.x P) := by
    rcases eq_or_ne P.component c with rfl | e
    · simpa [mem_stalk, valuation_apply, hf] using ha P.place
    · exact mem_of_restrict_eq_zero (by simp [hf, e])
  have := h _ (j.expand_mem_degreeLE.2 fun i => mem_of_le (this _) (by simp [H.canonical_pole]))
    (H.vectorField_iff.2 fun P _ => this P)
  simpa [(map_eq_zero_iff _ j.injective).1 this] using (hf c).symm

theorem isConnected_iff : X.IsConnected ↔ 0 < n ∧ W.ring.toSubmodule ⊓ degreeLE G n k 0 = 1 := by
  classical
  refine ⟨fun ⟨⟨c⟩, h⟩ => ?_, fun ⟨hn, h⟩ => ⟨⟨(j.pole (1, ⟨0, hn⟩)).component⟩, fun s ⟨c, hc⟩ hs => ?_⟩⟩
  · obtain ⟨i, -⟩ := j.exists_pole_component c
    refine ⟨i.2.pos, le_antisymm (fun w hw => ?_) (Submodule.one_le.2 ⟨W.ring.one_mem, by simpa using poly_mem_degreeLE (1 : Polynomial k)⟩)⟩
    obtain ⟨f, rfl⟩ := H.exists_of_mem_ring hw.1
    have const (P : Point k E) := restrict_eq_eval P fun v =>
      (j.finite_or_pole _).elim (j.mem_stalk_of_mem_ring hw.1) fun ⟨i, e⟩ => e ▸ j.expand_mem_degreeLE.1 hw.2 i
    have := Set.eq_univ_iff_forall.1 <| h {c | c.restrict f = algebraMap k _ ((j.pole i).eval f)} ⟨_, const _⟩
      fun P => by simp [const, H.eval_partner hw.1]
    exact Submodule.mem_one.2 ⟨(j.pole i).eval f, by
      rw [← j.expand.commutes]; exact congrArg _ (ext_restrict k fun c => (c.restrict.commutes _).trans (this c).symm)⟩
  obtain ⟨f, hf⟩ := exists_restrict_eq fun c : Component k E => algebraMap k c.F (if c ∈ s then 1 else 0)
  have const (P : Point k E) (m) : f - algebraMap k E (if P.component ∈ s then 1 else 0) ∈ P.stalk m :=
    mem_of_restrict_eq_zero (by rw [map_sub, hf, AlgHom.commutes, sub_self])
  have reg (P : Point k E) := (Submodule.sub_mem_iff_left _ (Point.algebraMap_mem _)).1 (const P 0)
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 <| h.le ⟨H.mem_ring_iff.2 ⟨fun P _ => reg P, fun P _ => by
    rw [eval_eq_of_sub_mem (const ..), eval_eq_of_sub_mem (const ..)]
    exact if_congr ⟨by simpa using hs (X.partner P), hs P⟩ rfl rfl⟩, j.expand_mem_degreeLE.2 fun _ => reg _⟩
  obtain rfl := j.injective ((j.expand.commutes a).trans ha)
  simp only [AlgHom.commutes, (algebraMap k _).injective.eq_iff] at hf
  exact Set.eq_univ_of_forall fun c' => by simpa [hc] using (hf c').symm.trans (hf c)

theorem sum_degree : ∑ c, X.degree c = ∑ P ∈ X.critical j.x, X.canonical j.x P - 2 * (Nat.card G * n) := by
  classical
  have (c : Component k E) :
      X.degree c = ∑ v ∈ c.part (Finset.univ.map j.pole ∪ X.critical j.x), X.canonical j.x ⟨c, v⟩ := by
    simp only [← degree_divisor j.isNonconstant, ← divisor_apply]
    refine Finset.sum_subset (fun v hv => ?_) (by simp)
    rw [Component.mem_part, Finset.mem_union]
    exact (j.finite_or_pole ⟨c, v⟩).symm.imp (by simp) fun h => by_contra fun e => by simp [canonical_eq_zero h e] at hv
  rw [Fintype.sum_congr _ _ this, sum_part, Finset.sum_union (Finset.disjoint_left.2 <| Finset.forall_mem_map.2 fun i _ => by
    simp [Gluing.mem_critical, H.canonical_pole])]
  simp [H.canonical_pole]; ring

end Presents
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal.Gluing

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial Filter
noncomputable section

abbrev pcO (l : ℕ) [Fact l.Prime] : Type := AlgebraicClosure (RatFunc (Fb l))

structure subringSpecialization (Ω : Type) [Field Ω] where
  l : ℕ
  hl : Fact l.Prime
  S : Subring Ω
  Φ : S →+* pcO l

instance subringSpecialization_fact_prime {Ω : Type} [Field Ω] (s : subringSpecialization Ω) : Fact s.l.Prime := s.hl

variable {Ω : Type} [Field Ω]

open Classical in
def subringSpecialization.φ (s : subringSpecialization Ω) (y : Ω) : pcO s.l := if h : y ∈ s.S then s.Φ ⟨y, h⟩ else 0

theorem specialization_apply_of_mem (s : subringSpecialization Ω) {y : Ω} (h : y ∈ s.S) : s.φ y = s.Φ ⟨y, h⟩ := dif_pos h

theorem specialization_map_zero (s : subringSpecialization Ω) : s.φ 0 = 0 := by rw [specialization_apply_of_mem s s.S.zero_mem]; exact s.Φ.map_zero

theorem specialization_map_one (s : subringSpecialization Ω) : s.φ 1 = 1 := by rw [specialization_apply_of_mem s s.S.one_mem]; exact s.Φ.map_one

theorem specialization_map_add (s : subringSpecialization Ω) {a b : Ω} (ha : a ∈ s.S) (hb : b ∈ s.S) : s.φ (a + b) = s.φ a + s.φ b := by
  rw [specialization_apply_of_mem s ha, specialization_apply_of_mem s hb, specialization_apply_of_mem s (add_mem ha hb), ← map_add]; rfl

theorem specialization_map_mul (s : subringSpecialization Ω) {a b : Ω} (ha : a ∈ s.S) (hb : b ∈ s.S) : s.φ (a * b) = s.φ a * s.φ b := by
  rw [specialization_apply_of_mem s ha, specialization_apply_of_mem s hb, specialization_apply_of_mem s (mul_mem ha hb), ← map_mul]; rfl

theorem specialization_map_pow (s : subringSpecialization Ω) {a : Ω} (ha : a ∈ s.S) (n : ℕ) : s.φ (a ^ n) = s.φ a ^ n := by
  rw [specialization_apply_of_mem s ha, specialization_apply_of_mem s (pow_mem ha n), ← map_pow]; rfl

theorem specialization_map_sum (s : subringSpecialization Ω) {ι : Type} (t : Finset ι) (a : ι → Ω) (ha : ∀ i ∈ t, a i ∈ s.S) :
    s.φ (∑ i ∈ t, a i) = ∑ i ∈ t, s.φ (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [specialization_map_zero]
  | insert i t hi ih =>
    have h2 : ∀ j ∈ t, a j ∈ s.S := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, specialization_map_add s (ha i (Finset.mem_insert_self _ _)) (sum_mem h2), ih h2]

theorem specialization_map_prod (s : subringSpecialization Ω) {ι : Type} (t : Finset ι) (a : ι → Ω) (ha : ∀ i ∈ t, a i ∈ s.S) :
    s.φ (∏ i ∈ t, a i) = ∏ i ∈ t, s.φ (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [specialization_map_one]
  | insert i t hi ih =>
    have h2 : ∀ j ∈ t, a j ∈ s.S := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, specialization_map_mul s (ha i (Finset.mem_insert_self _ _)) (prod_mem h2), ih h2]

theorem specialization_ne_zero_of_inv_mem (s : subringSpecialization Ω) {a : Ω} (h0 : a ≠ 0) (ha : a ∈ s.S) (hb : a⁻¹ ∈ s.S) : s.φ a ≠ 0 := by
  intro h
  have := specialization_map_mul s ha hb
  rw [mul_inv_cancel₀ h0, specialization_map_one, h, zero_mul] at this
  exact one_ne_zero this

theorem specialization_map_inv (s : subringSpecialization Ω) {a : Ω} (ha : a ∈ s.S) (hb : a⁻¹ ∈ s.S) : s.φ a⁻¹ = (s.φ a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, specialization_map_zero, inv_zero]
  have := specialization_map_mul s ha hb
  rw [mul_inv_cancel₀ h0, specialization_map_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

variable (k : Type) [Field k] [Algebra (RatFunc k) Ω]

def pcGood (s : subringSpecialization Ω) (t : Ω) : Prop :=
  (algebraMap (RatFunc k) Ω RatFunc.X ∈ s.S ∧
    s.φ (algebraMap (RatFunc k) Ω RatFunc.X) = algebraMap (RatFunc (Fb s.l)) (pcO s.l) RatFunc.X) ∧
  t ∈ s.S ∧ (minpoly (RatFunc (Fb s.l)) (s.φ t)).natDegree = (minpoly (RatFunc k) t).natDegree ∧
    ((∃ c : k, t = algebraMap (RatFunc k) Ω (RatFunc.C c)) → ∃ c : Fb s.l,
      s.φ t = algebraMap (RatFunc (Fb s.l)) (pcO s.l) (RatFunc.C c))

variable (Ω) in
def pcF : Filter (subringSpecialization Ω) := ⨅ t : Ω, 𝓟 {s | pcGood k s t}

theorem eventually_good_specialization (t : Ω) : ∀ᶠ s in pcF Ω k, pcGood k s t :=
  Filter.mem_iInf_of_mem t (Filter.mem_principal_self _)

theorem eventually_mem_specialization_subring (t : Ω) : ∀ᶠ s in pcF Ω k, t ∈ s.S := (eventually_good_specialization k t).mono fun _ h => h.2.1

theorem specialization_filter_neBot (h : DegreePreservingSpecialization) [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic (RatFunc k) Ω] :
    (pcF Ω k).NeBot := by
  classical
  rw [← Filter.forall_mem_nonempty_iff_neBot]
  intro U hU
  obtain ⟨I, hI, hsub⟩ : ∃ I : Set Ω, I.Finite ∧ ⋂ t ∈ I, {s | pcGood k s t} ⊆ U := by
    obtain ⟨I, hI, V, hV, rfl⟩ := Filter.mem_iInf.1 hU
    refine ⟨I, hI, fun s hs => Set.mem_iInter.2 fun i => ?_⟩
    exact hV i (Set.mem_iInter₂.1 hs i.1 i.2)
  obtain ⟨l, hl, S, Φ, ⟨hu, hX⟩, hT⟩ := h k Ω hI.toFinset
  refine ⟨⟨l, hl, S, Φ⟩, hsub (Set.mem_iInter₂.2 fun t ht => ?_)⟩
  obtain ⟨h1, h2, h3⟩ := hT t (hI.mem_toFinset.2 ht)
  refine ⟨⟨hu, (specialization_apply_of_mem ⟨l, hl, S, Φ⟩ hu).trans hX⟩, h1, ?_, ?_⟩
  · rw [specialization_apply_of_mem ⟨l, hl, S, Φ⟩ h1]; exact h2
  · rw [specialization_apply_of_mem ⟨l, hl, S, Φ⟩ h1]; exact h3

end
end AbsoluteGrothendieck.ClassGroupPTorsion

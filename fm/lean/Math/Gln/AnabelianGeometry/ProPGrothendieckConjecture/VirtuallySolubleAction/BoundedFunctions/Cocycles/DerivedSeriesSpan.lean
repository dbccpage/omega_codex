import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Artinian.Ring

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module
open scoped commutatorElement
section
variable {R Γ : Type} [Ring R] [Group Γ] {B : Subring R} {ρ : Γ →* R} (nb : ∀ g, ∀ b ∈ B, ρ g * b * ρ g⁻¹ ∈ B)
include nb
theorem map_eq_of_pair_of_mem_commutator {E E' : Type} [Ring E] [Ring E'] (π : R →+* E) (π' : R →+* E') (s : ∀ e, ∃ b ∈ B, π b = e) (s' : ∀ e, ∃ b ∈ B, π' b = e) (k : ∀ b ∈ B, π b = 0 → π' b = 0)
    {g} (m : g ∈ commutator Γ) {b} (o : b ∈ B) (e : π b = π (ρ g)) : π' b = π' (ρ g) := by
  have k' : ∀ b ∈ B, ∀ c ∈ B, π b = π c → π' b = π' c := fun b o c o' e => by rw [← sub_eq_zero, ← map_sub] at e ⊢; exact k _ (sub_mem o o') e
  choose t t1 t2 using fun g => s (π (ρ g))
  have i1 : ∀ g, π' (ρ g⁻¹) * π' (ρ g) = 1 := fun g => by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have c : ∀ g, π' (ρ g⁻¹) * π' (t g) ∈ Submonoid.center E' := fun g => Submonoid.mem_center_iff.2 fun y => by
    obtain ⟨x, xm, rfl⟩ := s' y
    have := k' _ (mul_mem (t1 g) xm) _ (mul_mem (nb g x xm) (t1 g)) (by
      rw [map_mul, map_mul, t2, ← map_mul, ← map_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one])
    simp only [map_mul] at this
    rw [mul_assoc, this]
    simp only [← mul_assoc, i1, one_mul]
  let z : Γ →* Submonoid.center E' := ⟨⟨fun g => ⟨_, c g⟩, Subtype.ext (by simpa using k' _ (t1 1) _ (one_mem B) (by simp [t2]))⟩, fun g h => Subtype.ext (by
    show π' (ρ (g * h)⁻¹) * π' (t (g * h)) = π' (ρ g⁻¹) * π' (t g) * (π' (ρ h⁻¹) * π' (t h))
    rw [k' _ (t1 (g * h)) _ (mul_mem (t1 g) (t1 h)) (by simp [t2]), ← mul_assoc _ (π' (ρ h⁻¹)), ← Submonoid.mem_center_iff.1 (c g)]
    simp [mul_assoc])⟩
  have := congrArg (fun u => π' (ρ g) * u.1.1) (Abelianization.commutator_subset_ker z.toHomUnits m)
  have i2 := i1 g⁻¹
  rw [inv_inv] at i2
  change _ * (_ * _) = _ * 1 at this
  rw [← mul_assoc, i2, one_mul, mul_one] at this
  exact (k' _ o _ (t1 g) (e.trans (t2 g).symm)).trans this
theorem exists_mem_map_eq_of_isSimpleRing_of_mem_commutator {Λ : Type} [Finite Λ] {E : Λ → Type} [∀ i, Ring (E i)] [∀ i, IsSimpleRing (E i)] (π : ∀ i, R →+* E i) (s : ∀ i e, ∃ b ∈ B, π i b = e) {g} (m : g ∈ commutator Γ) :
    ∃ b ∈ B, ∀ i, π i b = π i (ρ g) := by
  suffices ∀ T : Set Λ, T.Finite → ∃ b ∈ B, ∀ i ∈ T, π i b = π i (ρ g) from (this _ Set.finite_univ).imp fun b h => ⟨h.1, fun i => h.2 i trivial⟩
  intro T f
  induction T, f using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem B, by simp⟩
  | @insert j T _ f ih =>
    obtain ⟨b, o, h⟩ := ih
    by_cases c : ∃ i ∈ T, ∀ b ∈ B, π i b = 0 → π j b = 0
    · obtain ⟨i, a, c⟩ := c
      exact ⟨b, o, Set.forall_mem_insert.2 ⟨map_eq_of_pair_of_mem_commutator nb _ _ (s i) (s j) c m o (h i a), h⟩⟩
    have u : ∀ i ∈ T, ∃ x ∈ B, π i x = 0 ∧ π j x = 1 := fun i a => by
      push Not at c
      obtain ⟨x, x1, x2, x3⟩ := c i a
      let I := TwoSidedIdeal.mk' {e | ∃ x ∈ B, π i x = 0 ∧ π j x = e} ⟨0, zero_mem B, by simp⟩
        (by rintro _ _ ⟨x, a, b, rfl⟩ ⟨y, c, d, rfl⟩; exact ⟨x + y, add_mem a c, by simp [b, d]⟩) (by rintro _ ⟨x, a, b, rfl⟩; exact ⟨-x, neg_mem a, by simp [b]⟩)
        (by rintro e _ ⟨x, a, b, rfl⟩; obtain ⟨y, c, rfl⟩ := s j e; exact ⟨y * x, mul_mem c a, by simp [b]⟩) (by rintro _ e ⟨x, a, b, rfl⟩; obtain ⟨y, c, rfl⟩ := s j e; exact ⟨x * y, mul_mem a c, by simp [b]⟩)
      have hI : ∀ e, e ∈ I ↔ ∃ x ∈ B, π i x = 0 ∧ π j x = e := fun e => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ e
      exact (hI 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem I x3 ((hI _).2 ⟨x, x1, x2, rfl⟩))
    obtain ⟨x, x1, x2, x3⟩ : ∃ x ∈ B, (∀ i ∈ T, π i x = 0) ∧ π j x = 1 := by
      clear h c
      rename_i n
      clear n
      induction T, f using Set.Finite.induction_on with
      | empty => exact ⟨1, one_mem B, by simp⟩
      | insert _ _ ih =>
        obtain ⟨x, a, b, c⟩ := ih fun i m => u i (.inr m)
        obtain ⟨y, d, e, f⟩ := u _ (.inl rfl)
        exact ⟨x * y, mul_mem a d, Set.forall_mem_insert.2 ⟨by simp [e], fun i m => by simp [b i m]⟩, by simp [c, f]⟩
    obtain ⟨y, y1, y2⟩ := s j (π j (ρ g))
    exact ⟨b + (y - b) * x, add_mem o (mul_mem (sub_mem y1 o) x1), Set.forall_mem_insert.2 ⟨by simp [x3, y2], fun i m => by simp [x2 i m, h i m]⟩⟩
omit nb in
def unS (B : Subring R) (ρ : Γ →* R) {E : Type} [Ring E] (q : R →+* E) : Subgroup Γ where
  carrier := {g | q (ρ g) ∈ B.map q ∧ q (ρ g⁻¹) ∈ B.map q}
  mul_mem' a b := ⟨by rw [map_mul, map_mul]; exact mul_mem a.1 b.1, by rw [mul_inv_rev, map_mul, map_mul]; exact mul_mem b.2 a.2⟩
  one_mem' := by simpa using ⟨1, one_mem B, map_one q⟩
  inv_mem' a := ⟨a.2, by rw [inv_inv]; exact a.1⟩
theorem commutator_unS_le {E E' : Type} [Ring E] [Ring E'] (q : R →+* E) (q' : R →+* E') (z : ∀ x y, q x = 0 → q y = 0 → q' (x * y) = 0) : ⁅unS B ρ q, unS B ρ q⁆ ≤ unS B ρ q' := by
  suffices ∀ g ∈ unS B ρ q, ∀ h ∈ unS B ρ q, q' (ρ ⁅g, h⁆) ∈ B.map q' from Subgroup.commutator_le.2 fun g a h b => ⟨this g a h b, by rw [commutatorElement_inv]; exact this h b g a⟩
  rintro g ⟨⟨b, b1, b2⟩, b', b3, b4⟩ h ⟨⟨c, c1, c2⟩, c', c3, c4⟩
  have i : ∀ g, ρ g⁻¹ * ρ g = 1 ∧ ρ g * ρ g⁻¹ = 1 := fun g => by simp [← map_mul]
  have j : ∀ g x, ρ g⁻¹ * (ρ g * x) = x ∧ ρ g * (ρ g⁻¹ * x) = x := fun g x => by simp [← mul_assoc, i]
  have u : q (b' * ρ g - 1) = 0 := by rw [map_sub, map_mul, b4, ← map_mul, (i g).1, sub_self]
  have w : q (c' * ρ h - 1) = 0 := by rw [map_sub, map_mul, c4, ← map_mul, (i h).1, sub_self]
  have n : q (1 - ρ g * c * ρ g⁻¹ * b * (b' * (ρ g * c' * ρ g⁻¹))) = 0 := by
    simp only [map_sub, map_mul q, b2, b4, c2, c4]
    simp only [← map_mul q, mul_assoc, j, i, one_mul, sub_self]
  have e : b' * (ρ g * c' * ρ g⁻¹) * ρ ⁅g, h⁆ = c' * (ρ h * b' * ρ h⁻¹) + ((b' * ρ g - 1) * (c' * ρ h - 1) - (c' * ρ h - 1) * (b' * ρ g - 1)) * (ρ g⁻¹ * ρ h⁻¹) := by
    simp only [commutatorElement_def, map_mul, mul_sub, sub_mul, mul_assoc, j, one_mul, mul_one]
    abel
  have m := mul_mem (nb g c c1) b1
  have m' := mul_mem b3 (nb g c' c3)
  generalize ρ g * c * ρ g⁻¹ * b = β at *
  generalize b' * (ρ g * c' * ρ g⁻¹) = β' at *
  refine ⟨(1 + (1 - β * β')) * β * (c' * (ρ h * b' * ρ h⁻¹)), mul_mem (mul_mem (add_mem (one_mem B) (sub_mem (one_mem B) (mul_mem m m'))) m) (mul_mem c3 (nb h b' b3)), ?_⟩
  replace e := congrArg q' e
  rw [map_add, map_mul q' (_ - _), map_sub, z _ _ u w, z _ _ w u, sub_self, zero_mul, add_zero] at e
  rw [map_mul, ← e, ← map_mul, show (1 + (1 - β * β')) * β * (β' * ρ ⁅g, h⁆) = ρ ⁅g, h⁆ - (1 - β * β') * (1 - β * β') * ρ ⁅g, h⁆ by noncomm_ring, map_sub, map_mul, z _ _ n n, zero_mul, sub_zero]
end
variable {C : Type} [Field C]
theorem jacobson_pow_eq_bot_of_finrank_le {A : Type} [Ring A] [Algebra C A] [FiniteDimensional C A] {n : ℕ} (h : finrank C A ≤ n) : Ring.jacobson A ^ (n + 1) = ⊥ := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨N, e⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  generalize Ring.jacobson A = J at *
  have st : ∀ k, J ^ (k + 1) = J ^ k → J ^ k = ⊥ := fun k o => by
    have : ∀ m, J ^ (k + m) = J ^ k := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [← add_assoc, Submodule.pow_succ, ih, ← Submodule.pow_succ, o]
    exact eq_bot_iff.2 ((this N).ge.trans ((Ideal.pow_le_pow_right (by omega)).trans e.le))
  have : ∀ k, J ^ k = ⊥ ∨ finrank C ((J ^ k).restrictScalars C) + k ≤ n := fun k => by
    induction k with
    | zero => exact .inr ((Submodule.finrank_le _).trans h)
    | succ k ih =>
      have l : J ^ (k + 1) ≤ J ^ k := Ideal.pow_le_pow_right k.le_succ
      by_cases o : J ^ k = ⊥
      · exact .inl (eq_bot_iff.2 (l.trans o.le))
      have := Submodule.finrank_lt_finrank_of_lt (s := (J ^ (k + 1)).restrictScalars C) (t := (J ^ k).restrictScalars C) (lt_of_le_of_ne l fun q => o (st k (Submodule.restrictScalars_injective C _ _ q)))
      have := ih.resolve_left o
      exact .inr (by omega)
  exact (this (n + 1)).resolve_right (by omega)
variable {Γ I : Type} [Group Γ] [Finite I] {A : I → Type} [∀ i, Ring (A i)] [∀ i, Algebra C (A i)] [∀ i, FiniteDimensional C (A i)] {n : ℕ} (h : ∀ i, finrank C (A i) ≤ n) (ρ : Γ →* ∀ i, A i)
include h
theorem derivedSeries_mem_subring_of_normalised {B : Subring (∀ i, A i)} (nb : ∀ g, ∀ b ∈ B, ρ g * b * ρ g⁻¹ ∈ B) (s : ∀ i e, ∃ b ∈ B, b i = e) {g} (m : g ∈ derivedSeries Γ (n + 1)) : ρ g ∈ B := by
  have := fun i => IsArtinianRing.of_finite C (A i)
  let q : ∀ k : ℕ, (∀ i, A i) →+* ∀ i, A i ⧸ Ring.jacobson (A i) ^ (k + 1) := fun k => RingHom.pi fun i => (Ideal.Quotient.mk _).comp (Pi.evalRingHom A i)
  have z : ∀ k x, q k x = 0 ↔ ∀ i, x i ∈ Ring.jacobson (A i) ^ (k + 1) := fun k x => funext_iff.trans (forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem)
  have b0 : ∀ g ∈ commutator Γ, q 0 (ρ g) ∈ B.map (q 0) := fun g m => by
    choose l D d _ _ e using fun i => IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A i ⧸ Ring.jacobson (A i))
    obtain ⟨b, o, k⟩ := exists_mem_map_eq_of_isSimpleRing_of_mem_commutator nb (Λ := Σ i, Fin (l i)) (fun a => ((Pi.evalRingHom _ a.2).comp (e a.1).some.toRingHom).comp ((Ideal.Quotient.mk _).comp (Pi.evalRingHom A a.1))) (fun a y => by
      obtain ⟨y, rfl⟩ := ((Function.surjective_eval a.2).comp ((e a.1).some.surjective.comp Ideal.Quotient.mk_surjective)) y
      obtain ⟨b, o, rfl⟩ := s a.1 y
      exact ⟨b, o, rfl⟩) m
    refine ⟨b, o, ?_⟩
    rw [← sub_eq_zero, ← map_sub, z]
    intro i
    rw [zero_add, Submodule.pow_one]
    exact Ideal.Quotient.eq.1 ((e i).some.injective (funext fun j => k ⟨i, j⟩))
  have k : ∀ k, derivedSeries Γ (k + 1) ≤ unS B ρ (q k) := fun k => by
    induction k with
    | zero => exact fun g m => ⟨b0 g m, b0 _ (inv_mem m)⟩
    | succ k ih => exact (Subgroup.commutator_mono ih ih).trans (commutator_unS_le nb _ _ fun x y a b => (z _ _).2 fun i => by
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul ((z _ _).1 a i) (Ideal.pow_le_self k.succ_ne_zero ((z _ _).1 b i)))
  obtain ⟨b, o, e⟩ := (k n m).1
  rw [← sub_eq_zero, ← map_sub, z] at e
  rwa [← show b = ρ g from funext fun i => sub_eq_zero.1 ((jacobson_pow_eq_bot_of_finrank_le (h i)).le (e i))]
theorem derivedSeries_mem_span_normal_image (M : Subgroup Γ) [M.Normal] (s : ∀ i g, ρ g i ∈ Submodule.span C ((ρ · i) '' M)) {g} (m : g ∈ derivedSeries Γ (n + 1)) : ρ g ∈ Submodule.span C (ρ '' M) := by
  let S : ∀ i, Subalgebra C (A i) := fun i => Algebra.adjoin C ((ρ · i) '' M)
  let σ : Γ →* ∀ i, S i := MonoidHom.pi fun i => ((Pi.evalMonoidHom A i).comp ρ).codRestrict (S i) fun g => Algebra.span_le_adjoin C _ (s i g)
  let v : (∀ i, S i) →ₐ[C] ∀ i, A i := AlgHom.pi fun i => (S i).val.comp (Pi.evalAlgHom C _ i)
  have := derivedSeries_mem_subring_of_normalised (C := C) (A := fun i => S i) (fun i => (S i).toSubmodule.finrank_le.trans (h i)) σ (B := (Algebra.adjoin C (σ '' M)).toSubring) (fun g b o => ?_) (fun i ⟨e, o⟩ => ?_) m
  · have k : v (σ g) ∈ (Algebra.adjoin C (σ '' M)).map v := ⟨_, this, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_image, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at k
    exact Submodule.span_mono (Submonoid.closure_le (S := M.toSubmonoid.map ρ) |>.2 le_rfl) k
  · induction o using Algebra.adjoin_induction with
    | mem _ o => obtain ⟨x, o, rfl⟩ := o; exact Algebra.subset_adjoin ⟨_, ‹M.Normal›.conj_mem x o g, by simp⟩
    | algebraMap c => rw [← Algebra.commutes, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]; exact algebraMap_mem (Algebra.adjoin C _) c
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | mul x y _ _ a b => convert mul_mem a b using 1; rw [mul_assoc _ (σ g⁻¹), ← mul_assoc (σ g⁻¹), ← mul_assoc (σ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]; simp only [mul_assoc]
  · have k : e ∈ (Algebra.adjoin C (σ '' M)).map ((S i).val.comp (Pi.evalAlgHom C _ i)) := by
      rw [AlgHom.map_adjoin, Set.image_image]
      exact o
    obtain ⟨b, u, rfl⟩ := k
    exact ⟨b, u, rfl⟩
theorem mem_span_image_of_mem_chain_succ (M : Subgroup Γ) [M.Normal] (D : ℕ → Subgroup Γ) (c : ∀ k, D (k + 1) ≤ ⁅D k, D k⁆) (l : M ≤ D 0) (s : ∀ i, ∀ g ∈ D 0, ρ g i ∈ Submodule.span C ((ρ · i) '' M)) {g} (m : g ∈ D (n + 1)) :
    ρ g ∈ Submodule.span C (ρ '' M) := by
  have k : ∀ k, D k ≤ (derivedSeries (D 0) k).map (D 0).subtype := fun k => by
    induction k with
    | zero => exact fun g m => ⟨⟨g, m⟩, trivial, rfl⟩
    | succ k ih => exact (c k).trans ((Subgroup.commutator_mono ih ih).trans (Subgroup.map_commutator _ _ _).ge)
  obtain ⟨g, o, rfl⟩ := k _ m
  refine Submodule.span_mono ?_ (derivedSeries_mem_span_normal_image h (ρ.comp (D 0).subtype) (M.subgroupOf (D 0)) (fun i g => Submodule.span_mono ?_ (s i g g.2)) o)
  · rintro _ ⟨x, u, rfl⟩
    exact ⟨x, u, rfl⟩
  · rintro _ ⟨x, u, rfl⟩
    exact ⟨⟨x, l u⟩, u, rfl⟩
end ProPGrothendieck.VirtuallySolubleAction

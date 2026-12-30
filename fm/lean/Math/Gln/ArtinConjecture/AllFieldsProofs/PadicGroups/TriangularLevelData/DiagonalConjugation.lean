import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.CompactOpen
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Contraction
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData

section local_
variable {K : Type} [Field K] {N : ℕ}

theorem conj_diag (a n : GL (Fin N) K) (d : Fin N → K) (ha : a.val = diagonal d) :
    (a * n * a⁻¹).val.BlockTriangular id ∧ (∀ j, (a * n * a⁻¹).val j j = 1) ↔
      n.val.BlockTriangular id ∧ ∀ j, n.val j j = 1 := by
  have hd : ∀ i, d i ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
    rw [ha, det_diagonal, IsUnit.prod_iff] at h
    exact fun i => (h i (Finset.mem_univ i)).ne_zero
  have e : ∀ i j, (a * n * a⁻¹).val i j * d j = d i * n.val i j := fun i j => by
    have h1 := congrArg (fun g : GL (Fin N) K => g.val i j) (inv_mul_cancel_right (a * n) a)
    generalize a * n * a⁻¹ = X at h1 ⊢
    simp only [Units.val_mul, ha, mul_diagonal, diagonal_mul] at h1
    exact h1
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have h := e i j
      rw [h0 hij, zero_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (hd i)
    · have h := e j j
      rw [h1, one_mul] at h
      exact mul_left_cancel₀ (hd j) (by rw [mul_one]; exact h.symm)
  · rintro ⟨h0, h1⟩
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have h := e i j
      rw [h0 hij, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hd j)
    · have h := e j j
      rw [h1, mul_one] at h
      exact mul_right_cancel₀ (hd j) (by rw [one_mul]; exact h)

theorem pow_diag (T : GL (Fin N) K) (q : K) (hT : T.val = diagonal fun i : Fin N => q ^ ((i : ℕ) + 1)) (l : ℕ) :
    (T ^ l).val = diagonal fun i : Fin N => (q ^ ((i : ℕ) + 1)) ^ l := by
  rw [Units.val_pow_eq_pow_val, hT, diagonal_pow]; rfl

theorem conj_up (T c : GL (Fin N) K) (q : K) (hq : q ≠ 0) (hT : T.val = diagonal fun i : Fin N => q ^ ((i : ℕ) + 1))
    (h0 : c.val.BlockTriangular id) (h1 : ∀ j, c.val j j = 1) (l : ℕ) (i j : Fin N) :
    ((T ^ l)⁻¹ * c * T ^ l).val i j = if i = j then 1 else (q ^ l) ^ Nat.dist i j * c.val i j := by
  have hm : T ^ l * ((T ^ l)⁻¹ * c * T ^ l) = c * T ^ l := by group
  have h2 := congrArg (fun g : GL (Fin N) K => g.val i j) hm
  generalize (T ^ l)⁻¹ * c * T ^ l = X at h2 ⊢
  simp only [Units.val_mul, pow_diag T q hT l, diagonal_mul, mul_diagonal] at h2
  refine mul_left_cancel₀ (pow_ne_zero l (pow_ne_zero ((i : ℕ) + 1) hq)) (h2.trans ?_)
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from hij.le)
    simp only [if_neg hij.ne, hk, Nat.dist_eq_sub_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    ring
  · simp [h1]
  · simp [if_neg hij.ne', h0 hij]

theorem conj_low (T c : GL (Fin N) K) (q : K) (hq : q ≠ 0) (hT : T.val = diagonal fun i : Fin N => q ^ ((i : ℕ) + 1))
    (h0 : ∀ i j, i < j → c.val i j = 0) (h1 : ∀ j, c.val j j = 1) (l : ℕ) (i j : Fin N) :
    (T ^ l * c * (T ^ l)⁻¹).val i j = if i = j then 1 else (q ^ l) ^ Nat.dist i j * c.val i j := by
  have h2 := congrArg (fun g : GL (Fin N) K => g.val i j) (inv_mul_cancel_right (T ^ l * c) (T ^ l))
  generalize T ^ l * c * (T ^ l)⁻¹ = X at h2 ⊢
  simp only [Units.val_mul, pow_diag T q hT l, diagonal_mul, mul_diagonal] at h2
  refine mul_right_cancel₀ (pow_ne_zero l (pow_ne_zero ((j : ℕ) + 1) hq)) (h2.trans ?_)
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [if_neg hij.ne, h0 i j hij]
  · simp [h1]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) ≤ i from hij.le)
    simp only [if_neg hij.ne', hk, Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    ring

end local_

variable {E : Type} [Field E] [NumberField E] {N p : ℕ}

theorem eq_offDiagScaling_of_components (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (c g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (h : ∀ w i j, (ArithmeticGroupCohomology.localComponentGL w g).val i j = if i = j then 1 else AutomorphicRepresentationsGL.ev w y ^ Nat.dist i j * (ArithmeticGroupCohomology.localComponentGL w c).val i j) :
    g.val = scale₃ y c.val := by
  refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => ?_
  refine (h w i j).trans ?_
  show _ = AutomorphicRepresentationsGL.ev w (if i = j then 1 else y ^ Nat.dist i j * c.val i j)
  rw [apply_ite (AutomorphicRepresentationsGL.ev w), map_one, map_mul, map_pow]
  rfl

theorem off_place {w : Pl E} (s : Fv E w) (T c : GL (Fin N) (Fv E w)) (hT : T = 1) (hc : c = 1) (i j : Fin N) :
    (T * c * T⁻¹).val i j = (if i = j then 1 else s ^ Nat.dist i j * c.val i j) ∧
      (T⁻¹ * c * T).val i j = if i = j then 1 else s ^ Nat.dist i j * c.val i j := by
  subst hT hc
  by_cases h : i = j <;> simp [h, one_apply]

theorem conj_global_up [Fact p.Prime] (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hx : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → AutomorphicRepresentationsGL.ev w x = (p : Fv E w)))
    (t c : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (ht : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
        (ArithmeticGroupCohomology.localComponentGL w t).val = diagonal (fun j : Fin N => (p : Fv E w) ^ ((j : ℕ) + 1))) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1))
    (hc : ∀ w : Pl E,
      ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w c).val.BlockTriangular id ∧ ∀ j, (ArithmeticGroupCohomology.localComponentGL w c).val j j = 1) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w c = 1)) (l : ℕ) :
    ((t ^ l)⁻¹ * c * t ^ l).val = scale₃ (x ^ l) c.val := by
  refine eq_offDiagScaling_of_components _ _ _ fun w i j => ?_
  rw [map_mul, map_mul, map_inv, map_pow, map_pow]
  by_cases h : (p : 𝓞 E) ∈ w.asIdeal
  · rw [hx w h]
    exact conj_up _ _ _ (p_ne w) ((ht w).1 h) ((hc w).1 h).1 ((hc w).1 h).2 l i j
  · exact (off_place _ _ _ (by rw [(ht w).2 h, one_pow]) ((hc w).2 h) i j).2

theorem conj_global_low [Fact p.Prime] (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hx : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → AutomorphicRepresentationsGL.ev w x = (p : Fv E w)))
    (t c : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (ht : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
        (ArithmeticGroupCohomology.localComponentGL w t).val = diagonal (fun j : Fin N => (p : Fv E w) ^ ((j : ℕ) + 1))) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1))
    (hc : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
        (∀ i j : Fin N, i < j → (ArithmeticGroupCohomology.localComponentGL w c).val i j = 0) ∧ ∀ j, (ArithmeticGroupCohomology.localComponentGL w c).val j j = 1) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w c = 1)) (l : ℕ) :
    (t ^ l * c * (t ^ l)⁻¹).val = scale₃ (x ^ l) c.val := by
  refine eq_offDiagScaling_of_components _ _ _ fun w i j => ?_
  rw [map_mul, map_mul, map_inv, map_pow, map_pow]
  by_cases h : (p : 𝓞 E) ∈ w.asIdeal
  · rw [hx w h]
    exact conj_low _ _ _ (p_ne w) ((ht w).1 h) ((hc w).1 h).1 ((hc w).1 h).2 l i j
  · exact (off_place _ _ _ (by rw [(ht w).2 h, one_pow]) ((hc w).2 h) i j).1

end ArtinAllFieldsLemmas.TriangularLevelData

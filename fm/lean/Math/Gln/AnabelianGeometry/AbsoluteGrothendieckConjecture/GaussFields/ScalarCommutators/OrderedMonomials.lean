import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.OrderedMonomialsStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.KummerHilbert90

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem pow_mul_pow_of_central_commutator {R : Type*} [Monoid R] {x y c : R} (hc : ∀ z : R, c * z = z * c)
    (h : x * y = c * (y * x)) (a b : ℕ) : x ^ a * y ^ b = c ^ (a * b) * (y ^ b * x ^ a) := by
  have hcp : ∀ (k : ℕ) (z : R), c ^ k * z = z * c ^ k := fun k z =>
    ((show Commute c z from hc z).pow_left k).eq
  have h1 : ∀ b : ℕ, x * y ^ b = c ^ b * (y ^ b * x) := by
    intro b
    induction b with
    | zero => simp
    | succ n ih =>
      calc x * y ^ (n + 1) = (x * y ^ n) * y := by rw [pow_succ, mul_assoc]
        _ = c ^ n * (y ^ n * (x * y)) := by rw [ih]; simp only [mul_assoc]
        _ = c ^ n * (y ^ n * (c * (y * x))) := by rw [h]
        _ = c ^ n * (c * (y ^ n * (y * x))) := by
          rw [← mul_assoc (y ^ n) c, ← hc (y ^ n), mul_assoc]
        _ = c ^ (n + 1) * (y ^ (n + 1) * x) := by
          rw [pow_succ, pow_succ]; simp only [mul_assoc]
  induction a with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * y ^ b = x ^ n * (x * y ^ b) := by rw [pow_succ, mul_assoc]
      _ = x ^ n * (c ^ b * (y ^ b * x)) := by rw [h1]
      _ = c ^ b * ((x ^ n * y ^ b) * x) := by
        rw [← mul_assoc (x ^ n), ← hcp b (x ^ n)]; simp only [mul_assoc]
      _ = c ^ b * (c ^ (n * b) * (y ^ b * x ^ n) * x) := by rw [ih]
      _ = c ^ ((n + 1) * b) * (y ^ b * x ^ (n + 1)) := by
        rw [pow_succ x n, show (n + 1) * b = n * b + b by ring, pow_add c]
        simp only [mul_assoc]
        rw [← mul_assoc (c ^ b) (c ^ (n * b)), ← pow_add, ← mul_assoc (c ^ (n * b)) (c ^ b),
          ← pow_add, add_comm]

theorem prod_ofFn_mul_of_central_commutator {R : Type*} [Monoid R] {w : R} (hw : ∀ z : R, w * z = z * w) :
    ∀ (n : ℕ) (f : Fin n → R) (e : Fin n → ℕ) (y : R), (∀ i, f i * y = w ^ e i * (y * f i)) →
      (List.ofFn f).prod * y = w ^ (∑ i, e i) * (y * (List.ofFn f).prod) := by
  have hwp : ∀ (k : ℕ) (z : R), w ^ k * z = z * w ^ k := fun k z =>
    ((show Commute w z from hw z).pow_left k).eq
  intro n
  induction n with
  | zero => intro f e y _; simp
  | succ n ih =>
    intro f e y hf
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, mul_assoc,
      ih (fun i => f i.succ) (fun i => e i.succ) y (fun i => hf i.succ),
      ← mul_assoc (f 0), ← hwp _ (f 0), mul_assoc, ← mul_assoc (f 0), hf 0]
    simp only [← mul_assoc]
    rw [← pow_add, add_comm]

theorem orderedMonomialMulFormula_holds : orderedMonomialMulFormula := by
  intro h q R _
  induction h with
  | zero =>
    intro V w ψ _ _ _ _ _ a b
    simp [orderedMonomial, lowerTriangularBilinForm]
  | succ n ih =>
    intro V w ψ hq hwq hw hVq hrel a b
    have : NeZero q := ⟨hq.ne'⟩
    have hwp : ∀ (k : ℕ) (z : R), w ^ k * z = z * w ^ k := fun k z =>
      ((show Commute w z from hw z).pow_left k).eq
    have hsplit : ∀ c : Fin (n + 1) → ZMod q,
        orderedMonomial V c = V 0 ^ (c 0).val * orderedMonomial (fun i : Fin n => V i.succ) (fun i => c i.succ) := by
      intro c
      simp [orderedMonomial, List.ofFn_succ]
    have hB : lowerTriangularBilinForm ψ a b = (∑ i : Fin n, ψ i.succ 0 * a i.succ * b 0) +
        lowerTriangularBilinForm (fun i l : Fin n => ψ i.succ l.succ) (fun i => a i.succ) (fun i => b i.succ) := by
      simp only [lowerTriangularBilinForm, Fin.sum_univ_succ]
      simp [Fin.succ_pos, Fin.succ_lt_succ_iff, Finset.sum_add_distrib]
    have hcomm := prod_ofFn_mul_of_central_commutator hw n (fun i => V i.succ ^ (a i.succ).val)
      (fun i => (ψ i.succ 0).val * ((a i.succ).val * (b 0).val)) (V 0 ^ (b 0).val)
      (fun i => by
        rw [pow_mul_pow_of_central_commutator (fun z => hwp _ z) (hrel i.succ 0 (Fin.succ_pos i)), ← pow_mul])
    have ih' := ih (fun i => V i.succ) w (fun i l : Fin n => ψ i.succ l.succ) hq hwq hw
      (fun i => hVq _) (fun i l hli => hrel _ _ (Fin.succ_lt_succ_iff.mpr hli))
      (fun i => a i.succ) (fun i => b i.succ)
    have e0 : V 0 ^ ((a + b) 0).val = V 0 ^ ((a 0).val + (b 0).val) :=
      pow_zmod_val_eq_of_natCast_eq (hVq 0) _ _ (by push_cast; simp)
    have eB : w ^ (lowerTriangularBilinForm ψ a b).val = w ^ ((∑ i : Fin n, (ψ i.succ 0).val * ((a i.succ).val *
        (b 0).val)) + (lowerTriangularBilinForm (fun i l : Fin n => ψ i.succ l.succ) (fun i => a i.succ)
          (fun i => b i.succ)).val) :=
      pow_zmod_val_eq_of_natCast_eq hwq _ _ (by rw [hB]; push_cast; simp [mul_assoc])
    have hab : (fun i : Fin n => (a + b) i.succ) = (fun i => a i.succ) + (fun i => b i.succ) := rfl
    have hmove : ∀ (k : ℕ) (x y : R), x * (w ^ k * y) = w ^ k * (x * y) := by
      intro k x y
      rw [← mul_assoc, ← hwp k x, mul_assoc]
    rw [hsplit a, hsplit b, hsplit (a + b), e0, eB, hab]
    have hcomm' : (orderedMonomial (fun i : Fin n => V i.succ) fun i => a i.succ) * V 0 ^ (b 0).val =
        (w ^ ∑ i : Fin n, (ψ i.succ 0).val * ((a i.succ).val * (b 0).val)) *
          (V 0 ^ (b 0).val * orderedMonomial (fun i : Fin n => V i.succ) fun i => a i.succ) := hcomm
    calc (V 0 ^ (a 0).val * orderedMonomial (fun i : Fin n => V i.succ) fun i => a i.succ) *
          (V 0 ^ (b 0).val * orderedMonomial (fun i : Fin n => V i.succ) fun i => b i.succ)
        = V 0 ^ (a 0).val * (((orderedMonomial (fun i : Fin n => V i.succ) fun i => a i.succ) *
            V 0 ^ (b 0).val) * orderedMonomial (fun i : Fin n => V i.succ) fun i => b i.succ) := by
          simp only [mul_assoc]
      _ = V 0 ^ (a 0).val * (((w ^ ∑ i : Fin n, (ψ i.succ 0).val * ((a i.succ).val * (b 0).val)) *
            (V 0 ^ (b 0).val * orderedMonomial (fun i : Fin n => V i.succ) fun i => a i.succ)) *
            orderedMonomial (fun i : Fin n => V i.succ) fun i => b i.succ) := by rw [hcomm']
      _ = (w ^ ∑ i : Fin n, (ψ i.succ 0).val * ((a i.succ).val * (b 0).val)) *
            ((V 0 ^ (a 0).val * V 0 ^ (b 0).val) * ((orderedMonomial (fun i : Fin n => V i.succ)
              fun i => a i.succ) * orderedMonomial (fun i : Fin n => V i.succ) fun i => b i.succ)) := by
          simp only [mul_assoc]
          rw [hmove]
      _ = _ := by
          rw [ih', hmove, pow_add w, ← pow_add (V 0)]
          simp only [mul_assoc]

theorem orderedMonomialCocycleFormula_holds : orderedMonomialCocycleFormula := by
  intro h q R G _ _ V w ψ P S hq hwq hw hVq hrel hP hS σ τ
  have hSV : ∀ (g : G) (a : Fin h → ZMod q), S g * orderedMonomial V a = orderedMonomial V a * S g := by
    intro g a
    refine (Commute.list_prod_right _ _ fun x hx => ?_).eq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (show Commute (S g) (V i) from hS g i).pow_right _
  rw [hP, map_mul]
  calc orderedMonomial V (P σ) * S σ * (orderedMonomial V (P τ) * S τ)
      = orderedMonomial V (P σ) * (S σ * orderedMonomial V (P τ)) * S τ := by simp only [mul_assoc]
    _ = (orderedMonomial V (P σ) * orderedMonomial V (P τ)) * (S σ * S τ) := by rw [hSV]; simp only [mul_assoc]
    _ = _ := by rw [orderedMonomialMulFormula_holds h q R V w ψ hq hwq hw hVq hrel]; simp only [mul_assoc]

end AbsoluteGrothendieck.GaussFields.ScalarCommutators

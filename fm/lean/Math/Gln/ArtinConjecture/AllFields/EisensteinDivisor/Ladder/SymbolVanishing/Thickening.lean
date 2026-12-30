import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EisensteinLadder.SymbolVanishing
open Gal IsLocalRing Function
variable {p n m : ℕ} {O R B : Type} [CommRing O] [CommRing R] [CommRing B] {t : Fin (n + 1) → R} (t0 : t (.last n) = 0)
include t0

theorem cst_out {i k} (a : i ≠ Fin.last _) (b : k ≠ Fin.last _) : Gal.cst t i (.last _) k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (.last n)) ((if_pos (by have := Fin.val_lt_last a; have := Fin.val_lt_last b; simp only [Fin.val_last]; omega)).trans t0)

theorem cst_in {i} (a : i ≠ Fin.last _) : Gal.cst t (.last _) i (.last _) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (.last n)) ((if_pos (by have := Fin.val_lt_last a; simp only [Fin.val_last]; omega)).trans t0)

theorem edge_orderMul (x y) : edge true (triangularAlgebraMul t x y) = triangularAlgebraMul t (edge true x) y + triangularAlgebraMul t x (edge true y) := by
  ext i k
  simp only [edge, Matrix.add_apply, Matrix.of_apply, orderMul_apply, ← Finset.sum_add_distrib, if_true]
  rw [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i = .last _ <;> by_cases b : j = .last _ <;> by_cases c : k = .last _ <;> simp [a, b, c, cst_out t0, cst_in t0]

theorem algebraCommutator_opow {a y} {Δ : R} (h : algebraCommutator t a y = Δ • edge true y) (i) : algebraCommutator t a (opow t y i) = Δ • edge true (opow t y i) := by
  induction i with
  | zero => ext i k; by_cases e : i = k <;> simp [algebraCommutator, edge, e]
  | succ i ih =>
    rw [opow_succ, edge_orderMul t0, smul_add, ← smul_orderMul, ← orderMul_smul, ← h, ← ih]
    apply (Ot.of t).injective
    simp only [algebraCommutator, map_sub, map_add, Ot.of_algebraMul]
    noncomm_ring

omit t0 in
variable (t) in
def rho (y : Mat (n + 1) R) : Mat n R :=
  .of fun i j => (if i = j then y (.last _) (.last _) else 0) - Gal.cst t i.castSucc j.castSucc (.last _) * y i.castSucc j.castSucc

theorem exists_algebraCommutator_eq_det_smul (y) : ∃ a, algebraCommutator t a y = (rho t y).det • edge true y := by
  have h := (rho t y).mulVec_cramer fun i => y i.castSucc (.last _)
  generalize (rho t y).cramer _ = c, (rho t y).det = Δ at *
  refine ⟨.of fun i k => if k = .last _ then Fin.snoc (α := fun _ => R) c 0 i else 0, Matrix.ext fun i k => ?_⟩
  simp only [algebraCommutator, Matrix.sub_apply, orderMul_apply, Fin.sum_univ_castSucc (n := n + 1)]
  cases i using Fin.lastCases with
  | last => cases k using Fin.lastCases <;> simp [edge, cst_in t0]
  | cast i =>
    cases k using Fin.lastCases
    · simpa [edge, rho, Matrix.mulVec, dotProduct, sub_mul, mul_comm (c i)] using congrFun h i
    · simp [edge, cst_out t0]

theorem exists_generic (y : Mat (n + 1) R) : ∃ (y' a : Mat (n + 1) (Polynomial R)) (Δ : Polynomial R), Δ.Monic ∧ (∀ i k, (y' i k).eval 0 = y i k) ∧
    algebraCommutator (Polynomial.C ∘ t) a y' = Δ • edge true y' := by
  obtain ⟨a, h⟩ := exists_algebraCommutator_eq_det_smul (t := Polynomial.C ∘ t) (by simp [t0]) (.of fun i k => .C (y i k) + if i = .last _ ∧ k = .last _ then .X else 0)
  refine ⟨_, a, _, ?_, fun i k => by simp [apply_ite (Polynomial.eval (0 : R))], h⟩
  refine (congrArg (fun M : Mat n (Polynomial R) => M.det.Monic) (Matrix.ext fun i k => ?_)).mp (-rho t y).charpoly_monic
  by_cases e : i = k <;> simp [rho, e, map_cst]
  ring

omit t0 in
theorem rees [IsDomain B] [IsNoetherianRing B] (I : Ideal B) {d : B} (ne : d ≠ 0) : ∃ l : ℕ, ∀ s, d * s ∈ I ^ (l + 1) → s ∈ I := by
  obtain ⟨l, h⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {d})
  replace h := h (l + 1) l.le_succ
  simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at h
  refine ⟨l, fun s m => ?_⟩
  obtain ⟨x, i, e⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right (h.le ⟨m, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩))
  rwa [← mul_left_cancel₀ ne ((mul_comm _ _).trans e)]

variable [IsLocalRing R] [IsArtinianRing R] [Algebra O R]

omit t0 in
theorem exists_quot [IsDomain B] [IsNoetherianRing B] [Algebra O B] (g : B →ₐ[O] R) (su : Surjective g) {d : B} (ne : d ≠ 0) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsArtinianRing C) (_ : Algebra O C) (f : C →ₐ[O] R) (q : B →+* C),
      (∀ x, f (q x) = g x) ∧ ∀ s, q d * s = 0 → f s = 0 := by
  obtain ⟨l, h⟩ := rees (RingHom.ker g) ne
  let J := RingHom.ker g ^ (l + 1)
  let f := Ideal.Quotient.liftₐ J g fun _ m => Ideal.pow_le_self (I := RingHom.ker g) l.succ_ne_zero m
  have nil : ∀ x, f x = 0 → IsNilpotent x := Ideal.Quotient.mk_surjective.forall.2 fun x z =>
    ⟨l + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := RingHom.ker g) z _)⟩
  have := f.toRingHom.domain_nontrivial
  have k (x : B ⧸ J) : IsNilpotent x ↔ ¬ IsUnit x := ⟨(·.not_isUnit), fun n => by
    by_cases u : IsUnit (f x)
    · obtain ⟨z, e⟩ := su.exists.1 u.exists_right_inv
      have := (nil (x * Ideal.Quotient.mk J z - 1) (by rw [map_sub, map_mul, map_one]; exact sub_eq_zero.2 e)).isUnit_add_one
      rw [sub_add_cancel] at this
      exact (n (isUnit_of_mul_isUnit_left this)).elim
    · obtain ⟨j, e⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 u
      exact (nil (x ^ j) (by rwa [map_pow])).of_pow⟩
  obtain ⟨_, _⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (B ⧸ J)).out 3 1 rfl rfl).1 k
  exact ⟨B ⧸ J, inferInstance, ‹_›, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero, inferInstance, f, Ideal.Quotient.mk J, fun _ => rfl,
    Ideal.Quotient.mk_surjective.forall.2 fun s z => h s (Ideal.Quotient.eq_zero_iff_mem.1 z)⟩

theorem exists_ring [IsNoetherianRing O] [IsDomain O] [CharZero O] (res : Surjective ((residue R).comp (algebraMap O R))) (y₀ : Mat (n + 1) R) (hm : 0 < m) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsArtinianRing C) (_ : Algebra O C) (f : C →ₐ[O] R) (t' : _) (y : Mat (n + 1) C) (Δ : C) (a : _),
      Surjective f ∧ f ∘ t' = t ∧ y.map f = y₀ ∧ t' (.last n) = 0 ∧ algebraCommutator t' a y = Δ • edge true y ∧ ∀ s, m * Δ * s = 0 → f s = 0 := by
  have : Module.Finite O (R ⧸ maximalIdeal R) := .of_surjective (Algebra.linearMap O _) res
  have : Module.Finite O R := Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.mkₐ O (maximalIdeal R)) Ideal.Quotient.mk_surjective
    (fun x z => Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 (Ideal.Quotient.eq_zero_iff_mem.1 z)) (IsNoetherian.noetherian _)
  obtain ⟨B, _, _, _, _, _, g, su⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B) (_ : CharZero B) (_ : Algebra O B) (g : B →ₐ[O] R), Surjective g :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType O R)).elim fun r h =>
      ⟨MvPolynomial (Fin r) O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h⟩
  have (x : R) : ∃ z, g z = x ∧ (x = 0 → z = 0) := by by_cases h : x = 0 <;> simp [h, su x]
  choose s e z using this
  obtain ⟨y, a, Δ, mo, ey, h⟩ := exists_generic (t := s ∘ t) (z _ t0) (y₀.map s)
  obtain ⟨C, _, _, _, _, f, q, k, ann⟩ := exists_quot (g.comp ((Polynomial.aeval (R := B) (0 : B)).restrictScalars O)) (fun x => ⟨.C (s x), by simp [e]⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') mo.ne_zero)
  refine ⟨C, ‹_›, ‹_›, ‹_›, ‹_›, f, q ∘ Polynomial.C ∘ s ∘ t, y.map q, q Δ, a.map q, fun x => ⟨q (.C (s x)), by simp [k, e]⟩, by ext; simp [k, e],
    by ext; simp [k, ey, e], by simp [z _ t0], ?_, by simpa using ann⟩
  rw [algebraCommutator, ← map_orderMul, ← map_orderMul, ← Matrix.map_sub _ (map_sub q), ← algebraCommutator, h]
  ext; simp [edge, apply_ite q]

end ArtinAllFields.EisensteinLadder.SymbolVanishing

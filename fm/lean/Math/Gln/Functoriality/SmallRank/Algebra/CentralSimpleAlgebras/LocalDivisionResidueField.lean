import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue

open Polynomial

namespace DefiniteUnitaryGroup
section
variable (D : Type) [NormedDivisionRing D] [IsUltrametricDist D]

def closedUnitBallSubring₉ : Subring D where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

structure Res (κ : Type) [Field κ] where
  red : closedUnitBallSubring₉ D →+* κ
  surj : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ ‖(x : D)‖ < 1

variable {D}
theorem norm_coe_closedUnitBallSubring_le_one (x : closedUnitBallSubring₉ D) : ‖(x : D)‖ ≤ 1 := x.2

theorem Res.ne {κ : Type} [Field κ] (ρ : Res D κ) {x : closedUnitBallSubring₉ D} : ρ.red x ≠ 0 ↔ ‖(x : D)‖ = 1 := by
  rw [Ne, ρ.ker, not_lt]
  exact ⟨fun h => (norm_coe_closedUnitBallSubring_le_one x).antisymm h, fun h => h.ge⟩

theorem Res.eq {κ : Type} [Field κ] (ρ : Res D κ) {x y : closedUnitBallSubring₉ D} :
    ρ.red x = ρ.red y ↔ ‖(x : D) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ρ.ker]; rfl

variable (D) in
theorem exists_res [ProperSpace D] : ∃ (κ : Type) (_ : Field κ) (_ : Fintype κ), Nonempty (Res D κ) := by
  let I : Ideal (closedUnitBallSubring₉ D) :=
    { carrier := {x | ‖(x : D)‖ < 1}
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (norm_coe_closedUnitBallSubring_le_one c) (norm_nonneg _) hx }
  have hI : ∀ x, x ∈ I ↔ ‖(x : D)‖ < 1 := fun x => Iff.rfl
  have : I.IsTwoSided := ⟨fun {a} b ha => by
    rw [hI] at *
    rw [Subring.coe_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha (norm_coe_closedUnitBallSubring_le_one b)⟩
  have hk : ∀ x, Ideal.Quotient.mk I x = 0 ↔ ‖(x : D)‖ < 1 := fun x => Ideal.Quotient.eq_zero_iff_mem
  have : Nontrivial (closedUnitBallSubring₉ D ⧸ I) := ⟨1, 0, fun h => by simpa using (hk 1).1 h⟩
  have : NoZeroDivisors (closedUnitBallSubring₉ D ⧸ I) := ⟨fun {a b} h => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hk, Subring.coe_mul, norm_mul] at h
    rw [hk, hk]
    by_contra hn
    push Not at hn
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)⟩
  have : IsDomain (closedUnitBallSubring₉ D ⧸ I) := NoZeroDivisors.to_isDomain _
  obtain ⟨t, ht, hf, hc⟩ := (isCompact_closedBall (0 : D) 1).finite_cover_balls one_pos
  have := hf.to_subtype
  have : Finite (closedUnitBallSubring₉ D ⧸ I) := Finite.of_surjective
    (fun y : t => Ideal.Quotient.mk I ⟨y.1, mem_closedBall_zero_iff.1 (ht y.2)⟩) fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hc (show (a : D) ∈ _ by simpa using norm_coe_closedUnitBallSubring_le_one a))
      refine ⟨⟨y, hy⟩, Ideal.Quotient.eq.2 ?_⟩
      rw [hI]
      rwa [Metric.mem_ball', dist_eq_norm] at h
  let fl := (Finite.isDomain_to_isField (closedUnitBallSubring₉ D ⧸ I)).toField
  exact ⟨closedUnitBallSubring₉ D ⧸ I, fl, Fintype.ofFinite _,
    ⟨⟨Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, hk⟩⟩⟩

def cjD (z : Dˣ) : closedUnitBallSubring₉ D →+* closedUnitBallSubring₉ D where
  toFun t := ⟨z * t * (z⁻¹ : Dˣ), by
    change ‖_‖ ≤ 1
    rw [norm_mul, norm_mul, mul_right_comm, ← norm_mul]
    simpa using norm_coe_closedUnitBallSubring_le_one t⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add, add_mul]

theorem coe_unitBallConj (z : Dˣ) (t : closedUnitBallSubring₉ D) : (cjD z t : D) = z * t * (z⁻¹ : Dˣ) := rfl

theorem norm_unitBallConj (z : Dˣ) (t : closedUnitBallSubring₉ D) : ‖(cjD z t : D)‖ = ‖(t : D)‖ := by
  rw [coe_unitBallConj, norm_mul, norm_mul, mul_right_comm, ← norm_mul]; simp

end

variable {k : Type} (D : Type) [NontriviallyNormedField k] [IsUltrametricDist k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D]

def inc : closedUnitBallSubring₉ k →+* closedUnitBallSubring₉ D :=
  ((algebraMap k D).comp (closedUnitBallSubring₉ k).subtype).codRestrict _ fun a => by
    change ‖algebraMap k D a‖ ≤ 1
    rw [norm_algebraMap']; exact norm_coe_closedUnitBallSubring_le_one a

theorem inc_coe (a : closedUnitBallSubring₉ k) : (inc D a : D) = algebraMap k D a := rfl

variable {D}
theorem inc_comm (a : closedUnitBallSubring₉ k) (x : closedUnitBallSubring₉ D) : inc D a * x = x * inc D a :=
  Subtype.ext (Algebra.commutes (a : k) (x : D))

theorem exists_alg {F κ : Type} [Field F] [Field κ] (r : Res k F) (ρ : Res D κ) :
    ∃ φ : F →+* κ, ∀ a, ρ.red (inc D a) = φ (r.red a) :=
  ⟨r.red.liftOfSurjective r.surj ⟨ρ.red.comp (inc D), fun a ha => by
      rw [RingHom.mem_ker] at *
      rw [RingHom.comp_apply, ρ.ker, inc_coe, norm_algebraMap']
      exact (r.ker a).1 ha⟩,
    fun a => by rw [RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]; rfl⟩

noncomputable def evalUnitBallPolynomial (p : (closedUnitBallSubring₉ k)[X]) (x : closedUnitBallSubring₉ D) : closedUnitBallSubring₉ D := p.eval₂ (inc D) x

theorem coe_unitBallEval (p : (closedUnitBallSubring₉ k)[X]) (x : closedUnitBallSubring₉ D) :
    (evalUnitBallPolynomial p x : D) = aeval (x : D) (p.map (closedUnitBallSubring₉ k).subtype) := by
  rw [aeval_def, eval₂_map]
  exact hom_eval₂ p _ (closedUnitBallSubring₉ D).subtype x

theorem unitBallEval_add (p q : (closedUnitBallSubring₉ k)[X]) (x : closedUnitBallSubring₉ D) : evalUnitBallPolynomial (p + q) x = evalUnitBallPolynomial p x + evalUnitBallPolynomial q x := eval₂_add _ _

theorem unitBallEval_monomial (i) (a : closedUnitBallSubring₉ k) (x : closedUnitBallSubring₉ D) : evalUnitBallPolynomial (monomial i a) x = inc D a * x ^ i :=
  eval₂_monomial _ _

theorem commute_unitBallEval (p : (closedUnitBallSubring₉ k)[X]) (x : closedUnitBallSubring₉ D) : Commute x (evalUnitBallPolynomial p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [unitBallEval_add]; exact hp.add_right hq
  | monomial i a =>
    rw [unitBallEval_monomial]
    exact Commute.mul_right (inc_comm a x).symm ((Commute.refl x).pow_right i)

theorem pow_taylor {R : Type} [Ring R] {x h : R} (hc : Commute x h) (i : ℕ) :
    ∃ c, (x + h) ^ (i + 1) = x ^ (i + 1) + ((i : R) + 1) * x ^ i * h + c * h ^ 2 := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨c, e⟩ := ih
    refine ⟨((i : R) + 1) * x ^ i + c * x + c * h, ?_⟩
    have h1 : h * x = x * h := hc.eq.symm
    rw [pow_succ (x + h), e]
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc, h1, Nat.cast_add,
      Nat.cast_one]
    simp only [← mul_assoc h x, h1, mul_assoc]
    abel

theorem unitBallEval_taylor (p : (closedUnitBallSubring₉ k)[X]) {x h : closedUnitBallSubring₉ D} (hc : Commute x h) :
    ∃ c, evalUnitBallPolynomial p (x + h) = evalUnitBallPolynomial p x + evalUnitBallPolynomial p.derivative x * h + c * h ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hp⟩ := hp; obtain ⟨d, hq⟩ := hq
    refine ⟨c + d, ?_⟩
    simp only [derivative_add, unitBallEval_add, hp, hq, add_mul]; abel
  | monomial i a =>
    rcases i with _ | i
    · exact ⟨0, by simp [evalUnitBallPolynomial]⟩
    · obtain ⟨c, e⟩ := pow_taylor hc i
      refine ⟨inc D a * c, ?_⟩
      rw [derivative_monomial_succ, unitBallEval_monomial, unitBallEval_monomial, unitBallEval_monomial, e, map_mul, map_add, map_natCast,
        map_one]
      simp only [mul_add _ (_ + _), mul_add _ (x ^ _), mul_assoc]

variable {F κ : Type} [Field F] [Field κ] [Algebra F κ] (r : Res k F) (ρ : Res D κ)
  (hρ : ∀ a, ρ.red (inc D a) = algebraMap F κ (r.red a))
include hρ

theorem red_unitBallEval (p : (closedUnitBallSubring₉ k)[X]) (x : closedUnitBallSubring₉ D) :
    ρ.red (evalUnitBallPolynomial p x) = aeval (ρ.red x) (p.map r.red) := by
  rw [aeval_def, eval₂_map, evalUnitBallPolynomial, hom_eval₂]
  congr 1
  exact RingHom.ext hρ

theorem unitBallEval_leibniz_mod_maximalIdeal (hT : ∀ z t, ρ.red (cjD z t) = ρ.red t) (θ : closedUnitBallSubring₉ D) (y : D) (z : Dˣ)
    (hz : θ * y - y * θ = z) (p : (closedUnitBallSubring₉ k)[X]) : ∃ u : closedUnitBallSubring₉ D,
    evalUnitBallPolynomial p θ * y - y * evalUnitBallPolynomial p θ = u * z ∧ ρ.red u = aeval (ρ.red θ) (p.map r.red).derivative := by
  have hp : ∀ i : ℕ, ∃ u : closedUnitBallSubring₉ D, (θ : D) ^ i * y - y * θ ^ i = u * z ∧
      ρ.red u = i * ρ.red θ ^ (i - 1) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨u, h1, h2⟩ := ih
      refine ⟨θ * u + cjD z (θ ^ i), ?_, ?_⟩
      · rw [Subring.coe_add, coe_unitBallConj, add_mul, Units.inv_mul_cancel_right, Subring.coe_mul,
          mul_assoc _ _ (z : D), ← h1, ← hz, Subring.coe_pow, pow_succ']
        noncomm_ring
      · rw [map_add, hT, map_mul, h2, map_pow]
        rcases i with _ | i
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hp, hp'⟩ := hp; obtain ⟨d, hq, hq'⟩ := hq
    refine ⟨c + d, ?_, by simp [hp', hq']⟩
    rw [unitBallEval_add, Subring.coe_add, Subring.coe_add, add_mul c.1, ← hp, ← hq]
    noncomm_ring
  | monomial i a =>
    obtain ⟨u, h1, h2⟩ := hp i
    refine ⟨inc D a * u, ?_, ?_⟩
    · rw [unitBallEval_monomial, Subring.coe_mul, Subring.coe_mul, mul_assoc _ _ (z : D), ← h1, Subring.coe_pow,
        inc_coe, ← mul_assoc y, ← Algebra.commutes]
      noncomm_ring
    · rw [map_mul, h2, hρ, Polynomial.map_monomial, derivative_monomial, aeval_monomial]
      simp [mul_assoc]

end DefiniteUnitaryGroup

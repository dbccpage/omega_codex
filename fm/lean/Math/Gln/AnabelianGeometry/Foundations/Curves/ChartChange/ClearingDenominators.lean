import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

namespace IntegralClosureMembership
section I
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)

theorem mem_iff {u a : F} : a ∈ IntegralOverChart b u ↔ IsIntegral (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) a :=
  Iff.rfl

theorem of_closure {u z : F} (h : z ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) : z ∈ IntegralOverChart b u :=
  isIntegral_algebraMap (x := (⟨z, h⟩ : Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))))

theorem gen (u : F) : u ∈ IntegralOverChart b u := of_closure b (Subring.subset_closure (Set.mem_insert u _))

theorem const {u : F} {c : Ω} (hc : c ∈ b.O) : algebraMap Ω F c ∈ IntegralOverChart b u :=
  of_closure b (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩))

theorem add {u x y : F} (hx : x ∈ IntegralOverChart b u) (hy : y ∈ IntegralOverChart b u) : x + y ∈ IntegralOverChart b u := IsIntegral.add hx hy
theorem mul {u x y : F} (hx : x ∈ IntegralOverChart b u) (hy : y ∈ IntegralOverChart b u) : x * y ∈ IntegralOverChart b u := IsIntegral.mul hx hy
theorem neg {u x : F} (hx : x ∈ IntegralOverChart b u) : -x ∈ IntegralOverChart b u := IsIntegral.neg hx
theorem one (u : F) : (1 : F) ∈ IntegralOverChart b u := isIntegral_one
theorem zero (u : F) : (0 : F) ∈ IntegralOverChart b u := isIntegral_zero
theorem pow {u x : F} (hx : x ∈ IntegralOverChart b u) (n : ℕ) : x ^ n ∈ IntegralOverChart b u := IsIntegral.pow hx n

theorem closed {u z : F} (p : F[X]) (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ IntegralOverChart b u) (hz : p.eval z = 0) :
    z ∈ IntegralOverChart b u := by
  set R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
  let T : Subalgebra R F := integralClosure R F
  have hl : p ∈ Polynomial.lifts (algebraMap T F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  have hT : IsIntegral T z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact hz⟩
  exact isIntegral_trans z hT

theorem scale {u y e : F} (he : e ∈ IntegralOverChart b u) (hey : e * y ∈ IntegralOverChart b u) :
    ∀ a ∈ IntegralOverChart b y, ∃ N : ℕ, e ^ N * a ∈ IntegralOverChart b u := by
  let S : Subring F :=
    { carrier := {z | ∃ N : ℕ, e ^ N * z ∈ IntegralOverChart b u}
      mul_mem' := by
        rintro x z ⟨N, hN⟩ ⟨N', hN'⟩
        exact ⟨N + N', by rw [pow_add, show e ^ N * e ^ N' * (x * z) = (e ^ N * x) * (e ^ N' * z) by ring]; exact mul b hN hN'⟩
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one b u⟩
      add_mem' := by
        rintro x z ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨N + N', ?_⟩
        rw [show e ^ (N + N') * (x + z) = e ^ N' * (e ^ N * x) + e ^ N * (e ^ N' * z) by ring]
        exact add b (mul b (pow b he _) hN) (mul b (pow b he _) hN')
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero b u⟩
      neg_mem' := by
        rintro x ⟨N, hN⟩
        exact ⟨N, by rw [mul_neg]; exact neg b hN⟩ }
  have hle : Subring.closure (insert y (algebraMap Ω F '' (b.O : Set Ω))) ≤ S := by
    rw [Subring.closure_le]
    rintro z (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨1, by rw [pow_one]; exact hey⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact const b hc⟩
  have hS : ∀ z ∈ S, ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ e ^ N * z ∈ IntegralOverChart b u := by
    rintro z ⟨N, hN⟩ k
    refine ⟨N + k, Nat.le_add_left _ _, ?_⟩
    rw [pow_add, show e ^ N * e ^ k * z = e ^ k * (e ^ N * z) by ring]
    exact mul b (pow b he _) hN
  intro a ha
  obtain ⟨p, hpm, hp⟩ := ha
  let pF : F[X] := p.map (algebraMap _ F)
  have hcS : ∀ i, pF.coeff i ∈ S := by
    intro i
    rw [Polynomial.coeff_map]
    exact hle (p.coeff i).2
  have hcom : ∀ d : ℕ, ∃ N : ℕ, ∀ i ≤ d, e ^ N * pF.coeff i ∈ IntegralOverChart b u := by
    intro d
    induction d with
    | zero =>
      obtain ⟨N, -, hN⟩ := hS _ (hcS 0) 0
      exact ⟨N, fun i hi => by rw [Nat.le_zero.1 hi]; exact hN⟩
    | succ d ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'le, hN'⟩ := hS _ (hcS (d + 1)) N
      refine ⟨N', fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (d + 1) with h | h
      · have := hN i (Nat.lt_succ_iff.1 h)
        rw [show N' = (N' - N) + N by omega, pow_add, mul_assoc]
        exact mul b (pow b he _) this
      · rw [show i = d + 1 by omega]; exact hN'
  obtain ⟨N, hN⟩ := hcom pF.natDegree
  refine ⟨N, ?_⟩
  have hpFm : pF.Monic := by
    show (p.map (algebraMap _ F)).Monic
    exact Polynomial.Monic.map _ hpm
  refine closed b (pF.scaleRoots (e ^ N)) ((Polynomial.monic_scaleRoots_iff _).2 hpFm) ?_ ?_
  · intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases Nat.lt_or_ge i pF.natDegree with h | h
    · rw [show pF.natDegree - i = (pF.natDegree - i - 1) + 1 by omega, pow_succ, ← mul_assoc,
        show pF.coeff i * (e ^ N) ^ (pF.natDegree - i - 1) * e ^ N = (e ^ N * pF.coeff i) * (e ^ N) ^ (pF.natDegree - i - 1) by ring]
      exact mul b (hN i h.le) (pow b (pow b he _) _)
    · rcases Nat.lt_or_ge pF.natDegree i with h' | h'
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h', zero_mul]; exact zero b u
      · rw [show i = pF.natDegree by omega, Nat.sub_self, pow_zero, mul_one, hpFm.coeff_natDegree]
        exact one b u
  · have h0 : pF.eval₂ (RingHom.id F) a = 0 := by
      rw [Polynomial.eval₂_map]; exact hp
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id F) (s := e ^ N) h0
    simpa using this

end I
end IntegralClosureMembership

namespace IntegralClosureMembership
section J
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)

theorem lead {u x : F} (p : F[X]) (h1 : 1 ≤ p.natDegree) (hc : ∀ i, p.coeff i ∈ IntegralOverChart b u)
    (hz : p.eval x = 0) : p.leadingCoeff * x ∈ IntegralOverChart b u := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at h1
  refine closed b (integralNormalization p) (monic_integralNormalization hp0) ?_ ?_
  · intro i
    rw [integralNormalization_coeff]
    split_ifs
    · exact one b u
    · exact mul b (hc i) (pow b (hc p.natDegree) _)
  · have h := integralNormalization_eval₂_leadingCoeff_mul h1 (RingHom.id F) x
    have hz' : p.eval₂ (RingHom.id F) x = 0 := hz
    show (integralNormalization p).eval₂ (RingHom.id F) _ = 0
    rw [RingHom.id_apply] at h
    rw [h, hz', mul_zero]

theorem ev {u x : F} (q : Polynomial b.O) (hx : x ∈ IntegralOverChart b u) : q.eval₂ (ArtinSchreierPicard.up b.O) x ∈ IntegralOverChart b u := by
  induction q using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact const b a.2
  | add p q hp hq => rw [eval₂_add]; exact add b hp hq
  | monomial n a _ => rw [eval₂_mul, eval₂_C, eval₂_X_pow]; exact mul b (const b a.2) (pow b hx _)

end J
end IntegralClosureMembership
end PadicSections.G.LocalCurveModels

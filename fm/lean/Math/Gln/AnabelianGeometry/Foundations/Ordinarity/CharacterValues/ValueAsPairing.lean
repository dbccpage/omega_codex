import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.ConstantFunctions

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem characterValue_eq_pairing_key {q : ℕ} [IsAlgClosed k] [CharP k q] (hq : q.Prime) (hF : IsFunField k F)
    (hWR : WeilReciprocity₂.{u}) (hEx : ExistsPrincipalDivisor.{u} q) (hD1 : PlacesHaveDegreeOne.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u})
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (m : FrobeniusModel q k F) (N : ℕ)
    (e : PicardZero k F → PicardZero k F → k) (he : IsWeilPairingOfLevel N e) (D E B : HDiv k F)
    (hD0 : HDiv.push m.pi D ∈ DegreeZeroDivisors k F) (hB0 : HDiv.push m.pi B - B ∈ DegreeZeroDivisors k F)
    (hBd : B.deg = 0) (hER : m.IsRat E) (h f k₀ : F) (hh0 : h ≠ 0) (hf0 : f ≠ 0) (hk0 : k₀ ≠ 0)
    (hh : IsDivOf k F h (m.Q • D - HDiv.push m.pi D)) (hf : IsDivOf k F f (N • D))
    (hk : IsDivOf k F k₀ (N • B - E))
    (hED : ∀ V, E V ≠ 0 → D V = 0 ∧ HDiv.push m.pi D V = 0)
    (hBD : ∀ V, B V ≠ 0 → D V = 0 ∧ HDiv.push m.pi D V = 0) :
    DivisorValue h E = e (DegreeZeroClass ⟨_, hD0⟩) (DegreeZeroClass ⟨_, hB0⟩) := by
  have hER' : HDiv.push m.pi E = E := hER
  have hpB : ∀ V, HDiv.push m.pi B V ≠ 0 → HDiv.push m.pi D V = 0 := fun V hV => by
    rw [divisor_push_apply] at hV ⊢; exact (hBD _ hV).1
  have mem : ∀ (V : HPlace k F) {g : F}, V.1.valuation g = 1 → g ∈ V.1 := fun V _ hg =>
    (V.1.valuation_le_one_iff _).1 hg.le
  have off : ∀ V, (B V ≠ 0 ∨ E V ≠ 0) → D V = 0 ∧ HDiv.push m.pi D V = 0 := fun V hV =>
    hV.elim (hBD V) (hED V)
  have nBE : ∀ V, (N • B - E) V ≠ 0 → B V ≠ 0 ∨ E V ≠ 0 := fun V hV => by
    by_contra hc; simp only [not_or, not_not] at hc; apply hV; simp [hc.1, hc.2]
  have nB : ∀ V, (N • B) V ≠ 0 → B V ≠ 0 := fun V hV h0 => hV (by simp [h0])
  have uh : ∀ V, D V = 0 → HDiv.push m.pi D V = 0 → V.1.valuation h = 1 := fun V h1 h2 =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hh (by simp [h1, h2])
  have uf : ∀ V, D V = 0 → V.1.valuation f = 1 := fun V h1 =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hf (by simp [h1])
  have hPf : IsDivOf k F (m.pi.σ f) (N • HDiv.push m.pi D) := by
    have := isDivOf_map_push m.pi hf; rwa [map_nsmul] at this
  have hunitOffPush : ∀ V, HDiv.push m.pi D V = 0 → V.1.valuation (m.pi.σ f) = 1 := fun V h1 =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hPf (by simp [h1])
  have uk : ∀ V, B V = 0 → E V = 0 → V.1.valuation k₀ = 1 := fun V h1 h2 =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hk (by simp [h1, h2])
  have hPk : IsDivOf k F (m.pi.σ k₀) (N • HDiv.push m.pi B - E) := by
    have := isDivOf_map_push m.pi hk; rwa [map_sub, map_nsmul, hER'] at this
  have uPk : ∀ V, HDiv.push m.pi B V = 0 → E V = 0 → V.1.valuation (m.pi.σ k₀) = 1 :=
    fun V h1 h2 => valuation_eq_one_of_isDivOf_eq_zero (hU V) hPk (by simp [h1, h2])
  have hPkk : IsDivOf k F (m.pi.σ k₀ / k₀) (N • (HDiv.push m.pi B - B)) := by
    have e1 : N • (HDiv.push m.pi B - B) = (N • HDiv.push m.pi B - E) - (N • B - E) := by
      rw [smul_sub]; abel
    rw [e1]; exact isDivOf_div_sub₃ hPk hk
  have hu : IsDivOf k F (h ^ N * m.pi.σ f / f ^ m.Q) 0 := by
    have := isDivOf_div_sub₃ (isDivOf_mul_add₁₇ (isDivOf_pow_nsmul₁₀ hh N) hPf) (isDivOf_pow_nsmul₁₀ hf m.Q)
    have e2 : N • (m.Q • D - HDiv.push m.pi D) + N • HDiv.push m.pi D - m.Q • (N • D) = 0 := by
      rw [smul_sub, smul_comm m.Q N D]; abel
    rwa [e2] at this
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_eq_algebraMap_of_isDivOf_zero hq hEx hD1 hDP hF hU m.P0 hu
  have hfrobImageNeZero : m.pi.σ f ≠ 0 := by simpa using hf0
  have hhN : h ^ N = algebraMap k F c * (f ^ m.Q / m.pi.σ f) := by
    rw [← hc]; field_simp
  have mq : ∀ V, B V ≠ 0 → f ^ m.Q / m.pi.σ f ∈ V.1 := fun V hV => by
    rw [div_eq_mul_inv]
    exact V.1.mul_mem _ _ (V.1.pow_mem (mem V (uf V (hBD V hV).1)) _)
      (inv_mem_place_of_valuation_eq_one (hunitOffPush V (hBD V hV).2))
  have s1 : DivisorValue h E = DivisorValue h (N • B) * (DivisorValue h (N • B - E))⁻¹ := by
    have e3 : E = N • B + -(N • B - E) := by abel
    conv_lhs => rw [e3]
    rw [divisorValue_add hF (fun V hV => uh V (hBD V (nB V hV)).1 (hBD V (nB V hV)).2)
      (fun V hV => have h3 : (N • B - E) V ≠ 0 := fun h0 => hV (by rw [Finsupp.neg_apply, h0, neg_zero])
        uh V (off V (nBE V h3)).1 (off V (nBE V h3)).2),
      divisorValue_neg]
  have disj : Disjoint (m.Q • D - HDiv.push m.pi D).support (N • B - E).support :=
    Finset.disjoint_left.2 fun V h1 h2 => by
      rw [Finsupp.mem_support_iff] at h1 h2
      obtain ⟨a, b⟩ := off V (nBE V h2)
      exact h1 (by simp [a, b])
  have s2 : DivisorValue h (N • B - E) = DivisorValue k₀ (m.Q • D - HDiv.push m.pi D) :=
    divisorValue_weil_reciprocity hWR hF hU hh0 hk0 hh hk disj
  have s3 : DivisorValue h (N • B) = DivisorValue (m.pi.σ f) (HDiv.push m.pi B - B) := by
    rw [divisorValue_nsmul hF (fun V hV => uh V (hBD V hV).1 (hBD V hV).2) N,
      ← divisorValue_pow hF (fun V hV => mem V (uh V (hBD V hV).1 (hBD V hV).2)) N, hhN,
      divisorValue_mul hF (fun V _ => V.2.1 c) mq,
      divisorValue_algebraMap_of_deg_eq_zero hD1 hF hc0 hBd, one_mul,
      divisorValue_div hF (fun V hV => V.1.pow_mem (mem V (uf V (hBD V hV).1)) _)
        (fun V hV => hunitOffPush V (hBD V hV).2),
      divisorValue_pow hF (fun V hV => mem V (uf V (hBD V hV).1)),
      ← divisorValue_push_frobenius hF m (fun V hV => mem V (uf V (hBD V hV).1)),
      sub_eq_add_neg, divisorValue_add hF (fun V hV => hunitOffPush V (hpB V hV))
        (fun V hV => hunitOffPush V (hBD V (by simpa using hV)).2),
      divisorValue_neg, div_eq_mul_inv]
  have ukD : ∀ V, D V ≠ 0 → V.1.valuation k₀ = 1 := fun V hV =>
    uk V (by by_contra h0; exact hV (hBD V h0).1) (by by_contra h0; exact hV (hED V h0).1)
  have ukP : ∀ V, HDiv.push m.pi D V ≠ 0 → V.1.valuation k₀ = 1 := fun V hV =>
    uk V (by by_contra h0; exact hV (hBD V h0).2) (by by_contra h0; exact hV (hED V h0).2)
  have uPkP : ∀ V, HDiv.push m.pi D V ≠ 0 → V.1.valuation (m.pi.σ k₀) = 1 := fun V hV =>
    uPk V (by by_contra h0; exact hV (hpB V h0)) (by by_contra h0; exact hV (hED V h0).2)
  have nD : ∀ V, (m.Q • D) V ≠ 0 → D V ≠ 0 := fun V hV h0 => hV (by simp [h0])
  have s4 : DivisorValue k₀ (m.Q • D - HDiv.push m.pi D) =
      DivisorValue (m.pi.σ k₀ / k₀) (HDiv.push m.pi D) := by
    rw [sub_eq_add_neg, divisorValue_add hF (fun V hV => ukD V (nD V hV))
      (fun V hV => ukP V (by simpa using hV)), divisorValue_neg,
      divisorValue_nsmul hF ukD m.Q, ← divisorValue_push_frobenius hF m (fun V hV => mem V (ukD V hV)),
      divisorValue_div hF (fun V hV => mem V (uPkP V hV)) ukP, div_eq_mul_inv]
  have disj5 : Disjoint (HDiv.push m.pi D).support (HDiv.push m.pi B - B).support :=
    Finset.disjoint_left.2 fun V h1 h2 => by
      rw [Finsupp.mem_support_iff] at h1 h2
      by_cases hb : HDiv.push m.pi B V = 0
      · have hb2 : B V ≠ 0 := by intro h0; apply h2; simp [hb, h0]
        exact h1 (hBD V hb2).2
      · exact h1 (hpB V hb)
  have ev1 : IsValueOnDivisor (m.pi.σ f) (HDiv.push m.pi B - B) (DivisorValue (m.pi.σ f) (HDiv.push m.pi B - B)) :=
    evaluation_divisorValue hF fun V hV => hunitOffPush V (divisor_apply_eq_zero_of_disjoint_support disj5 hV)
  have ev2 : IsValueOnDivisor (m.pi.σ k₀ / k₀) (HDiv.push m.pi D) (DivisorValue (m.pi.σ k₀ / k₀) (HDiv.push m.pi D)) :=
    evaluation_divisorValue hF fun V hV => valuation_eq_one_of_isDivOf_eq_zero (hU V) hPkk (by
      rw [Finsupp.smul_apply, divisor_apply_eq_zero_of_disjoint_support disj5.symm hV, smul_zero])
  have hPk0 : m.pi.σ k₀ / k₀ ≠ 0 := div_ne_zero (by simpa using hk0) hk0
  have s5 := he ⟨_, hD0⟩ ⟨_, hB0⟩ (m.pi.σ f) (m.pi.σ k₀ / k₀) _ _ hfrobImageNeZero hPk0 hPf hPkk disj5 ev1 ev2
  rw [s1, s3, s2, s4, s5]
  exact (div_eq_mul_inv _ _).symm

end O
end PadicSections

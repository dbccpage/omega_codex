import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.ClosedSubring
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ChordFunctionCoeffsMem : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S'),
  (∀ j n, W.C.co (T.g W 0) j n ∈ S.C.A) ∧ ∀ j n, W.C.co (T.g W 1) j n ∈ S.C.B

theorem inverse_two_mul_eq_and_mem {l : ℕ} [Fact l.Prime] {K : Type} [CommRing K] (c : ℂ_[l] →+* K) (T : Subring K) (hc : ∀ s, c s ∈ T) (y z : K) (hz : z ∈ T)
    (hyz : y * z = 1) : Ring.inverse (2 * y) = c 2⁻¹ * z ∧ c 2⁻¹ * z ∈ T := by
  have h2 : (2 : K) * c 2⁻¹ = 1 := by
    rw [show (2 : K) = c 2 from (map_ofNat c 2).symm, ← map_mul, mul_inv_cancel₀ (two_ne_zero), map_one]
  have hu : (2 * y) * (c 2⁻¹ * z) = 1 := by linear_combination (2 * c 2⁻¹) * hyz + h2
  refine ⟨?_, T.mul_mem (hc _) hz⟩
  have hU : IsUnit (2 * y) := IsUnit.of_mul_eq_one _ hu
  calc Ring.inverse (2 * y) = Ring.inverse (2 * y) * ((2 * y) * (c 2⁻¹ * z)) := by rw [hu, mul_one]
    _ = c 2⁻¹ * z := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]

theorem logDerivativeSecondClause_of_coeffsMem (hg : ChordFunctionCoeffsMem) : LogDerivativeSecondClause := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w η hA hη γ
  have hg1 := (hg h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W).2
  have hL3 := h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  have hcB : ∀ s, S.C.c s ∈ S.C.B := fun s => ((hL3.2.1) s 1).2.1
  have hι : ∀ c, W.C.ι c ∈ S.C.B := by intro c; rw [W.ok.1]; exact hcB _
  have hπ := polar_coeff_h_mem_subring W.C S.C.B S.C.um.2.2.2 hι (T.g W 1) hg1 γ
  rw [hη 1 γ]
  have e1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  rw [e1]
  obtain ⟨z, hzB, hyz, -⟩ := T.sh.2.2.2.2.1
  obtain ⟨hinv, hinvB⟩ := inverse_two_mul_eq_and_mem S.C.c S.C.B hcB _ z hzB hyz
  rw [hinv]
  exact S.C.B.mul_mem (S.C.B.mul_mem (S.C.B.neg_mem hπ) (deriv_mem_B S.C _ T.sh.2.2.2.1)) hinvB

theorem polynomial_eval_mem_subring {l : ℕ} [Fact l.Prime] {K : Type} [CommRing K] (c : ℂ_[l] →+* K) (T : Subring K) (hc : ∀ s, c s ∈ T) (x : K) (hx : x ∈ T)
    (p : Polynomial ℂ_[l]) : p.eval₂ c x ∈ T := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact T.sum_mem fun i _ => T.mul_mem (hc _) (T.pow_mem hx _)

theorem legendre_cubic_bezout_derivative {l : ℕ} [Fact l.Prime] (la : ℂ_[l]) (h0 : la ≠ 0) (h1 : la ≠ 1) : ∃ p q : Polynomial ℂ_[l],
    p * ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C la)) +
    q * Polynomial.derivative ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C la)) = 1 := by
  have cop : ∀ u v : ℂ_[l], u ≠ v → IsCoprime (Polynomial.X - Polynomial.C u) (Polynomial.X - Polynomial.C v) :=
    fun u v h => Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hs := ((Polynomial.separable_X_sub_C (x := (0 : ℂ_[l]))).mul (Polynomial.separable_X_sub_C (x := (1 : ℂ_[l])))
    (cop 0 1 zero_ne_one)).mul (Polynomial.separable_X_sub_C (x := la)) (IsCoprime.mul_left (cop 0 la h0.symm) (cop 1 la h1.symm))
  exact hs

theorem logDerivativeThirdClause_of_coeffsMem (hg : ChordFunctionCoeffsMem) : LogDerivativeThirdClause := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w η hA hη γ x hx
  have hg0 := (hg h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W).1
  have hL3 := h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  have hL1 := (h1 r ℂ_[l] S.K S.C.toLr).2.1
  have hcA : ∀ s, S.C.c s ∈ S.C.A := fun s => ((hL3.2.1) s 1).1
  have hι : ∀ c, W.C.ι c ∈ S.C.A := by intro c; rw [W.ok.1]; exact hcA _
  have hπ := polar_coeff_h_mem_subring W.C S.C.A (isClosed_A_of_ck S.C) hι (T.g W 0) hg0 γ
  rw [hη 0 γ]
  have e0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [e0]
  set x0 := (T.p 0).1 with hx0
  set y0 := (T.p 0).2 with hy0
  set π := po (W.C.co (W.C.h (T.g W 0))) γ with hπdef
  have hx0A : x0 ∈ S.C.A := T.sh.2.1
  have hy0A : y0 ∈ S.C.A := T.sh.2.2.1
  have heq : y0 ^ 2 = x0 * (x0 - 1) * (x0 - S.C.c E.la.1) := (T.on 0).2.2.1
  obtain ⟨z, -, hyz, -⟩ := (T.on 0).2.2.2.1
  obtain ⟨hinv, -⟩ := inverse_two_mul_eq_and_mem S.C.c ⊤ (fun _ => Subring.mem_top _) y0 z (Subring.mem_top _) hyz
  rw [hinv]
  obtain ⟨c0, hj, hr⟩ := E.ok.2.2.2.2.1
  have hOk := E.ok.2.1.1
  have hla0 : (E.la.1 : ℂ_[l]) ≠ 0 := by
    intro h
    have : (c0 : Ω) = 0 := (map_eq_zero b.j).mp (hj.trans h)
    have : c0 = 0 := Subtype.ext this
    exact hOk.2.1 (by rw [← hr, this, map_zero])
  have hla1 : (E.la.1 : ℂ_[l]) ≠ 1 := by
    intro h
    have : (c0 : Ω) = 1 := b.j.injective (by rw [hj, map_one]; exact h)
    have : c0 = 1 := Subtype.ext this
    exact hOk.2.2 (by rw [← hr, this, map_one])
  obtain ⟨p, q, hpq⟩ := legendre_cubic_bezout_derivative (E.la.1 : ℂ_[l]) hla0 hla1
  generalize hfp : ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (E.la.1 : ℂ_[l]))) = fp at hpq
  have hF : fp.eval₂ S.C.c x0 = y0 ^ 2 := by rw [← hfp, heq]; simp
  have hF' : (Polynomial.derivative fp).eval₂ S.C.c x0
      = (x0 - 1) * (x0 - S.C.c E.la.1) + x0 * (x0 - S.C.c E.la.1) + x0 * (x0 - 1) := by
    rw [← hfp]; simp [Polynomial.derivative_mul]; ring
  have hev : p.eval₂ S.C.c x0 * y0 ^ 2 + q.eval₂ S.C.c x0 * ((x0 - 1) * (x0 - S.C.c E.la.1) + x0 * (x0 - S.C.c E.la.1) + x0 * (x0 - 1)) = 1 := by
    rw [← hF, ← hF']
    have := congrArg (Polynomial.eval₂ S.C.c x0) hpq
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_one] at this
  have hdc : ∀ u s, S.C.de (u - S.C.c s) = S.C.de u := by
    intro u s
    rw [sub_eq_add_neg, ← map_neg, (hL1 u _).2.1, laurent_deriv_const, add_zero]
  have hd1 : S.C.de (x0 - 1) = S.C.de x0 := by rw [show (1 : S.K) = S.C.c 1 from (map_one _).symm, hdc]
  have e2 : 2 * y0 * S.C.de y0 = ((x0 - 1) * (x0 - S.C.c E.la.1) + x0 * (x0 - S.C.c E.la.1) + x0 * (x0 - 1)) * S.C.de x0 := by
    have := congrArg S.C.de heq
    rw [pow_two, (hL1 _ _).1, (hL1 _ _).1, (hL1 _ _).1, hdc, hd1] at this
    linear_combination this
  have h2c : (2 : S.K) * S.C.c 2⁻¹ = 1 := by
    rw [show (2 : S.K) = S.C.c 2 from (map_ofNat S.C.c 2).symm, ← map_mul, mul_inv_cancel₀ (two_ne_zero), map_one]
  have key : S.C.de x0 * (S.C.c 2⁻¹ * z) = ((p.eval₂ S.C.c x0) * y0 * S.C.c 2⁻¹) * S.C.de x0 + (q.eval₂ S.C.c x0) * S.C.de y0 := by
    linear_combination (-(S.C.de x0) * S.C.c 2⁻¹ * z) * hev + ((p.eval₂ S.C.c x0) * S.C.c 2⁻¹ * S.C.de x0 * y0 + 2 * (q.eval₂ S.C.c x0) * S.C.de y0 * S.C.c 2⁻¹) * hyz
      - ((q.eval₂ S.C.c x0) * S.C.c 2⁻¹ * z) * e2 + ((q.eval₂ S.C.c x0) * S.C.de y0) * h2c
  have hre : ∀ u v : S.K, S.C.re (u + v) = S.C.re u + S.C.re v := by
    intro u v; unfold Lr.re; rw [← Finset.sum_add_distrib]; simp [map_add]
  have hrn : ∀ u : S.K, S.C.re (-u) = -S.C.re u := by
    intro u; unfold Lr.re; rw [← Finset.sum_neg_distrib]; simp [map_neg]
  have hPA : (p.eval₂ S.C.c x0) ∈ S.C.A := polynomial_eval_mem_subring S.C.c S.C.A hcA x0 hx0A p
  have hQA : (q.eval₂ S.C.c x0) ∈ S.C.A := polynomial_eval_mem_subring S.C.c S.C.A hcA x0 hx0A q
  have hform : x * (-π * S.C.de x0 * (S.C.c 2⁻¹ * z)) = -((x * π * ((p.eval₂ S.C.c x0) * y0 * S.C.c 2⁻¹)) * S.C.de x0 + (x * π * (q.eval₂ S.C.c x0)) * S.C.de y0) := by
    rw [mul_assoc (-π), key]; ring
  rw [hform, hrn, hre, hL3.1 _ (S.C.A.mul_mem (S.C.A.mul_mem hx hπ) (S.C.A.mul_mem (S.C.A.mul_mem hPA hy0A) (hcA _))) _ hx0A,
    hL3.1 _ (S.C.A.mul_mem (S.C.A.mul_mem hx hπ) hQA) _ hy0A]
  simp
end PadicSections.G.LocalCurveModels

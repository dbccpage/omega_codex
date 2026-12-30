import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerRays

section cos
variable {H : Type} [Group H] (K : Subgroup H) (f : H → ℂ) (hf : ∀ x, ∀ κ ∈ K, f (x * κ) = f x)
include hf
theorem f_out (x : H) : f ((x : H ⧸ K).out) = f x := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hκ, hf x κ κ.2]
theorem sum_one (z : H) (hz : ∀ x, z * x = x * z) : ∑ᶠ h ∈ MulAction.orbit K (z : H ⧸ K), f h.out = f z := by
  have : MulAction.orbit K (z : H ⧸ K) = {(z : H ⧸ K)} := by
    ext h
    constructor
    · rintro ⟨κ, rfl⟩
      show ((((κ : H) * z : H)) : H ⧸ K) = (z : H ⧸ K)
      rw [← hz, QuotientGroup.eq]; simp
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [this, finsum_mem_singleton, f_out K f hf]
end cos

section mats
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem scalarMatrix_central (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]
end mats

theorem act_smul {H : Type} [Group H] (μ : H →₀ ℂ) (c : ℂ) (φ : H → ℂ) : act μ (c • φ) = c • act μ φ := by
  funext g
  simp only [act, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by ring

theorem main : SphericalHeckeScalarAction := by
  intro k _ _ v n ϖ 𝔥 β θ hH hθ hn hT
  have P0 : act (𝔥 0) θ = 0 := by
    have := hH.lin (-1) 1 1 θ hθ
    rw [show (-1 : ℂ) • (1 : MvPolynomial ℕ ℂ) + 1 = 0 by simp] at this
    rw [this]; simp
  have Padd : ∀ F F' (c c' : ℂ), act (𝔥 F) θ = c • θ → act (𝔥 F') θ = c' • θ → act (𝔥 (F + F')) θ = (c + c') • θ := fun F F' c c' h h' => by
    have := hH.lin 1 F F' θ hθ
    rw [one_smul, one_smul, h, h', ← add_smul] at this
    exact this
  have Pmul : ∀ F F' (c c' : ℂ), act (𝔥 F) θ = c • θ → act (𝔥 F') θ = c' • θ → act (𝔥 (F * F')) θ = (c * c') • θ := fun F F' c c' h h' => by
    rw [hH.mul F F' θ hθ, h', act_smul, h, smul_smul, mul_comm]
  have PC : ∀ c : ℂ, act (𝔥 (MvPolynomial.C c)) θ = c • θ := fun c => by
    have := hH.lin c 1 0 θ hθ
    rw [P0, add_zero, add_zero, hH.one θ hθ] at this
    rw [← this]; congr 2
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  have hZ : ∀ g, θ (g * blockScalarDiagonal n ϖ) = β.esymm n * θ g := fun g => by
    have := congrFun (hT n le_rfl) g
    unfold NormalisedHeckeOperator₂ at this
    rw [sum_one (KO v n) (fun x => θ (g * x)) (fun x κ hκ => by rw [← mul_assoc]; exact hθ κ hκ _) (blockScalarDiagonal n ϖ) (scalarMatrix_central ϖ), Nat.sub_self, Nat.mul_zero, pow_zero, inv_one, one_mul] at this
    exact this
  have PX : ∀ j ≤ n + 1, act (𝔥 (MvPolynomial.X j)) θ = ev1 n β j • θ := fun j hj => by
    by_cases h : j = n + 1
    · subst h
      rw [hH.inv θ hθ]
      funext g
      have := hZ (g * (blockScalarDiagonal n ϖ)⁻¹)
      rw [inv_mul_cancel_right] at this
      simp only [ev1, if_true, Pi.smul_apply, smul_eq_mul]
      rw [this, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    · rw [hH.gen j (by omega) θ hθ, hT j (by omega)]
      simp only [ev1, if_neg h]
  have Ppow : ∀ j ≤ n + 1, ∀ e : ℕ, act (𝔥 (MvPolynomial.X j ^ e)) θ = (ev1 n β j ^ e) • θ := fun j hj e => by
    induction e with
    | zero => rw [pow_zero, pow_zero, one_smul]; exact hH.one θ hθ
    | succ e ih => rw [pow_succ, pow_succ]; exact Pmul _ _ _ _ ih (PX j hj)
  have Pmon : ∀ s : ℕ →₀ ℕ, (∀ j ∈ s.support, j ≤ n + 1) → ∀ c : ℂ, act (𝔥 (MvPolynomial.monomial s c)) θ = MvPolynomial.eval (ev1 n β) (MvPolynomial.monomial s c) • θ := by
    intro s
    induction s using Finsupp.induction with
    | zero => intro _ c; rw [show MvPolynomial.monomial (0 : ℕ →₀ ℕ) c = MvPolynomial.C c from rfl, PC, MvPolynomial.eval_C]
    | single_add j e s hj he ih =>
      intro hs c
      have hj' : j ≤ n + 1 := hs j (by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        have : s j = 0 := Finsupp.notMem_support_iff.1 hj
        omega)
      have hs' : ∀ i ∈ s.support, i ≤ n + 1 := fun i hi => hs i (by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Finsupp.mem_support_iff.1 hi
        omega)
      rw [MvPolynomial.monomial_single_add, map_mul, map_pow, MvPolynomial.eval_X]
      exact Pmul _ _ _ _ (Ppow j hj' e) (ih hs' c)
  intro F hF
  rw [← F.support_sum_monomial_coeff, map_sum]
  have : ∀ T : Finset (ℕ →₀ ℕ), T ⊆ F.support → act (𝔥 (∑ s ∈ T, MvPolynomial.monomial s (F.coeff s))) θ = (∑ s ∈ T, MvPolynomial.eval (ev1 n β) (MvPolynomial.monomial s (F.coeff s))) • θ := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp [P0]
    | insert s T hs ih =>
      intro hT'
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      refine Padd _ _ _ _ (Pmon s (fun j hj => hF j (MvPolynomial.mem_vars j |>.2 ⟨s, hT' (Finset.mem_insert_self _ _), hj⟩)) _) (ih fun x hx => hT' (Finset.mem_insert_of_mem hx))
  exact this _ (Finset.Subset.refl _)

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue

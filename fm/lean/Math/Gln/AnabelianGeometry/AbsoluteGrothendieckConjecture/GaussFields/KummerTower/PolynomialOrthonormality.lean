import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaussProperty

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC] {p : ℕ} [Fact p.Prime]

theorem gaussVariableRoot_add_pow (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    (i : Fin S.g) (m k : ℕ) : r i (m + k) ^ (p ^ k) = r i m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, (hr i).2 (m + k), ih]

def exponentAddPowSmul {g : ℕ} (p k : ℕ) (b : Fin g → Fin (p ^ k)) (c : Fin g →₀ ℕ) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i : ℕ)) + p ^ k • c

theorem exponentAddPowSmul_apply {g : ℕ} (p k : ℕ) (b : Fin g → Fin (p ^ k)) (c : Fin g →₀ ℕ) (i : Fin g) :
    exponentAddPowSmul p k b c i = (b i : ℕ) + p ^ k * c i := by
  simp [exponentAddPowSmul]

theorem exponentAddPowSmul_inj {g : ℕ} {p k : ℕ} (hp : 0 < p) {b b' : Fin g → Fin (p ^ k)}
    {c c' : Fin g →₀ ℕ} (h : exponentAddPowSmul p k b c = exponentAddPowSmul p k b' c') : b = b' ∧ c = c' := by
  have hi : ∀ i, (b i : ℕ) + p ^ k * c i = b' i + p ^ k * c' i := fun i => by
    have := DFunLike.congr_fun h i
    rwa [exponentAddPowSmul_apply, exponentAddPowSmul_apply] at this
  have hb : ∀ i, (b i : ℕ) = b' i := fun i => by
    have := congrArg (· % p ^ k) (hi i)
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (b i).2,
      Nat.mod_eq_of_lt (b' i).2] at this
  refine ⟨funext fun i => Fin.ext (hb i), Finsupp.ext fun i => ?_⟩
  have := hi i
  rw [hb i] at this
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp k) (Nat.add_left_cancel this)

theorem rootMonomialOrthonormalPolyAt_thm (S : gaussFieldSetting p CC) : rootMonomialOrthonormalPolyAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  intro r hr m k Q
  set P : MvPolynomial (Fin S.g) S.C' := ∑ b, ∑ c ∈ (Q b).support,
    MvPolynomial.monomial (exponentAddPowSmul p k b c) ((Q b).coeff c) with hP
  have hev : ∑ b, rootMonomial r (m + k) (fun i => (b i : ℕ)) *
      MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) (Q b) =
      MvPolynomial.eval₂ S.C'.subtype (fun i => r i (m + k)) P := by
    rw [hP, MvPolynomial.eval₂_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have e : ∏ i, r i (m + k) ^ (exponentAddPowSmul p k b c i) =
        rootMonomial r (m + k) (fun i => (b i : ℕ)) * ∏ i, r i m ^ c i := by
      unfold rootMonomial
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [exponentAddPowSmul_apply, pow_add, pow_mul, gaussVariableRoot_add_pow S hr]
    rw [e]
    ring
  have hcoeff : ∀ b c, P.coeff (exponentAddPowSmul p k b c) = (Q b).coeff c := by
    intro b0 c0
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single b0]
    · rw [Finset.sum_eq_single c0]
      · rw [if_pos rfl]
      · intro c _ hc
        rw [if_neg]
        intro h
        exact hc (exponentAddPowSmul_inj hp.pos h).2
      · intro hc
        rw [if_pos rfl, MvPolynomial.notMem_support_iff.1 hc]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro h
      exact hb (exponentAddPowSmul_inj hp.pos h).1
    · intro h
      exact absurd (Finset.mem_univ b0) h
  have hmono : ∀ (b : Fin S.g → Fin (p ^ k)), ‖rootMonomial r (m + k) (fun i => (b i : ℕ))‖ = 1 := by
    intro b
    unfold rootMonomial
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [norm_pow, norm_gaussVariableRoot_eq_one S hr i (m + k), one_pow]
  apply le_antisymm
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (NNReal.coe_nonneg _)
    intro b _
    rw [norm_mul, hmono, one_mul, gaussPropertyAllLevelsAt_thm S r hr m (Q b)]
    unfold mvPolynomialGaussNorm
    exact_mod_cast Finset.le_sup (f := fun b => ((Q b).support.sup fun e =>
      ‖(((Q b).coeff e : S.C') : CC)‖₊)) (Finset.mem_univ b)
  · rw [hev, gaussPropertyAllLevelsAt_thm S r hr (m + k) P]
    unfold mvPolynomialGaussNorm
    apply NNReal.coe_le_coe.2
    apply Finset.sup_le
    intro b _
    apply Finset.sup_le
    intro c hc
    have hc' : exponentAddPowSmul p k b c ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.1 hc
    have := Finset.le_sup (f := fun e => ‖((P.coeff e : S.C') : CC)‖₊) hc'
    simp only [hcoeff] at this
    exact this

theorem rootMonomialOrthonormalPoly_thm : rootMonomialOrthonormalPoly.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact rootMonomialOrthonormalPolyAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end

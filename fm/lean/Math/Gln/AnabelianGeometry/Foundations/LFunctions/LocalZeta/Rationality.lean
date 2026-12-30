import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {S : Type} [Ring S] [Algebra ℂ S]

private def pf (φ : S →ₗ[ℂ] ℂ) (N : S[X]) : ℂ[X] := N.sum fun i a => monomial i (φ a)
private theorem pc (φ : S →ₗ[ℂ] ℂ) (N : S[X]) (i) : (pf φ N).coeff i = φ (N.coeff i) := by
  simp only [pf, sum_def, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
private theorem pe (φ : S →ₗ[ℂ] ℂ) (N : S[X]) (t : ℂ) : (pf φ N).eval t = φ (N.eval (algebraMap ℂ S t)) := by
  rw [eval_eq_sum (p := N)]
  simp only [pf, sum_def, eval_finset_sum, eval_monomial, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
private theorem cf (P : ℂ[X]) (R : ℕ → S) (i) : PowerSeries.coeff i (((P.map (algebraMap ℂ S) : S[X]) : PowerSeries S) * PowerSeries.mk R) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, P.coeff p.1 • R p.2 := by
  simp [PowerSeries.coeff_mul, Algebra.smul_def]
private theorem ps (φ : S →ₗ[ℂ] ℂ) (P : ℂ[X]) (R : ℕ → S) (i) : PowerSeries.coeff i ((P : PowerSeries ℂ) * PowerSeries.mk fun j => φ (R j)) =
    φ (PowerSeries.coeff i (((P.map (algebraMap ℂ S) : S[X]) : PowerSeries S) * PowerSeries.mk R)) := by
  rw [cf]; simp [PowerSeries.coeff_mul]
private theorem rf (p : ℂ[X]) {m : ℕ} (h : p.natDegree ≤ m) {t : ℂ} (h0 : t ≠ 0) : (reflect m p).eval t = t ^ m * p.eval t⁻¹ := by
  have := invertibleOfNonzero (inv_ne_zero h0)
  have r := eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ m p h
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at r
  rw [← r, inv_pow]; field_simp
theorem local_zeta_rationality_holds : RationalMatrixFunctionalEquation := by
  intro D Rp Rm B Pp Pm n d ρ Np Nm _ m0 hB _ _ d0 p1 m1 hp hm rp rm ρ0 H
  have pn : Pp ≠ 0 := by rintro rfl; simp at p1
  have mn : Pm ≠ 0 := by rintro rfl; simp at m1
  have key : ∀ φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ, ∃ m, Pm.natDegree ≤ m ∧
      reflect m Pm * (n * pf φ Np) = Pp * (d * X * reflect m (pf (φ ∘ₗ LinearMap.mulRight ℂ B) Nm)) := fun φ => by
    refine ⟨_, le_max_left _ (pf (φ ∘ₗ LinearMap.mulRight ℂ B) Nm).natDegree,
      eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t (ht : t ≠ 0) => ?_)⟩
    have := congrArg φ (H t ht)
    simp only [map_smul, smul_eq_mul] at this
    simp only [Set.mem_setOf_eq, eval_mul, eval_X, rf _ (le_max_left _ _) ht, rf _ (le_max_right _ _) ht, pe, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
    linear_combination t ^ _ * this
  have sp : ∀ φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ, (Pp : PowerSeries ℂ) * PowerSeries.mk (fun j => φ (Rp j)) = pf φ Np := fun φ => by
    ext i; rw [ps, hp, coeff_coe, coeff_coe, pc]
  have sm : ∀ φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ, (Pm : PowerSeries ℂ) * PowerSeries.mk (fun j => φ (Rm j)) = pf φ Nm := fun φ => by
    ext i; rw [ps, hm, coeff_coe, coeff_coe, pc]
  set A := Algebra.adjoin ℂ (Set.range Rp)
  have a1 : ∀ i, Rm i * B ∈ A := fun i => by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (Subalgebra.toSubmodule A) _).1 fun φ hφ => ?_
    rw [Submodule.mem_dualAnnihilator] at hφ
    obtain ⟨m, -, e⟩ := key φ
    have z : pf φ Np = 0 := by
      rw [← coe_eq_zero_iff, ← sp, show PowerSeries.mk (fun j => φ (Rp j)) = 0 from PowerSeries.ext fun j => by
        simpa using hφ _ (Algebra.subset_adjoin ⟨j, rfl⟩), mul_zero]
    have z' : pf (φ ∘ₗ LinearMap.mulRight ℂ B) Nm = 0 := by simpa [z, pn, d0] using e
    rw [← coe_eq_zero_iff, ← sm, mul_eq_zero, coe_eq_zero_iff] at z'
    simpa using congrArg (PowerSeries.coeff i) (z'.resolve_left mn)
  have a2 : B ∈ A := by simpa [m0] using a1 0
  refine ⟨a2, fun i => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulRight ℂ (⟨B, a2⟩ : A))).1
      (fun x y h => Subtype.ext (hB.mul_right_cancel (congrArg Subtype.val h))) ⟨_, a1 i⟩
    exact hB.mul_right_cancel (congrArg Subtype.val hx : x.1 * B = Rm i * B) ▸ x.2
  · have : ∀ x : Fin D × Fin D, ∃ b, ∀ i, b < i → PowerSeries.coeff i (((n.map (algebraMap ℂ (Matrix (Fin D) (Fin D) ℂ)) : Polynomial (Matrix (Fin D) (Fin D) ℂ)) :
        PowerSeries (Matrix (Fin D) (Fin D) ℂ)) * PowerSeries.mk Rp) x.1 x.2 = 0 := fun x => by
      obtain ⟨m, h, e⟩ := key (Matrix.entryLinearMap ℂ ℂ x.1 x.2)
      have co : IsCoprime Pp (reflect m Pm) := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun t => by
        rw [coe_aeval_eq_eval, ← not_and_or]
        rintro ⟨u, v⟩
        have := rp t u
        have t0 : t ≠ 0 := norm_pos_iff.1 (ρ0.trans this)
        rw [rf _ h t0, mul_eq_zero_iff_left (pow_ne_zero _ t0)] at v
        have w := rm _ v
        rw [norm_inv, inv_lt_inv₀ ρ0 (ρ0.trans this)] at w
        linarith
      obtain ⟨Q, hQ⟩ := co.dvd_of_dvd_mul_left ⟨_, e⟩
      have := congrArg (fun p : ℂ[X] => (p : PowerSeries ℂ)) hQ
      simp only [coe_mul, ← sp] at this
      rw [mul_left_comm, mul_right_inj' (mt coe_eq_zero_iff.1 pn)] at this
      refine ⟨Q.natDegree, fun i hi => (ps (Matrix.entryLinearMap ℂ ℂ x.1 x.2) n Rp i).symm.trans ?_⟩
      rw [this, coeff_coe, coeff_eq_zero_of_natDegree_lt hi]
    choose b hb using this
    refine ⟨PowerSeries.trunc (Finset.univ.sup b + 1) ?_, PowerSeries.ext fun i => ?_⟩
    swap
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with q
    · rfl
    · ext x y
      have : b (x, y) ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ _)
      exact hb (x, y) i (by omega)
end PadicSections.G.FunctionFieldLanglands.Lo

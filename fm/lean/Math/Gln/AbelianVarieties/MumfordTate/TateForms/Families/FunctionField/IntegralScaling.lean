import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.GenericEvaluation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PowerBasisCoordinates
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.IntegrallyClosed

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG
variable {n : ℕ} {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {S : Type} [CommRing S] [IsDomain S]
  [Algebra (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S] [FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S]
  [Algebra.IsAlgebraic (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S] {h : S} {M : ℕ}

theorem minpoly_deg (hh : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h)
    (hM : ∀ φ : S →+* ℂ, ‖φ h‖ ≤ (2 + ‖fun i => φ (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S (X i))‖) ^ M) (i : ℕ) :
    ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).coeff i).totalDegree ≤
      M * ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).natDegree - i) := by
  classical
  haveI : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := isIntegrallyClosed_integersAwayFrom_one
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) := mv_closed (IntegersAwayFrom₂ K 1) n
  have hmon := minpoly.monic hh
  have key : ∀ y : Fin n → ℂ, AlgebraicIndependent ℚ y →
      ‖MvPolynomial.eval y (MvPolynomial.map (IntegersAwayFrom₂ K 1).subtype ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).coeff i))‖
        ≤ ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).natDegree.choose i : ℝ) *
          (2 + ‖y‖) ^ (M * ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).natDegree - i)) := by
    intro y hy
    let j : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* ℂ := MvPolynomial.eval₂Hom (IntegersAwayFrom₂ K 1).subtype y
    have hjinj : Function.Injective j := by
      have := gen_inj K (RingHom.id ℂ) hy
      rwa [RingHom.id_comp] at this
    have hroots : ∀ z ∈ ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).map j).roots, ‖z‖ ≤ (2 + ‖y‖) ^ M := by
      intro z hz
      have hzr := (Polynomial.mem_roots (hmon.map j).ne_zero).1 hz
      obtain ⟨φ, hφh, hφ⟩ := hom_root j hjinj hh hzr
      have hφy : (fun i => φ (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S (X i))) = y := by
        funext k
        rw [hφ]
        exact MvPolynomial.eval₂Hom_X' _ _ _
      have := hM φ
      rwa [hφy, hφh] at this
    have hb := Polynomial.coeff_le_of_roots_le (f := RingHom.id ℂ) i (hmon.map j)
      (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _) (by rw [Polynomial.map_id]; exact hroots)
    rw [Polynomial.map_id, Polynomial.coeff_map, hmon.natDegree_map] at hb
    rw [MvPolynomial.eval_map]
    calc _ = ‖j ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).coeff i)‖ := rfl
      _ ≤ _ := hb
      _ = _ := by rw [pow_mul, mul_comm]
  have hg := (mv_growth _ _ _ key).1
  have he : (MvPolynomial.map (IntegersAwayFrom₂ K 1).subtype ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).coeff i)).totalDegree =
      ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).coeff i).totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _
      (show Function.Injective (IntegersAwayFrom₂ K 1).subtype from Subtype.val_injective)]
  rwa [he] at hg

theorem isIntegral_pow_mul_of_totalDegree_le {B : Type} [CommRing B] (R₀ : Type) [CommRing R₀] [Algebra R₀ B]
    (F : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* B) {u : B} (hu : IsIntegral R₀ u)
    (hy : ∀ i, IsIntegral R₀ (u * F (X i))) (a : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (N : ℕ)
    (ha : a.totalDegree ≤ N) : IsIntegral R₀ (u ^ N * F a) := by
  classical
  have hC : ∀ c : IntegersAwayFrom₂ K 1, IsIntegral R₀ (F (C c)) := by
    intro c
    have h1 : IsIntegral ℤ c :=
      (isIntegral_algHom_iff (IntegersAwayFrom₂ K 1).subtype.toIntAlgHom Subtype.val_injective).1 (mem_localizedIntegers_one_iff.1 c.2).2
    exact (h1.map (F.comp C).toIntAlgHom).tower_top
  rw [← mem_integralClosure_iff]
  rw [a.as_sum, map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun μ hμ => ?_
  have hdeg := (le_totalDegree hμ).trans ha
  rw [monomial_eq, map_mul, map_finsuppProd]
  have e1 : u ^ N = u ^ (N - μ.sum fun _ e => e) * u ^ (μ.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  have e2 : u ^ (μ.sum fun _ e => e) * (μ.prod fun i e => F (X i ^ e)) = μ.prod fun i e => (u * F (X i)) ^ e := by
    simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
  have e3 : u ^ N * (F (C (a.coeff μ)) * μ.prod fun i e => F (X i ^ e)) =
      u ^ (N - μ.sum fun _ e => e) * (F (C (a.coeff μ)) * μ.prod fun i e => (u * F (X i)) ^ e) := by
    rw [e1, ← e2]; ring
  rw [e3]
  exact mul_mem (pow_mem ((mem_integralClosure_iff _ _).2 hu) _) (mul_mem ((mem_integralClosure_iff _ _).2 (hC _))
    (Subalgebra.prod_mem _ fun i _ => pow_mem ((mem_integralClosure_iff _ _).2 (hy i)) _))

theorem scale_int (hh : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h)
    (hM : ∀ φ : S →+* ℂ, ‖φ h‖ ≤ (2 + ‖fun i => φ (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S (X i))‖) ^ M)
    {R₀ B : Type} [CommRing R₀] [CommRing B] [Algebra R₀ B] (ψ : S →+* B) {u : B} (hu : IsIntegral R₀ u)
    (hy : ∀ i, IsIntegral R₀ (u * ψ (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S (X i)))) : IsIntegral R₀ (u ^ M * ψ h) := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim (u ^ M * ψ h) 0]; exact isIntegral_zero
  let F : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* B := ψ.comp (algebraMap _ S)
  have hmon := minpoly.monic hh
  have h0 : Polynomial.eval₂ (RingHom.id B) (ψ h) ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).map F) = 0 := by
    rw [Polynomial.eval₂_map, RingHom.id_comp, show F = ψ.comp (algebraMap _ S) from rfl,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hr := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id B) (s := u ^ M) h0
  have hpm : (((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).map F).scaleRoots (u ^ M)).Monic :=
    (Polynomial.monic_scaleRoots_iff _).2 (hmon.map F)
  have hl : ((minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h).map F).scaleRoots (u ^ M) ∈
      Polynomial.lifts (algebraMap (integralClosure R₀ B) B) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hmon.natDegree_map, ← pow_mul, mul_comm]
    exact ⟨⟨_, (mem_integralClosure_iff _ _).2 (isIntegral_pow_mul_of_totalDegree_le R₀ F hu hy _ _ (minpoly_deg hh hM k))⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpm
  have hT : IsIntegral (integralClosure R₀ B) (u ^ M * ψ h) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq]
    exact hr
  exact isIntegral_trans _ hT

end MumfordTateTateForms.LG

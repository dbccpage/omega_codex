import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.ExponentialSums
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem constantCoeff_expCharacter (a : padicRationalSpace p S.h) : constantCoeff (expCharacter S a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expCharacter, aedeca_coeff_expLin]
  simp

theorem pderiv_subst_e {τ : Type} [DecidableEq τ] {u : Fin S.g → MvPowerSeries τ Cp}
    (hu : HasSubst u) (a : padicRationalSpace p S.h) (k : τ) :
    pderiv (R := Cp) k (subst u (expCharacter S a)) =
      (∑ i, C (S.lin a i) * pderiv (R := Cp) k (u i)) * subst u (expCharacter S a) := by
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expCharacter, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_pderiv_exp, subst_mul hu, subst_C]
  ring

theorem subst_one_of_hasSubst₂ {σ τ : Type} {u : σ → MvPowerSeries τ Cp} (hu : HasSubst u) :
    subst u (1 : MvPowerSeries σ Cp) = 1 := by
  rw [← coe_substAlgHom hu, map_one]

theorem e_addV (a : padicRationalSpace p S.h) : addV (expCharacter S a) = inL (expCharacter S a) * inR (expCharacter S a) := by
  classical
  have cA : ∀ i : Fin S.g, constantCoeff
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) = 0 := by simp
  have cL : ∀ i : Fin S.g, constantCoeff
      (X (Sum.inl i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) = 0 := by simp
  have cR : ∀ i : Fin S.g, constantCoeff
      (X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) = 0 := by simp
  have hA := hasSubst_of_constantCoeff_zero cA
  have hL := hasSubst_of_constantCoeff_zero cL
  have hR := hasSubst_of_constantCoeff_zero cR
  have e1 : expCharacter S a * expCharacter S (-a) = 1 := by rw [← expCharacter_add, add_neg_cancel, expCharacter_zero]
  have iL : inL (expCharacter S a) * inL (expCharacter S (-a)) = 1 := by
    unfold inL; rw [← subst_mul hL, e1, subst_one_of_hasSubst₂ hL]
  have iR : inR (expCharacter S a) * inR (expCharacter S (-a)) = 1 := by
    unfold inR; rw [← subst_mul hR, e1, subst_one_of_hasSubst₂ hR]
  have key : addV (expCharacter S a) * (inL (expCharacter S (-a)) * inR (expCharacter S (-a))) = 1 := by
    refine pderiv.ext (fun k => ?_) ?_
    · rw [pderiv_one, Derivation.leibniz, Derivation.leibniz]
      unfold addV inL inR
      rw [pderiv_subst_e S hA, pderiv_subst_e S hL, pderiv_subst_e S hR, aedeca_lin_neg]
      simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, smul_eq_mul]
      ring
    · unfold addV inL inR
      rw [map_mul, map_mul, constantCoeff_subst_of_zero cA, constantCoeff_subst_of_zero cL,
        constantCoeff_subst_of_zero cR, constantCoeff_expCharacter, constantCoeff_expCharacter]
      simp
  calc addV (expCharacter S a) = addV (expCharacter S a) * ((inL (expCharacter S a) * inL (expCharacter S (-a))) *
        (inR (expCharacter S a) * inR (expCharacter S (-a)))) := by rw [iL, iR, mul_one, mul_one]
    _ = (addV (expCharacter S a) * (inL (expCharacter S (-a)) * inR (expCharacter S (-a)))) *
        (inL (expCharacter S a) * inR (expCharacter S a)) := by ring
    _ = _ := by rw [key, one_mul]

theorem rad_mul_norm_lin_lt_expConvergenceRadius {t : padicRationalSpace p S.h} (ht : t ∈ S.T) (i : Fin S.g) :
    S.rad i * ‖S.lin t i‖ < expConvergenceRadius p := (gnorm_term_le S t i).trans_lt ht

theorem expCharacter_mem_OP {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : expCharacter S t ∈ S.PolydiscTateAlgebra ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_mem _ (fun _ => Subfield.mem_top _) (rad_mul_norm_lin_lt_expConvergenceRadius S ht)

theorem e_sub_one {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : S.gauss (expCharacter S t - 1) < 1 := by
  obtain ⟨i0, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin S.g))
    (fun j => S.rad j * ‖S.lin t j‖) Finset.univ_nonempty
  rw [expCharacter, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_sub_one _ (rad_mul_norm_lin_lt_expConvergenceRadius S ht) i0 fun j => hi j (Finset.mem_univ j)]
  exact (rad_mul_norm_lin_lt_expConvergenceRadius S ht i0).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expConvergenceRadius_lt_one₂ p)

theorem e_gauss {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : S.gauss (expCharacter S t) ≤ 1 := by
  obtain ⟨i0, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin S.g))
    (fun j => S.rad j * ‖S.lin t j‖) Finset.univ_nonempty
  rw [expCharacter, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_gauss _ (rad_mul_norm_lin_lt_expConvergenceRadius S ht) i0 fun j => hi j (Finset.mem_univ j)]

theorem scale_eq_rescale (c : Cp) (f : S.PS) : scale c f = rescale (fun _ => c) f := by
  rw [rescale_eq_subst, scale]
  congr 1
  funext i
  rw [Pi.smul_apply', smul_eq_C_mul]

theorem scale_e (a : padicRationalSpace p S.h) : scale (p : Cp) (expCharacter S a) = expCharacter S (p • a) := by
  rw [scale_eq_rescale]
  ext I
  have hl : ∀ m : ℕ, S.lin (m • a) = fun i => (m : Cp) * S.lin a i := by
    intro m
    induction m with
    | zero => rw [zero_smul, aedeca_lin_zero]; funext i; simp
    | succ m ih => rw [succ_nsmul, aedeca_lin_add, ih]; funext i; simp [add_mul]
  rw [coeff_rescale, expCharacter, expCharacter, aedeca_coeff_expLin, aedeca_coeff_expLin, hl,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_div_assoc]

theorem scale_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) : scale (p : Cp) f ∈ S.PolydiscTateAlgebra ⊤ := by
  rw [scale_eq_rescale]
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  have h : Filter.Tendsto (fun t : Fin S.g →₀ ℕ => ‖coeff t f‖ * t.prod (S.rad · ^ ·))
      Filter.cofinite (nhds 0) := (Subring.mem_inf.1 hf).1
  have hr : ∀ t : Fin S.g →₀ ℕ, 0 ≤ t.prod (S.rad · ^ ·) := fun t =>
    (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_radPow_pos S t).le
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (hr t)) (fun t => ?_) h
  rw [coeff_rescale, norm_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ?_) (hr t)
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one Cp p)

theorem exists_ainfToPowerSeries_eq_scale {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A (n + 1) ⊤) :
    ∃ y ∈ S.A n ⊤, ainfToPowerSeries S y = scale (p : Cp) (ainfToPowerSeries S x) := by
  simp only [scale_eq_rescale]
  have h : S.A (n + 1) ⊤ ≤ ((S.A n ⊤).map (ainfToPowerSeries S)).comap
      ((rescale (fun _ => (p : Cp))).comp (ainfToPowerSeries S)) := by
    apply Subring.closure_le.mpr
    rintro _ ⟨a, ha, f, hf, rfl⟩
    refine ⟨S.mono (p • a) (scale (p : Cp) f), Subring.subset_closure ⟨p • a, fun i => ?_, _,
      scale_OP S hf, rfl⟩, ?_⟩
    · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have := (show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (n + 1) from ha) i
      rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Padic.norm_p, inv_mul_le_iff₀ hp, ← pow_succ']
      exact this
    · rw [RingHom.comp_apply, latticeToPowerSeries_monomial, latticeToPowerSeries_monomial, map_mul, ← scale_e, scale_eq_rescale,
        scale_eq_rescale]
  exact h hx

end

end AbsoluteGrothendieck.UltrametricPolydiscs

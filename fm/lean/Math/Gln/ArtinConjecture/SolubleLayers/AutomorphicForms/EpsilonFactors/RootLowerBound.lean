import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.RootLowerBoundDefs
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerIdentity
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.NearEquivalence
namespace ArtinSoluble.X.L7
open Matrix ArtinGaloisProofs.a12_l1d

theorem RootLo.of_small {x n} {U : LocalCorrespondence.WD x n} (h : ArtinGalois.Par.SmallF U) {Φ} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {α} (m : α ∈ rt U Φ) {R : ℕ} (le : n ≤ R) :
    (x.q : ℝ) ^ (-(R : ℝ)) ≤ ‖α‖ := by
  obtain ⟨k, d, V, t, hV, sum, -⟩ := h
  obtain ⟨ψ, -, hψ⟩ := sum_tw sum
  obtain ⟨a, inv, ne, e⟩ := exists_eigenvector_of_mem_frobeniusRoots U Φ m
  obtain ⟨y, rfl⟩ := ψ.surjective a
  obtain ⟨i, y0⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 (ψ.map_ne_zero_iff.1 ne)
  obtain ⟨r, c, b, hc, hb, -⟩ := (ess_cases (hV i).1 hΦ).resolve_left fun h => y0 <| h _ fun w hw => by
    simpa [nrm_zero _ hw] using congrFun (ψ.injective ((hψ w y).symm.trans (((mem_inertiaInvariantKernel_iff U _).1 inv).1 w hw))) i
  obtain ⟨l, l0⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 y0)
  have co : b.coord l ∘ₗ ((V i).ρ Φ).mulVecLin = (ArtinGaloisProofs.SmallParameterLocalFactorBounds.coef x r l Φ * c) • b.coord l := b.ext fun j => by
    by_cases h : j = l <;> simp [(hb _).1, h]
  replace co := LinearMap.congr_fun co (y i)
  replace e := congrArg (fun z => b.coord l (ψ.symm z i)) e
  simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.smul_apply] at co
  simp only [hψ, _root_.map_smul, ψ.symm_apply_apply, Pi.smul_apply, co, smul_eq_mul, ← mul_assoc] at e
  have q1 : (1 : ℝ) < x.q := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt x
  have q0 := one_pos.trans q1
  rw [← mul_right_cancel₀ l0 e]
  simp only [ArtinGaloisProofs.SmallParameterLocalFactorBounds.coef, nrm_frob _ hΦ, ← Complex.cpow_nat_mul, norm_mul, hc, mul_one, Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.1 q0), ← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
  have dim : d i = r + 1 := by simpa using Module.finrank_eq_card_basis b
  have l₁ : r + 1 ≤ R := dim.ge.trans ((Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sum.1.ge.trans le))
  have l₂ := l.is_le
  rify at l₁ l₂
  simp
  linarith [(abs_lt.1 (hV i).2).2, r.cast_nonneg (α := ℝ)]

theorem RootLoR_holds (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) : RootLoR := by
  intro k _ _ k' L K _ _ hS T R π le w α m _
  obtain ⟨l, l₂, -⟩ := ArtinGalois.EJ.jLent_holds
  have near := ArtinGalois.ComparisonReductions.nNearPar_holds l₂ l (ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds l₂ l) (ArtinGalois.ComparisonReductions.familyExistenceOfLocalGlobal_holds l₂)
  have N : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm π.out.1 := π.out.2
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 := (hT.llc.2.1.1 _).2.2
  obtain ⟨_, _, ⟨φ, _, _, hφ, -⟩, -⟩ := exists_rankinSelbergFamily hT hL _ _ N N
  rw [(roots_eq hT near hL N.1 hφ hΦ).1] at m
  exact RootLo.of_small (small_fam hT hL N.1 hφ w) hΦ m (hφ.1.ge.trans le)

end ArtinSoluble.X.L7

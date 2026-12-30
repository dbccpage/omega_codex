import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.SolvableQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SolvableQuotient.RamificationFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries

namespace AbsoluteGrothendieck.SenDataFromTilt.RamificationSolvable

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable {p : ℕ} [Fact p.Prime]

theorem finite_baseGaloisGroup_orbit_of_isIntegral (v : ℂ_[p]) (hv : IsIntegral (completedMaxUnramified p) v) :
    (Set.range fun g : baseGaloisGroup p => g • v).Finite := by
  refine ((minpoly (completedMaxUnramified p) v).rootSet_finite ℂ_[p]).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hv, ?_⟩
  have h := Polynomial.aeval_algHom_apply (AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.inertiaAlgEndomorphism g) v (minpoly (completedMaxUnramified p) v)
  rw [minpoly.aeval, map_zero] at h
  exact h

theorem existsSolvableQuotient_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.existsSolvableQuotient p := by
  intro H1 hH1
  obtain ⟨M, hfd, hst, hM⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p H1 hH1
  obtain ⟨v, hvM, h0, h1, -, hK, hexp⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).KPrimeExtensionsTotallyRamified M hfd
  have hiso : ∀ (g : baseGaloisGroup p) (x : ℂ_[p]), ‖g • x‖ = ‖x‖ := fun g x => norm_padicAbsGalois_smul (g : padicAbsGaloisGroup p) x
  have hfix : ∀ g : baseGaloisGroup p, ∀ x ∈ completedMaxUnramified p, g • x = x := fun g x hx => completedMaxUnramified_fix g x hx
  have hmove : ∀ g h : baseGaloisGroup p, ‖g • (h • v / v) - h • v / v‖ ≤ ‖g • v - v‖ := by
    intro g h
    have hmem : h • v / v ∈ M := M.div_mem (hst h v hvM) hvM
    obtain ⟨a, ha, hua⟩ := hexp _ hmem
    refine norm_smul_sub_le_of_eq_sum_mul_pow hiso (completedMaxUnramified p) hfix v _ h0 h1 hK _ ?_ a ha hua g
    rw [norm_div, hiso, div_self h0.ne']
  have hint : IsIntegral (completedMaxUnramified p) v :=
    (IntermediateField.isIntegral_iff (S := M) (x := ⟨v, hvM⟩)).mp
      (Algebra.IsIntegral.isIntegral (R := completedMaxUnramified p) (⟨v, hvM⟩ : M))
  obtain ⟨N, r, K, hN, hS, hK0, hKr, hch⟩ :=
    exists_solvable_chain_of_finite_orbit hiso (cyclotomicCharKer p) v h0 h1 hmove (finite_baseGaloisGroup_orbit_of_isIntegral v hint)
  have hvfix : ∀ g : baseGaloisGroup p, g • v = v → ∀ y ∈ M, g • y = y := by
    intro g hg y hy
    obtain ⟨a, ha, hya⟩ := hexp y hy
    rw [hya, smul_sum_mul_pow_of_fixed_coeff (completedMaxUnramified p) hfix v _ a ha g, hg]
  refine ⟨(M : Set ℂ_[p]), N, r, K, fun g => ?_, fun g hg => ?_, hS, hK0, hKr, hch⟩
  · rw [hN]
    exact and_congr_right fun _ => ⟨hvfix g, fun h => h v hvM⟩
  · exact hM g (hvfix g ((hN g).mp hg).2)

end

end AbsoluteGrothendieck.SenDataFromTilt.RamificationSolvable

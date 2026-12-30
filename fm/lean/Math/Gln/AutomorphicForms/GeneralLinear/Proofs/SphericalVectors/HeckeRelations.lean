import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimePowerMeans.HeckeOrbits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeRelations
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem aJ_eq_linearCombination (v : Pl k) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (F : G k n → ℂ) (g : G k n) :
    aJ v m F g = Finsupp.linearCombination ℂ (fun x => F (g * finitePlaceEmbedding v x)) m := by
  unfold aJ act
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.linearCombination_apply]
  rfl

theorem aJ_single_sub_single_one (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (F : G k n → ℂ) (g : G k n) :
    aJ v (Finsupp.single x 1 - Finsupp.single 1 1) F g = F (g * finitePlaceEmbedding v x) - F g := by
  rw [aJ_eq_linearCombination, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_one, mul_one, one_smul, one_smul]

theorem aJ_sum_single_sub_eq_hecke_sub (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (hO : (MulAction.orbit (KO v n) (t : _ ⧸ KO v n)).Finite) (c : ℂ)
    (F : G k n → ℂ) (g : G k n) :
    aJ v ((∑ h ∈ hO.toFinset, Finsupp.single h.out 1) - Finsupp.single 1 c) F g = hecke v t F g - c * F g := by
  rw [aJ_eq_linearCombination, map_sub, map_sum, Finsupp.linearCombination_single, map_one, mul_one, smul_eq_mul]
  simp only [Finsupp.linearCombination_single, one_smul]
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]

theorem main : SymmetricFunctions.St_cos → SphericalVectors.St_rel := by
  intro hc k _ _ n v p p' H
  have fix : ∀ x, (∀ g, p (g * finitePlaceEmbedding v x) = p g) → ∀ g, p' (g * finitePlaceEmbedding v x) = p' g := fun x hx g => by
    have := congrFun (H _ (funext fun g => by rw [aJ_single_sub_single_one, hx, sub_self]; rfl)) g
    rw [aJ_single_sub_single_one] at this
    exact sub_eq_zero.1 this
  refine ⟨fun a ha => ⟨ha.1, fun x hx => fix x (ha.2.1 x hx), fun ϖ hϖ i hi g => ?_⟩, fun ε hε u hu x hx hxe => ?_⟩
  · have hO := GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits.orb_fin hc k v n i ϖ hϖ hi
    have := congrFun (H _ (funext fun g => by rw [aJ_sum_single_sub_eq_hecke_sub v _ hO (√(q v) ^ (i * (n - i)) * a.esymm i), ha.2.2 ϖ hϖ i hi, sub_self]; rfl)) g
    rw [aJ_sum_single_sub_eq_hecke_sub] at this
    exact sub_eq_zero.1 this
  · obtain rfl : u = v := by simpa using hu
    exact fix x (hε u hu x hx hxe)

end GeneralLinearForms.Proofs₂.SphericalHeckeRelations

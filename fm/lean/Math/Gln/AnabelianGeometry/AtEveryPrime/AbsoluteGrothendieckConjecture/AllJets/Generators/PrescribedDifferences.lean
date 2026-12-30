import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.PrescribedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.CuspQuadraticFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.CommutatorGeneration

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B B1 : BaseAtEveryPrime p}

theorem relatorPrefix_mul_cusp_eq_one_atEveryPrime {c : CapAtEveryPrime p B} (hc : c.n = 1) (i : Fin c.n) : pf (taAtEveryPrime c) (tbAtEveryPrime c) c.g * c.x i = 1 := by
  obtain ⟨j, hj⟩ := (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).2
  obtain rfl : j = i := Fin.ext (by have := j.2; have := i.2; omega)
  rw [← hj, pf, List.take_of_length_le (by simp), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]
  simp [cm, taAtEveryPrime, tbAtEveryPrime]

theorem exists_kil_primitive_of_fox_eq_zero_atEveryPrime {c : CapAtEveryPrime p B} (hc : c.n = 1) (m : Fin c.g × Bool → c.F → ℂ_[p]) (hm : ∀ r, Continuous (m r))
    (hk : ∀ r, FactorsThroughCuspQuotient (m r)) (hf : ∀ w, foxRelatorSum₂ (taAtEveryPrime c) (tbAtEveryPrime c) m w = 0) :
    ∃ h : c.F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ FactorsThroughCuspQuotient h ∧ ∀ r w, h (w * gn (taAtEveryPrime c) (tbAtEveryPrime c) r) = h w + m r w := by
  obtain ⟨h, h1, h2, h3⟩ := exists_continuous_differences_along_generators_atEveryPrime hc (fun i => m (i, false)) (fun i => m (i, true)) (fun _ => hm _) fun _ => hm _
  have h4 : ∀ r w, h (w * gn (taAtEveryPrime c) (tbAtEveryPrime c) r) = h w + m r w := by
    rintro ⟨i, _ | _⟩ w
    exacts [(h3 i w).1, (h3 i w).2]
  have hn : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  have h5 : ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), ∀ w u, h (w * n * u) - h (w * n) = h (w * u) - h w := fun n hn' w u =>
    mem_of_isClosed_of_mul_generator_mem_atEveryPrime hc {u | h (w * n * u) - h (w * n) = h (w * u) - h w}
      (isClosed_eq ((h1.comp (continuous_const_mul _)).sub continuous_const)
        ((h1.comp (continuous_const_mul _)).sub continuous_const)) (by simp) (fun v hv r => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        have := hk r (w * v) (v⁻¹ * n * v) (by simpa using hn.conj_mem n hn' v⁻¹)
        rw [show w * v * (v⁻¹ * n * v) = w * n * v by group] at this
        rw [← mul_assoc, ← mul_assoc, h4, h4, this]
        linear_combination hv) u
  let S : Subgroup c.F :=
    { carrier := {r | r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) ∧ ∀ y, h (y * r) = h y}
      one_mem' := ⟨one_mem _, fun y => by rw [mul_one]⟩
      mul_mem' := fun {r s} hr hs => ⟨mul_mem hr.1 hs.1, fun y => by rw [← mul_assoc, hs.2, hr.2]⟩
      inv_mem' := fun {r} hr => ⟨inv_mem hr.1, fun y => by rw [← hr.2 (y * r⁻¹), inv_mul_cancel_right]⟩ }
  have hS : S.Normal := ⟨fun r hr u => ⟨hn.conj_mem r hr.1 u, fun y => by
    have := h5 r hr.1 (y * u) u⁻¹
    rw [hr.2, mul_inv_cancel_right] at this
    rw [← mul_assoc, ← mul_assoc]
    linear_combination this⟩⟩
  have hle : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ S :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      refine ⟨cusp_mem_cuspNormalSubgroup_atEveryPrime i, fun y => ?_⟩
      have := fox_eq_sub_of_generator_differences _ _ m h h4 (y * c.x i)
      rw [hf, mul_assoc, mul_eq_one_comm.1 (relatorPrefix_mul_cusp_eq_one_atEveryPrime hc i), mul_one] at this
      linear_combination this)) (ClosedNormalSubgroupData.cls.inter (by
        show IsClosed {r | ∀ y, h (y * r) = h y}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun y => isClosed_eq (h1.comp (continuous_const_mul y)) continuous_const))
  exact ⟨h, h1, h2, fun y r hr => (hle hr).2 y, h4⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences

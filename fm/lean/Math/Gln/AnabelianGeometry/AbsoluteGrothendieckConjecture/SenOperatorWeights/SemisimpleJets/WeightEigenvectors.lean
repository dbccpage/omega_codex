import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.DerivationModRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Assembly.LocalBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.JetFunctionals.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem eigenvectorsOfWeightVectors_holds : eigenvectorsOfWeightVectors p := by
  rintro X M ζ hζ j ⟨H, hHo, -, hA⟩
  rcases j with _ | k
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun v => ⟨Fin.elim0,
      (mem_relationJetSubmodule_iff M.toDat ζ 0).2 ⟨0, fun r I hI => absurd hI (Nat.not_lt_zero _)⟩⟩⟩
  obtain ⟨K, hK, hKG, W, h1, h2, h3⟩ := senOperatorAt_sub_smul_mem_of_weightVector M.toDat hζ k (SenWeightsAssembly.as_sen M)
  obtain ⟨d, L, hs, hL, hμ⟩ := exists_surjective_coordinates_ker_eq (relationJetImage M.toDat ζ k)
  let g : M.V → Fin M.R × multiIndexDegLe M.h k → ℂ_[p] :=
    fun y => torsionJet M.R ζ k (translatedVector₂ hζ (M.D (projectionLift p X (y : X.F))))
  have hac : ∀ σ ∈ K, ∀ y, L (g (acW p X.ρ M.V σ y)) = L (W σ (σ • g y)) := fun σ hσ y => by
    rw [h1 σ hσ, ← sub_eq_zero, ← map_sub, ← map_sub, hL, torsionJet_mem_relationJetImage_iff M.toDat hζ]
    exact translatedDerivation_equivariant_mod_relations M hζ _ (hKG hσ) y
  obtain ⟨N, n, c, y, w, -, heig, hsp⟩ := WeightLinearAlgebra.weightVectorsOfFunctionals_holds p M.V (Fin d) (acW p X.ρ M.V) (H ⊓ K) Set.univ
    (fun y => L (g y))
    (eq_top_iff.2 fun t _ => by
      obtain ⟨t, rfl⟩ := hs t
      exact mem_of_derivation_jets_mem M hζ k (Submodule.comap L (Submodule.span ℂ_[p] (Set.range fun y => L (g y)))) (fun x hx => by
        rw [Submodule.mem_comap, (hL x).2 hx]; exact zero_mem _) (fun y => Submodule.subset_span ⟨y, rfl⟩) t)
    (fun l => by
      have := hA (∑ i, l i • ((LinearMap.proj i).comp (L.comp (torsionJet M.R ζ k)))) fun x hx => by
        simp [(hL _).2 ((torsionJet_mem_relationJetImage_iff M.toDat hζ k).2 hx)]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        smul_eq_mul] at this
      refine Submodule.span_mono ?_ this
      rintro f ⟨w, hw, hf⟩
      exact ⟨w, hw, fun σ hσ => hf σ hσ.1⟩)
    (fun σ hσ l => by
      obtain ⟨l', hl⟩ := hμ
        { toFun := fun t => σ⁻¹ • ∑ i, l i * L (W σ (σ • t)) i
          map_add' := fun a b => by
            simp only [inertia_smul_add_pi₂, inertia_smul_add_padicComplex₄, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a b => by
            simp only [inertia_smul_smul_pi₂, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm (l _),
              ← Finset.mul_sum, inertia_smul_mul_padicComplex₃, inertia_inv_smul_smul_padicComplex₃] }
        (fun t ht => by
          show σ⁻¹ • ∑ i, l i * L (W σ (σ • t)) i = 0
          simp only [(hL _).2 (h2 σ hσ.2 t ht), Pi.zero_apply, mul_zero, Finset.sum_const_zero, inertia_smul_zero_padicComplex₃])
      refine ⟨l', fun y => ?_⟩
      rw [hac σ hσ.2]
      exact hl (g y))
  have hu : ∀ l, torsionJet M.R ζ k (∑ q, c l q • translatedVector₂ hζ (M.D (projectionLift p X (y l q : X.F)))) = ∑ q, c l q • g (y l q) :=
    fun l => by simp only [map_sum, map_smul, g]
  refine ⟨N, fun l => ∑ q, c l q • translatedVector₂ hζ (M.D (projectionLift p X (y l q : X.F))), w, fun l => ?_, fun v => ?_⟩
  · refine h3 n (c l) _ (w l) _ (H ⊓ K) (hHo.inter hK) inf_le_right rfl fun σ hσ => ?_
    have e := heig σ hσ l
    simp only [hac σ hσ.2, chiPow_eq, ← Sen.chi_inertia_eq] at e
    rw [hu, ← hL]
    simp only [inertia_smul_sum_pi₂, inertia_smul_smul_pi₂, map_sub, map_sum, map_smul]
    rw [e, sub_self]
  · have hv : L (torsionJet M.R ζ k v) ∈ Submodule.span ℂ_[p] (Set.range fun l => ∑ q, c l q • L (g (y l q))) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    refine ⟨a, ?_⟩
    rw [← torsionJet_mem_relationJetImage_iff M.toDat hζ k, ← hL, map_sub, map_sub, ← ha]
    simp only [map_sum, map_smul, g, sub_self]

theorem semisimpleJets_holds : Jet_Cut p := semisimpleJets_of_weightVectors_of_eigenvectors p (JetA.functionalsSpannedByWeightVectors_holds p) eigenvectorsOfWeightVectors_holds semisimpleJetsOfEigenvectors_holds

theorem semisimpleJets_of_relations (p : ℕ) [Fact p.Prime] : Rel_Cut p → Jet_Cut p := fun _ => semisimpleJets_holds

end
end AbsoluteGrothendieck.OpenSubgroupModule.Jet

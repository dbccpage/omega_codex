import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.DivisorDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS
open GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_b GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_c GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_d

theorem main : GammaMultiplicativity.ExistsPreparedData → GammaMultiplicativity.St_ev → GammaMultiplicativity.LocalSeriesHolomorphicExtension → GammaMultiplicativity.LocalWhittakerFactorModerateGrowth → GammaMultiplicativity.InvolutionPreservesLocalWhittaker → GammaMultiplicativity.TranslatesPreserveLocalWhittaker → GammaMultiplicativity.St_triv → GammaMultiplicativity.ExistsModelFamily → GammaMultiplicativity.ExistsPaddedFormData → GammaMultiplicativity.LocalOperatorUniformLevel → GammaMultiplicativity.LocalWhittakerFactorHasLevel → GammaMultiplicativity.AdditiveCharacterTrivialNearZero → GammaMultiplicativity.St_gc → GammaMultiplicativity.MultiplicityDifferenceSum → GammaMultiplicativity.TorusPointEntrySumSplit → GammaMultiplicativity.ExistsCutoffVector → WhittakerRays.St_o0 → WhittakerRays.St_o3 → GammaMultiplicativity.FamilyIdentityOnTorus → ArchimedeanConverse.SatakeParameterCrudeBound → GammaMultiplicativity.ExistsInfinitelyManyUnitaryTwists → GammaMultiplicativity.GodementJacquetEquationIsobaricSum → GammaMultiplicativity.St_e1 → GammaMultiplicativity.SeriesRationalityNearZero → GammaMultiplicativity.St_gl → GammaMultiplicativity.St_core → GammaMultiplicativity.St_pdiv → GammaMultiplicativity.ExistsUnramifiedOutsideSuperset → ArchimedeanModels.TwistedEulerProductConvergence → LiftsWithoutProducts.PoleOrderSumOfProducts := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 g1 g2 g3 g4 g5 g6 g7 g8 hunS hB
  intro k _ _ _ v r c d W β o o' hW hExq hGs hGs' z hz
  have hfin := Filter.eventually_cofinite.mp hW
  obtain ⟨S, c₀, hS, hUn, hUn'⟩ := hunS k (insert v hfin.toFinset)
  have hv : v ∈ S := hS (Finset.mem_insert_self _ _)
  have hsp : ∀ u, ∃ (a : Fin r → Multiset ℂ) (b : Multiset ℂ), u ∉ S → (∀ i, Sat u (c i).φ (a i)) ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (∑ i, ten (a i) b) := by
    intro u
    by_cases hu : u ∈ S
    · exact ⟨0, 0, fun h => absurd hu h⟩
    · by_contra h
      refine hu (hS (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ?_)))
      rintro ⟨a, b, hab⟩
      exact h ⟨a, b, fun _ => hab⟩
  choose ac ad hsp using hsp
  choose a y D E hP hI ha hD using fun i => one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 v S c₀ (c i) d (fun u => ac u i) ad β (o i) hv hUn hUn'
    (fun u hu => (hsp u hu).1 i) (fun u hu => (hsp u hu).2.1) hExq (hGs i)
  have hW' : IsIsobaricWithPoleOrders v S (fun u => ∑ i, ten (ac u i) (ad u)) fun t => ∑ i, o' i (t * (q v ^ W.x i : ℝ)) := ⟨W, o', fun u hu => (hsp u hu).2.2, hGs', fun _ => rfl⟩
  have hT := Is_congr (b := ∑ i, a i) (Is_add hW' (Is_sum Finset.univ y E hI)) (fun u _ => by
    simp only [Pi.add_apply, Finset.sum_apply, ha, Finset.sum_add_distrib]) fun _ => rfl
  have := cmp g1 g2 g3 g4 g5 g6 g7 g8 hv (Pk_sum_sum hB Finset.univ a D hP) hT z hz
  simp only [Pi.add_apply, Finset.sum_apply, fun i => hD i z hz, Finset.sum_add_distrib] at this
  linarith

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS

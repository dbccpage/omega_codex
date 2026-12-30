import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.AveragedSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.SymmetricFunctions.St_cos → GeneralLinearForms.SymmetricFunctions.LocalIwasawaDecomposition₃ → GeneralLinearForms.LocalSphericalIntegrals.LocalHaarMeasureProperties →
    GeneralLinearForms.LocalSphericalIntegrals.SphericalFunctionUniqueness → GeneralLinearForms.LocalSphericalIntegrals.BorelVectorSpherical → GeneralLinearForms.LocalSphericalIntegrals.ZonalFunctionIntegral → GeneralLinearForms.MatrixZetaIntegrals.St_herm → GeneralLinearForms.MatrixZetaIntegrals.TamagawaUnramifiedZeta := by
  intro h1 hc _ hcos hiwa hm hsphU hbor hzon hherm k _ _ v n ϖ a ω X hU hcard hprod hZon hconv
  obtain ⟨z, hz⟩ := GindikinKarpelevichZonalFunction.number a n hcard
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i h0
    apply hprod
    rw [hz, ← Finset.prod_eq_multiset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  obtain ⟨ωB, hBor, hSph⟩ := hbor k v n ϖ z hU hz0
  rw [← hz] at hSph
  have hB1 : ωB 1 = 1 := by
    have := hBor 1 (fun _ => 1) 1 GindikinKarpelevichZonalFunction.uni_one (one_mem _)
    rw [GindikinKarpelevichZonalFunction.diagonal_const_one₃, mul_one, mul_one] at this
    rw [this]
    simp [GindikinKarpelevichZonalFunction.order_one_eq_zero₂]
  obtain ⟨_, _, ν, hν, hcpt, _, hZ⟩ := hzon k v n ϖ hU
  obtain ⟨hcont, hZ'⟩ := hZ a ωB hSph hB1
  have hω : ω = fun g => ∫ x, ωB (x.1 * g) ∂ν := by
    have := hsphU k v n ϖ a (ω - fun g => ∫ x, ωB (x.1 * g) ∂ν) hU hcard hprod
      (sph_sub hcos hU hZon.1 hZ'.1) (fun x hx g => by simp [hZon.2.1 x hx g, hZ'.2.1 x hx g])
      (by rw [Pi.sub_apply, sub_eq_zero]; exact hZon.2.2.trans hZ'.2.2.symm)
    exact sub_eq_zero.1 this
  have hzc : ∀ i, ‖z i * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1))‖ < 1 := fun i =>
    hconv (z i) (by rw [hz]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  obtain ⟨hBs, hBn⟩ := borel_sum h1 hc hiwa hm hherm hU z ωB hBor X hzc
  have key := avg_sum h1 hc hiwa hm hherm hU ν ωB hcont hSph.1 X _ hBs hBn
  show HasSum (BorelCosetSummand X ω) _
  rw [hω]
  convert key using 1
  unfold eulerFactorPolynomial
  rw [hz, Multiset.map_map, Finset.prod_inv_distrib, Finset.prod_eq_multiset_prod]
  rfl

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum

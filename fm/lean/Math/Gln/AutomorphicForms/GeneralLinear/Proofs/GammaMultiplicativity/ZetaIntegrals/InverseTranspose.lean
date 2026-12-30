import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.ZetaIntegrals.LocalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator
namespace GeneralLinearForms.Proofs₂.InverseTranspose₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (th_mul)

theorem th_pre {R : Type} [CommRing R] {n : ℕ} : ∃ g : GL (Fin n) R, th g = 1 := by
  have tt : ∀ g : GL (Fin n) R, transposeInverse₃ (transposeInverse₃ g) = g := fun g => Units.ext (transpose_transpose _)
  refine ⟨transposeInverse₃ (th 1)⁻¹, ?_⟩
  have := th_mul (1 : GL (Fin n) R) (transposeInverse₃ (th 1)⁻¹)
  rw [one_mul, tt, mul_inv_cancel] at this
  exact this

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → MirabolicExpansion.St_co1 → LocalWhittakerFactorHasLevel → AdelicAnalysis.St_bas → ReductionTheory.St_mat → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientKeepsSatake → WhittakerOfDualFunction → UnramifiedPlacesFactoredIntegral := by
  intro hc _ _ _ hb hm hC h5 hd k _ _ _ m c v S T Φ Ξ w w' κ κ' κP κP' hv hST cΦ iΦ cΞ iΞ hS hF hF' h1 h1' hP hP' s
  have hne : ∀ u ∈ T.toList, u ≠ v := fun u hu e => Finset.disjoint_left.1 hST hv (e ▸ Finset.mem_toList.1 hu)
  have hdom : ∀ h : G k m, (∀ u ∉ S.erase v, NK u h) → ∀ u ∈ T.toList, NK u h := fun h hh u hu =>
    hh u fun e => Finset.disjoint_left.1 hST (Finset.mem_of_mem_erase e) (Finset.mem_toList.1 hu)
  have R : ∀ u ∈ T.toList, IsRightSphericalAt u κ := fun u hu x hx g => by
    obtain ⟨⟨a, ha⟩, _⟩ := hS u (Finset.mem_toList.1 hu)
    exact factorisation_right_invariant hc h5 cΦ hF h1 (hne u hu) ha x hx g
  have R' : ∀ u ∈ T.toList, IsRightSphericalAt u κ' := fun u hu x hx g => by
    obtain ⟨_, ⟨a, ha⟩⟩ := hS u (Finset.mem_toList.1 hu)
    exact factorisation_right_invariant hc h5 cΞ hF' h1' (hne u hu) ha x hx g
  have L : ∀ u ∈ T.toList, IsLeftUnipotentInvariantPair u κ κ' := fun u hu =>
    leftInvariant_of_equivariant hb hc hm (hne u hu) (factorisation_left_equivariant hc hm hC cΦ iΦ hF h1) (factorisation_left_equivariant hc hm hC cΞ iΞ hF' h1')
  obtain ⟨p, hp⟩ := th_pre (R := v.adicCompletion k) (n := m + 1)
  obtain ⟨p', hp'⟩ := th_pre (R := v.adicCompletion k) (n := m)
  have t1 : (w ∘ th) p ≠ 0 := by show w (th p) ≠ 0; rw [hp]; exact h1
  have t1' : (w' ∘ th) p' ≠ 0 := by show w' (th p') ≠ 0; rw [hp']; exact h1'
  have Ld : ∀ u ∈ T.toList, IsLeftUnipotentInvariantPair u (κ ∘ th) (κ' ∘ th) := fun u hu =>
    leftInvariant_of_equivariant hb hc hm (hne u hu) (factorisation_left_equivariant hc hm hC (cΦ.comp continuous_inverseTranspose₄) (rationalInvariant_comp_inverseTranspose hm iΦ) (factorisation_dual hc hm hd cΦ iΦ hF) t1)
      (factorisation_left_equivariant hc hm hC (cΞ.comp continuous_inverseTranspose₄) (rationalInvariant_comp_inverseTranspose hm iΞ) (factorisation_dual hc hm hd cΞ iΞ hF') t1')
  have P : ∀ g, κP g = κ (eraseComponents T.toList g) := fun g =>
    (hP g).1.trans ((hP _).2 fun u hu => localComponent_offL_eq_one hc _ _ u (Finset.mem_toList.2 hu))
  have P' : ∀ g, κP' g = κ' (eraseComponents T.toList g) := fun g =>
    (hP' g).1.trans ((hP' _).2 fun u hu => localComponent_offL_eq_one hc _ _ u (Finset.mem_toList.2 hu))
  have nd := T.nodup_toList
  constructor
  · unfold RamifiedPartIntegral
    refine setIntegral_congr_fun (measurableSet_unipotentCompact hb hc _) fun h hh => ?_
    show κP (up m.le_succ h) * κP' h * _ = κ (up m.le_succ h) * κ' h * _
    rw [P, P', core1 hc hm _ nd κ κ' (fun u hu => ⟨R u hu, R' u hu, L u hu⟩) h (hdom h hh)]
  · unfold RamifiedPartIntegral
    refine setIntegral_congr_fun (measurableSet_unipotentCompact hb hc _) fun h hh => ?_
    show κP (th (up m.le_succ h)) * κP' (th h) * _ = κ (th (up m.le_succ h)) * κ' (th h) * _
    have a := core1 hc hm _ nd (κ ∘ th) (κ' ∘ th) (fun u hu => ⟨isRightSphericalAt_comp_involution hc (R u hu), isRightSphericalAt_comp_involution hc (R' u hu), Ld u hu⟩) h (hdom h hh)
    rw [P, P', eraseComponents_involution hc hm _ nd κ R, eraseComponents_involution hc hm _ nd κ' R']
    exact congrArg (· * _) a.symm

end GeneralLinearForms.Proofs₂.InverseTranspose₂

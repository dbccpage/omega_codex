import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.ArchimedeanParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
noncomputable section
namespace ArtinGaloisProofs.EigenvalueSatakePieces

theorem multiset_eq_of_card_eq_of_esymm_eq {N : ℕ} {s t : Multiset ℂ} (hs : Multiset.card s = N) (ht : Multiset.card t = N)
    (h : ∀ k ∈ Finset.Icc 1 N, s.esymm k = t.esymm k) : s = t := by
  have hP : (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      (t.map fun a => Polynomial.X - Polynomial.C a).prod := by
    ext k
    by_cases hk : k ≤ N
    · rw [Multiset.prod_X_sub_C_coeff s (hs ▸ hk), Multiset.prod_X_sub_C_coeff t (ht ▸ hk), hs, ht]
      congr 1
      by_cases h0 : N - k = 0
      · rw [h0]; simp [Multiset.esymm]
      · exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega
      · rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega
  have := congrArg Polynomial.roots hP
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem card_sat {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin N)) (u : RamanujanSelberg.Pl E) (hs : (π.loc u).Sph) :
    (AutomorphicTensorProduct.sat (π.loc u)).card = N := by
  obtain ⟨-, -, hS, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds E N π u
  obtain ⟨α, hα⟩ := hS.1 hs
  rw [AutomorphicTensorProduct.sat_of_hecke hα]
  simp

theorem loc_ev {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)}
    {S : Finset (RamanujanSelberg.Pl E)} (a : L.Act (AutomorphicCohomology.TS S N)) (θ : AutomorphicCohomology.TS S N →ₐ[ℂ] ℂ)
    (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) (hs : AutomorphicCohomology.IsSph a) {Pi : AutomorphicRepresentationsGL.Cusp E (Fin N)} (hloc : ArtinGalois.RCt.LocEig a θ Pi)
    (v : RamanujanSelberg.Pl E) (hv : v ∉ S) (j : Fin N) :
    (Pi.loc v).Sph ∧ θ (MvPolynomial.X (⟨v, hv⟩, j)) = UnitaryTraceFormula.ev v N (j.val + 1) (AutomorphicTensorProduct.sat (Pi.loc v)) := by
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨sph, ?_⟩
  have hk : j.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N (j.val + 1))).Finite := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E v N (UnitaryTraceFormula.tk v N (j.val + 1))).1
  have e1 := heig (MvPolynomial.X (⟨v, hv⟩, j)) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N (j.val + 1)))
    (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ hf]; exact hs (⟨v, hv⟩, j))
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf] at e1
  have Lc := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) (j.val + 1) (Finset.mem_Icc.1 hk).2
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)

theorem eq_of_loc {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)}
    {S : Finset (RamanujanSelberg.Pl E)} (a : L.Act (AutomorphicCohomology.TS S N)) (θ : AutomorphicCohomology.TS S N →ₐ[ℂ] ℂ)
    (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) (hs : AutomorphicCohomology.IsSph a) {Pi Pi' : AutomorphicRepresentationsGL.Cusp E (Fin N)} (h1 : ArtinGalois.RCt.LocEig a θ Pi)
    (h2 : ArtinGalois.RCt.LocEig a θ Pi') : Pi = Pi' := by
  refine ArtinGaloisProofs.WeightConventionPairing.same hN Pi Pi' ?_
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  have s1 := (loc_ev hN a θ hL hs h1 v hv ⟨0, hN⟩).1
  have s2 := (loc_ev hN a θ hL hs h2 v hv ⟨0, hN⟩).1
  refine multiset_eq_of_card_eq_of_esymm_eq (card_sat Pi v s1) (card_sat Pi' v s2) fun k hk => ?_
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
  have e1 := (loc_ev hN a θ hL hs h1 v hv ⟨k - 1, by omega⟩).2
  have e2 := (loc_ev hN a θ hL hs h2 v hv ⟨k - 1, by omega⟩).2
  have e := e1.symm.trans e2
  simp only [Nat.sub_add_cancel k1, UnitaryTraceFormula.ev] at e
  have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  refine mul_left_cancel₀ ?_ e
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => q0 h.1
end ArtinGaloisProofs.EigenvalueSatakePieces

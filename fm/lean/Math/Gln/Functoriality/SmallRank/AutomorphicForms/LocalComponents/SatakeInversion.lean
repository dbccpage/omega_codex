import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.SatakeMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
section
open NumberField Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem satakeConjEqInverse_of_shalika (hS : RankinSelbergTheory.Sha) : SatakeConjEqInverse := by
  intro k _ n π v hn u hs
  have hT := Filter.eventually_cofinite.1 (sph_ae π)
  let α' : AutomorphicTensorProduct.Pl k → Fin n → ℂ := fun w =>
    if h : (π.loc w).Sph then (sph_clause π w h).1.choose else 0
  have sα : RankinSelbergTheory.Sat π hT.toFinset α' := fun w hw => by
    have h : (π.loc w).Sph := by simpa using hw
    simp only [α', dif_pos h]; exact (sph_clause π w h).1.choose_spec.1
  have hv : v ∉ hT.toFinset := by simpa using hs
  have e : AutomorphicTensorProduct.sat (π.loc v) = AutomorphicRepresentationsGL.ms (α' v) := by
    simp only [α', dif_pos hs]; exact (sph_clause π v hs).1.choose_spec.2
  obtain ⟨γ, sγ, hγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_bar sα
  obtain ⟨-, zα, sqα, hzα⟩ := sα v hv
  obtain ⟨-, zγ, sqγ, hzγ⟩ := sγ v hv
  have s1 := supp_borel (x := ptV k v) (loc_good π v) sqα
  have s2 := supp_borel (x := ptV k v) (loc_good (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v) sqγ
  have d1 : LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂ (AutomorphicTensorProduct.localComponentClass π v) (AutomorphicTensorProduct.localComponentClass (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v) := LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual (loc_good π v) (loc_good _ v)
    ((LocalCoefficients.locF_holds k n π v).2.2.2.2.2.2.2 u (RankinSelbergTheory.HeckeEigenvalueBound.bar π) rfl)
  have d2 : LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂ (AutomorphicTensorProduct.localComponentClass π v) (mirrorClass (AutomorphicTensorProduct.localComponentClass π v)) :=
    LocalHarmonicAnalysis.ClassTwistDual.DU_thc_of_GP (LocalHarmonicAnalysis.ClassTwistDual.hy (psi_good v)) (generic_localComponent hS π v hn)
  have eb : AutomorphicTensorProduct.localComponentClass (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v = mirrorClass (AutomorphicTensorProduct.localComponentClass π v) := d1.uniq d2
  have hd : 0 < dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [rank_localComponent]; exact hn
  change supp (AutomorphicTensorProduct.localComponentClass (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v) = _ at s2
  rw [eb, support_classDual hd] at s2
  change supp (AutomorphicTensorProduct.localComponentClass π v) = _ at s1
  rw [s1, Multiset.map_map] at s2
  have s3 : ((Finset.univ.val.map zα).map Neg.neg).map (fun z => ch (nu (ptV k v) z)) =
      (Finset.univ.val.map zγ).map fun z => ch (nu (ptV k v) z) := by
    rw [← s2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply, classDual_character, nu_neg]
  have s4 := map_qPow_eq_of_map_charClass_eq s3
  rw [e]
  calc (AutomorphicRepresentationsGL.ms (α' v)).map (starRingEnd ℂ) = AutomorphicRepresentationsGL.ms (γ v) := by rw [hγ v hv, AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Multiset.map_map]; rfl
    _ = (Finset.univ.val.map zγ).map (fun z => (SymplecticTransfer.qv (ptV k v).v : ℂ) ^ (-z)) := by
      rw [AutomorphicRepresentationsGL.ms, Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => hzγ a
    _ = ((Finset.univ.val.map zα).map Neg.neg).map (fun z => (SymplecticTransfer.qv (ptV k v).v : ℂ) ^ (-z)) := s4.symm
    _ = (AutomorphicRepresentationsGL.ms (α' v)).map (·⁻¹) := by
      rw [AutomorphicRepresentationsGL.ms, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp_apply, hzα a, Complex.cpow_neg, inv_inv]
      rfl
theorem exponentBounds_of_nonvanishing (hS : RankinSelbergTheory.Sha) (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (h3 : TwistedFactorsNonvanishingRightOfHalf) : LocalExponentBounds := exponentBounds_of_satakeConj_of_nonvanishing hS hJ hN (satakeConjEqInverse_of_shalika hS) h3
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions
theorem glob (hS : RankinSelbergTheory.Sha) : Glob := CuspFormLocalComponents₂.glob' hS
theorem exponentBounds_of_nonvanishingRightOfHalf (hS : RankinSelbergTheory.Sha) (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (h3 : CuspFormLocalComponents₂.TwistedFactorsNonvanishingRightOfHalf) : LocalExponentBounds := CuspFormLocalComponents₂.exponentBounds_of_nonvanishing hS hJ hN h3
theorem hasProd_eulerProduct_of_one_lt_re (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {k : Fld} [NumberField k] {n m : ℕ}
    {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) :
    ∃ f, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s) :=
  CuspFormLocalComponents₂.ent_core hS hP hE hN hn hm u u' J hD
theorem exists_entire_hasProd_dual_eulerProduct (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {k : Fld} [NumberField k] {n m : ℕ}
    {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) :
    ∃ fd, Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧ RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => ((Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (fd s) :=
  CuspFormLocalComponents₂.exists_entire_hasProd_dual_lPolynomial hS hP hE hN hn hm u u' J hD
theorem fe2 (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {k : Fld} [NumberField k] {n m : ℕ}
    {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) {a b : ℂ → ℂ} (hG : RankinSelbergTheory.Gam π π' a b) :
    ∃ f fd : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s)) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => ((Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (fd s)) ∧
      ∀ s, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ v, ε v (1 - s)) * fd s :=
  CuspFormLocalComponents₂.fe2 hS hP hE hN hn hm u u' J hD hG
end BaseChangeAndInduction
end
end

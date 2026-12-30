import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.ConjugateSymmetry
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.DualLocalRoots
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DualEulerProductMatch
open LocalCorrespondence (lf WD)
open ArtinGalois.Par

variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem conj_data (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (h g : RamanujanSelberg.Form k) (hh : ArtinGalois.Aut.Sph h.φ) (hg : ArtinGalois.Aut.Sph g.φ)
    (hae : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (star (ArtinGalois.Pair.cuspFormDatum h))) :
    g.n = h.n ∧ ∀ w : RamanujanSelberg.Pl k, ArtinGalois.PW.roots g w = (ArtinGalois.PW.roots h w).map (starRingEnd ℂ) := by
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  have hNP : ArtinGalois.BaseChangeIntermediate.NearPar := hP.2.2.2.2.2.2.2.2.2.2.1
  have hops := ArtinGalois.EN.nOpsEx_holds hllc a ε r hL k k
  obtain ⟨δ, hδ0⟩ := (hP.1.comp a ε r hL k (ArtinGalois.Par.single h) (fun _ => hh)).1
  have hδ : OfForm r h δ := (hops.2.2.2.2.2 h δ).1 hδ0
  obtain ⟨δ', hd⟩ := (hops.1 δ δ).2.1
  have hδ' : OfForm r g δ' := (hP.2.1 a ε r hL k h g δ δ' hδ hg).1 hd hae
  refine ⟨hδ'.1.trans (hd.1.symm.trans hδ.1.symm), fun w => ?_⟩
  obtain ⟨Φ, hΦ⟩ := (hllc.2.1.1 (lf w)).2.2
  rw [(ArtinGaloisProofs.a12_l1d.roots_eq hP.1 hNP hL hg hδ' hΦ).1, (ArtinGaloisProofs.a12_l1d.roots_eq hP.1 hNP hL hh hδ hΦ).1]
  obtain ⟨e, hdv, -⟩ := hd
  rw [← rt_cast_eq e (δ.fin w) Φ]
  exact roots_dual_eq_map_conj (small_cast e (ArtinGaloisProofs.a12_l1d.small_fam hP.1 hL hh hδ w))
    (ArtinGaloisProofs.a12_l1d.small_fam hP.1 hL hg hδ' w) (hdv w) hΦ

theorem dualLFactorInv_S (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k)
    (hm : Tw.Member e t f) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (φ χ ψ ψ' η φ' : Fam k)
    (hφ : OfForm r f φ) (hχ : Dual φ χ) (hd : Dual ψ ψ') (hT : IsTensorFamily₃ φ ψ' η) (hD : Dual η φ') (hr : ψ.n < φ.n)
    (v : RamanujanSelberg.Pl k) (hv : v ∈ Tw.S) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) : (φ'.fin v).WeilDeligneLFactorInv Φ s = 1 := by
  have hIT : ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, hχv, -⟩ := hχ
  obtain ⟨h2, hdv, -⟩ := hd
  obtain ⟨h3, hDv, -⟩ := hD
  have ht := ArtinGaloisProofs.FunctionalEquationOperations.isTensor_dual (hT.1 v) (dual_uncast h1 (hχv v)) (ArtinGaloisProofs.LocalParameterResInd.dual_symm (hdv v))
    (dual_uncast h3 (hDv v))
  have hirr := dual_irr (dual_uncast h1 (hχv v)) (ArtinGaloisProofs.TensorFunctionalEquation.parameter_irreducible_of_mem_S hP Tw e t f hm hL φ hφ v hv)
  have hl : η.n = φ.n * ψ'.n := ht.1
  have hr' : ψ'.n < φ.n := h2 ▸ hr
  have := hIT (lf v) φ.n ψ'.n _ _ (hl ▸ (h3.symm ▸ φ'.fin v : WD (lf v) η.n)) hr' hirr
    (ArtinGaloisProofs.TensorFunctionalEquation.isTensor_cast hl ht) Φ s hΦ
  rwa [ArtinGaloisProofs.TensorFunctionalEquation.inverseLFactor_cast, ArtinGaloisProofs.TensorFunctionalEquation.inverseLFactor_cast] at this

theorem loc_dual (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f g h : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (hh : ArtinGalois.Aut.Sph h.φ)
    (hae : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (star (ArtinGalois.Pair.cuspFormDatum h))) (φ χ ψ ψ' η φ' : Fam k)
    (hφ : OfForm r f φ) (hχ : Dual φ χ) (hψ : OfForm r g ψ) (hd : Dual ψ ψ') (hT : IsTensorFamily₃ φ ψ' η) (hD : Dual η φ')
    (w : RamanujanSelberg.Pl k) (tw : Multiset ℂ) (hsat : RamanujanSelberg.Sat w f.φ tw) (ht1 : ∀ α ∈ tw, ‖α‖ = 1) (Φ : (lf w).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s s' : ℂ) (hs : 1 < s.re) (hs' : s' = conj s) :
    ∃ L : ℂ, HasSum (fun j : ℕ => conj (ArtinGaloisProofs.TensorFunctionalEquation.psm tw (j + 1) * ArtinGaloisProofs.TensorFunctionalEquation.psm (ArtinGalois.PW.roots h w) (j + 1) *
      (((lf w).q : ℂ) ^ (-s')) ^ (j + 1) / ((j : ℂ) + 1))) L ∧ Complex.exp L = ((φ'.fin w).WeilDeligneLFactorInv Φ s)⁻¹ := by
  subst hs'
  have hops := ArtinGalois.EN.nOpsEx_holds hP.1.llc a ε r hL k k
  have hχF : OfForm r (ArtinGaloisProofs.TensorFunctionalEquation.conjForm f) χ :=
    (hP.2.1 a ε r hL k f (ArtinGaloisProofs.TensorFunctionalEquation.conjForm f) φ χ hφ (ArtinGaloisProofs.TensorFunctionalEquation.sph_conj f hf)).1 hχ
      (ArtinGaloisProofs.TensorFunctionalEquation.satakeData_conjForm_ae_eq_star f hf)
  obtain ⟨η'', hT''⟩ := (hops.1 χ ψ).1
  have ht1' : ∀ α ∈ tw.map (starRingEnd ℂ), ‖α‖ = 1 := by
    intro α hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    rw [Complex.norm_conj]; exact ht1 β hβ
  obtain ⟨L, hL1, hL2⟩ := ArtinGaloisProofs.TensorFunctionalEquation.local_sum hP hL (ArtinGaloisProofs.TensorFunctionalEquation.conjForm f) g (ArtinGaloisProofs.TensorFunctionalEquation.sph_conj f hf) hg χ ψ
    η'' hχF hψ hT'' w (tw.map (starRingEnd ℂ)) (ArtinGaloisProofs.TensorFunctionalEquation.sat_conj hsat) ht1' Φ hΦ s hs
  refine ⟨L, ?_, ?_⟩
  · have hr := (conj_data hP hL h g hh hg hae).2 w
    have hpsm : ∀ (b : Multiset ℂ) (m : ℕ), ArtinGaloisProofs.TensorFunctionalEquation.psm (b.map (starRingEnd ℂ)) m = conj (ArtinGaloisProofs.TensorFunctionalEquation.psm b m) :=
      fun b m => by simp [ArtinGaloisProofs.TensorFunctionalEquation.psm, Multiset.map_map, map_multiset_sum]
    have hz : conj (((lf w).q : ℂ) ^ (-conj s)) = ((lf w).q : ℂ) ^ (-s) := by
      rw [conj_natCast_cpow₂]; simp
    convert hL1 using 1
    funext j
    rw [hr, hpsm, hpsm]
    simp only [map_mul, map_div₀, map_pow, hz, map_add, map_one, Complex.conj_natCast]
  · rw [hL2]
    obtain ⟨h1, hχv, -⟩ := hχ
    obtain ⟨h2, hdv, -⟩ := hd
    obtain ⟨h3, hDv, -⟩ := hD
    have ht := isTensor_of_cast h1 h2 (ArtinGaloisProofs.FunctionalEquationOperations.isTensor_dual (hT.1 w) (dual_uncast h1 (hχv w))
      (ArtinGaloisProofs.LocalParameterResInd.dual_symm (hdv w)) (dual_uncast h3 (hDv w)))
    rw [Linv_eq_of_isTen (hT''.1 w) ht Φ s, ArtinGaloisProofs.TensorFunctionalEquation.inverseLFactor_cast]
end ArtinGaloisProofs.DualEulerProductMatch

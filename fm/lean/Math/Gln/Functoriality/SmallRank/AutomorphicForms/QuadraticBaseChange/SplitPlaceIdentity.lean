import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RamifiedGammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem psi_eq {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : pψ e (ψv w) = ψv v := AddChar.ext _ _ fun b => addChar_isSplitCompletionIso_incl hs b

theorem nu_pull' {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (tp : IsNormPreservingLocalIso e) (z : ℂ) :
    pull e.toRingHom (ch (nu (ptV k' w) z)) = ch (nu (ptV k v) z) := by
  rw [pull_character_class, nu_pull tp]

theorem cont_inv' {x : Pt} {χ : Chr x} (h : Continuous χ) : Continuous (⇑(χ⁻¹ : Chr x)) := by
  show Continuous fun u => (χ u)⁻¹; exact h.inv

theorem irr_nu {x : Pt} (Z : Multiset ℂ) (hb : ∀ z ∈ Z, |z.re| < 1 / 2) :
    IrrM (psi x) (Z.map fun z => ch (nu x z)) := by
  have := irreducible_product_chars_of_small_exponent (WeilDeligneTheory.F.psi_good x) (Z.map fun z => nu x z) (fun χ hχ => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hχ; exact nu_cont z) fun χ hχ => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hχ; exact ⟨z.re, hb z hz, AutomorphicTensorProduct.norm_nu z⟩
  rwa [Multiset.map_map] at this

variable {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem split_w_sph (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin 2)} (hu : π.Unitary)
    {θ μ : Hecke k'} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k (und C.le w)).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) (und C.le w) w e)
    (hf : fd C.le w = 1) (hs : (π.loc (und C.le w)).Sph) (s' : ℂ) :
    ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
      evq (und C.le w) (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv (und C.le w)) (pull e.toRingHom (ch (lch θ w * lch μ w))) (localComponentClass π (und C.le w))) s' ∧
    ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
      evq (und C.le w) (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv (und C.le w)) (pull e.toRingHom (ch ((lch θ w)⁻¹ * (lch μ w)⁻¹)))
        (mirrorClass (localComponentClass π (und C.le w)))) s' := by
  obtain ⟨Z, hZ, hb, -⟩ := sph_supp hG hE hu hs
  have tp := splE_incl he hf
  obtain ⟨hgood, hgen, -, hdm, hgp, -⟩ := hG k 2 π (und C.le w) two_pos
  have G' := WeilDeligneTheory.F.psi_good (ptV k (und C.le w))
  have G := WeilDeligneTheory.F.psi_good (ptV k' w)
  have ha : 0 < dm (localComponentClass π (und C.le w)) := by rw [hdm]; norm_num
  rw [Dw_eq_map_of_supp_eq_unramified hs hZ, Multiset.map_map, Multiset.map_map]
  constructor
  · exact split_sph_L tp G G' (psi_eq he) (nu_pull' tp) (continuous_heckeChar_localChar μ w) (continuous_heckeChar_localChar θ w) ha hgp hZ
      (AutomorphicTensorProduct.irr_of_sph G' two_pos hgood hgen hs) s'
  · have hZ' : supp (mirrorClass (localComponentClass π (und C.le w))) = (Z.map Neg.neg).map fun z => ch (nu (ptV k (und C.le w)) z) := by
      rw [support_classDual ha, hZ, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp, classDual_character, nu_neg]
    have := split_sph_L tp G G' (psi_eq he) (nu_pull' tp) (cont_inv' (continuous_heckeChar_localChar μ w)) (cont_inv' (continuous_heckeChar_localChar θ w))
      (by rw [rank_classDual]; exact ha) (hgp.dualClass_generic G') hZ' (hZ' ▸ irr_nu _ fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz; simpa using hb y hy) s'
    refine Eq.trans ?_ this
    rw [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp, classDual_character, nu_neg]
    congr 2
    rw [mul_inv (lch θ w) (nu (ptV k' w) z)]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem dualL_split_place_nonspherical (hG : Glob) (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin 2)} {θ μ : Hecke k'} {w : AutomorphicTensorProduct.Pl k'}
    {e : (ptV k (und C.le w)).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) (und C.le w) w e)
    (hU : ∀ e', IsSplitCompletionIso (incl C.le) (und C.le w) w e' → e' = e)
    (hf : fd C.le w = 1) (hn : ¬ (π.loc (und C.le w)).Sph) (s' : ℂ) :
    ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
      evq (und C.le w) (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv (und C.le w)) (pull e.toRingHom (ch (lch θ w * lch μ w))) (localComponentClass π (und C.le w))) s' ∧
    ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
      evq (und C.le w) (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv (und C.le w)) (pull e.toRingHom (ch ((lch θ w)⁻¹ * (lch μ w)⁻¹)))
        (mirrorClass (localComponentClass π (und C.le w)))) s' := by
  have tp := splE_incl he hf
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π (und C.le w) two_pos
  have G' := WeilDeligneTheory.F.psi_good (ptV k (und C.le w))
  have G := WeilDeligneTheory.F.psi_good (ptV k' w)
  have ha : 0 < dm (localComponentClass π (und C.le w)) := by rw [hdm]; norm_num
  rw [Dw_eq_singleton_of_split hn he hU, Multiset.map_singleton, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.prod_singleton]
  refine ⟨localL_split_nonspherical tp G (psi_eq he) (continuous_heckeChar_localChar μ w) (continuous_heckeChar_localChar θ w) ha hgp s', ?_⟩
  rw [classDual_twist, ← pull_classDual, classDual_character]
  exact localL_split_nonspherical tp G (psi_eq he) (cont_inv' (continuous_heckeChar_localChar μ w)) (cont_inv' (continuous_heckeChar_localChar θ w))
    (by rw [rank_classDual]; exact ha) (hgp.dualClass_generic G') s'

theorem split_w_gam (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin 2)} (hu : π.Unitary)
    {θ μ : Hecke k'} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k (und C.le w)).K ≃+* (ptV k' w).K}
    (he : IsSplitCompletionIso (incl C.le) (und C.le w) w e) (hU : ∀ e', IsSplitCompletionIso (incl C.le) (und C.le w) w e' → e' = e)
    (hf : fd C.le w = 1) :
    MeromorphicEq (fun s' => ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => gam (ch (lch μ w)) a (ψv w) s').prod)
      (gam (pull e.toRingHom (ch (lch θ w * lch μ w))) (localComponentClass π (und C.le w)) (ψv (und C.le w))) := by
  have tp := splE_incl he hf
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π (und C.le w) two_pos
  have G' := WeilDeligneTheory.F.psi_good (ptV k (und C.le w))
  have G := WeilDeligneTheory.F.psi_good (ptV k' w)
  have ha : 0 < dm (localComponentClass π (und C.le w)) := by rw [hdm]; norm_num
  by_cases hs : (π.loc (und C.le w)).Sph
  · obtain ⟨Z, hZ, -, -⟩ := sph_supp hG hE hu hs
    rw [Dw_eq_map_of_supp_eq_unramified hs hZ]
    simp only [Multiset.map_map]
    exact split_sph_gam tp G G' (psi_eq he) (nu_pull' tp) (continuous_heckeChar_localChar μ w) (continuous_heckeChar_localChar θ w) ha hgp hZ
  · rw [Dw_eq_singleton_of_split hs he hU]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    exact MeromorphicEq.of_eq fun s' => by rw [gammaFactor_twist_pull tp G (psi_eq he) (continuous_heckeChar_localChar μ w) (continuous_heckeChar_localChar θ w) ha hgp]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end

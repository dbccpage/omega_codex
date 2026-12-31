import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.RealTrace
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology Matrix NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

theorem conj_trp_eq_self_of_inert {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (p : (base T).P) (h : ¬ (base T).split (pl p)) :
    conj ((W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2) = (W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2 := by
  have h' : ¬ (base T).split (pl p) := h
  have h2 : ¬ (places k).split (pl p) := h
  unfold TowerWithFamilies.tracePowerAtPrime
  rw [if_neg h']
  show conj (((pointAt Tw n i τ.1 (pl p)).val.val ^ deg p).trace) = ((pointAt Tw n i τ.1 (pl p)).val.val ^ deg p).trace
  unfold pointAt
  rw [if_neg h2]
  split_ifs with hl
  · unfold mkG
    split_ifs with hm
    · exact trace_real_of_pair (dd n hl.choose) (sig n) (sig_invol n) (dd_sig_eq_inv n _) hm.choose _
    · simp; left; exact map_ofNat _ 2
  · simp; left; exact map_ofNat _ 2

end ArtinGaloisProofs.MeanTestUnramified

import Gln.ArtinConjecture.GaloisFields.PadicGroups.TorusSupport.SortedCharacters
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SortedCuspidalProduct
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LinkedSegments
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.JacquetModulePairing
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
open NumberField Matrix DworkFamily.St
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq_of_rIso class_reindex iso_of_class_eq₂ dm_class_eq_card good_cl supp dm)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.TorusCuspidalSupport
open ArtinGaloisProofs.l3b

theorem iso_tr {x : LocalCorrespondence.LF} {n : ℕ} {U V W : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso U V) (g : LocalCorrespondence.WD.Iso V W) : LocalCorrespondence.WD.Iso U W := by
  obtain ⟨X, a, b⟩ := h
  obtain ⟨Y, c, d⟩ := g
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, c, Matrix.mul_assoc, a, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, d, Matrix.mul_assoc, b, Matrix.mul_assoc]

theorem fwd {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n : ℕ} (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hV : LocalCorrespondence.WD.Iso (r _ n τ) V)
    (U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1) (hU : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ μ : Fin n → Chr (WeilDeligneTheory.ptV k v), (∀ i, Continuous (μ i)) ∧ (∀ i g, (U i).ρ g 0 0 = μ i (a _ g)) ∧
      supp (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i) := by
  choose σ hσ using fun i => hL.2.2.surj _ 1 (U i)
  choose μ hc hcl hg hcc using fun i => one_of (σ i)
  have hsc : ∀ i w, sc (U i) w = μ i (a _ w) := fun i w => par_chr hL (hσ i) (hcc i) w
  have ht : ∀ i, ∃ t : ℝ, ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (WeilDeligneTheory.ptV k v).K)‖ ^ t := fun i =>
    ⟨LocalHarmonicAnalysis.GeometricLemma.nx (ch (μ i)), fun z => by
      have := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (BaseChangeAndInduction.cuspidal_charClass (hc i)) z
      rwa [BaseChangeAndInduction.centralChar_charClass (hc i), BaseChangeAndInduction.dim_charClass (hc i), Nat.cast_one, one_mul] at this⟩
  choose t ht using ht
  obtain ⟨L, hs, hLm, -, hpos, hn⟩ := sorted_chars μ hc
  obtain ⟨τ', hQ⟩ := exists_lq L hpos hn
  have h1 := lang_sorted hL τ' μ σ hc t ht hcl (fun i w => by rw [← iso_sc (hσ i), hsc]) L hs hLm hQ
  have h2 : LocalCorrespondence.WD.IsSum (fun i => r _ 1 (σ i)) 0 V := isSum_congr_summands hU hσ
  have hτ : τ.Iso τ' := (hL.2.2.inj _ n τ τ').2 (iso_tr hV (sum_iso h2 h1))
  refine ⟨μ, hc, fun i g => hsc i g, ?_⟩
  rw [cl_iso hτ, LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal (LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂.sq hQ) fun c hcL => ?_, hLm]
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ((Multiset.coe_eq_coe.1 (hLm.trans (Fin.univ_val_map _))).mem_iff.1 hcL)
  exact BaseChangeAndInduction.cuspidal_charClass (hc i)

end ArtinGaloisProofs.TorusCuspidalSupport

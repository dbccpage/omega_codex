import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.EulerFactors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.SupportComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.UnitarySupportParameter
open NumberField IsDedekindDomain Matrix DworkFamily.St
open LocalHarmonicAnalysis.LinkedSegments (cl cl_eq_of_rIso supp)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {U V W : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso U V) (g : LocalCorrespondence.WD.Iso V W) : LocalCorrespondence.WD.Iso U W := by
  obtain ⟨X, a, b⟩ := h
  obtain ⟨Y, c, d⟩ := g
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, c, Matrix.mul_assoc, a, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, d, Matrix.mul_assoc, b, Matrix.mul_assoc]

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {U V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso U V) : LocalCorrespondence.WD.Iso V U := by
  obtain ⟨X, a, b⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · rw [Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rw [Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← b w, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem loc_cl {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G k n → ℂ}
    (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hl : RamanujanSelberg.Link φ π) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) :
    cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ σ) = AutomorphicTensorProduct.localComponentClass π v :=
  cl_eq_of_rIso (x := WeilDeligneTheory.ptV k v) ⟨σ.smooth, irred_of σ⟩
    (RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn h.1 h.2 π hl)

theorem par_eta {k : Fld} [NumberField k] {w : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k 1 → ℂ} (p : AutomorphicRepresentationsGL.Cusp k (Fin 1)) (hl : RamanujanSelberg.Link φ p)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) :
    ∃ η : Chr (WeilDeligneTheory.ptV k w), Continuous η ∧ AutomorphicTensorProduct.localComponentClass p w = ch η ∧ ∀ w', sc V w' = η (a _ w') := by
  obtain ⟨σ, hs, hiso⟩ := hV
  obtain ⟨η, hc, hcl, -, hcc⟩ := one_of σ
  exact ⟨η, hc, (loc_cl one_pos p hl hs).symm.trans hcl, fun w' => par_chr hL hiso hcc w'⟩

theorem main {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ} (hn : 0 < n)
    (ψ : RamanujanSelberg.G k' 1 → ℂ) (hψ : RamanujanSelberg.IsCuspForm ψ) (φ : RamanujanSelberg.G k n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ)
    (hw : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      ArtinGalois.Aut.WeakInd (ArtinGalois.Fam.mkF one_pos ψ hψ) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ hφ, fun _ => 0⟩)
    (v : RamanujanSelberg.Pl k) {ι : Type} [Fintype ι]
    (wv : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ι ≃ {w : RamanujanSelberg.Pl k' // w.under (𝓞 k) = v})
    (e : ∀ i, LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf (wv i).1))
    (hov : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ∀ i, (e i).Over)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (P : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf (wv i).1) 1)
    (hP : ∀ i, ArtinGalois.Aut.HasFiniteLocalParameter r (wv i).1 ψ (P i))
    {Vi : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (hI : LocalCorrespondence.WD.IsInd e P Vi) {U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1} (hU : LocalCorrespondence.WD.IsSum U 0 Vi) :
    ArtinGalois.Fam.IsToralAt v φ ∧ ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → LocalCorrespondence.WD.IsSum U 0 V := by
  obtain ⟨π, u, hl⟩ := RamanujanSelberg.down k (ArtinGalois.Fam.mkF hn φ hφ)
  obtain ⟨p, u', hl'⟩ := RamanujanSelberg.down k' (ArtinGalois.Fam.mkF one_pos ψ hψ)
  have he := euler hn ψ hψ hw.1 φ hφ hw π hl p hl'
  have hη : ∀ i, ∃ η : Chr (WeilDeligneTheory.ptV k' (wv i).1), Continuous η ∧ AutomorphicTensorProduct.localComponentClass p (wv i).1 = ch η ∧
      ∀ w', sc (P i) w' = η (a _ w') := fun i => par_eta p hl' hL (hP i)
  obtain ⟨μ, hm, hsc, hu, hsup⟩ := core π hn p u u' he v wv e hov hL P hη hI hU
  choose σ hσ using fun i => hL.2.2.surj _ 1 (U i)
  have hσc : ∀ i, cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ (σ i)) = ch (μ i) := fun i => by
    obtain ⟨c, hc, hcl, -, hcc⟩ := one_of (σ i)
    rw [hcl]; congr 1
    ext b
    obtain ⟨w, rfl⟩ := (hL.1 (LocalCorrespondence.lf v)).1 b
    exact (par_chr hL (hσ i) hcc w).symm.trans (hsc i w)
  have key : ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → LocalCorrespondence.WD.IsSum U 0 V := fun V hV => by
    obtain ⟨τ, hτ, hV⟩ := hV
    have hsupp : supp (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i) := by
      rw [loc_cl hn π hl hτ, ← hsup, AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind]
    have := lang_supp hL hn τ μ σ hm hu hσc (fun i w => by rw [← iso_sc (hσ i), hsc]) hsupp
    refine isSum_of_iso₂ ?_ hV
    exact isSum_congr_summands this fun i => iso_symm (hσ i)
  refine ⟨fun a' ε' r' hL' V hV => ⟨U, ?_, fun i j _ heq => ?_⟩, key⟩
  · obtain ⟨τ, hτ, hV⟩ := hV
    exact key V ⟨τ, hτ, iso_trans (llc.2.2.2.2.2.1 a ε r a' ε' r' hL hL' _ _ τ) hV⟩
  · obtain ⟨g, hg⟩ := nrm_ne (k := k) (v := v)
    have h1 : sc (U i) g = LocalCorrespondence.LF.nrm 1 g * sc (U j) g := heq g
    rw [hsc, hsc] at h1
    have h2 := congrArg (‖·‖) h1
    simp only [norm_mul, hu, mul_one] at h2
    exact hg h2.symm

end ArtinGaloisProofs.l3b

theorem ArtinGalois.Fam.l3b_holds : ArtinGalois.Fam.L3b := by
  intro K1 K' _ _ h n hn ψ hψ φ hφ _ hw v ι _ wv e he a ε r hL P hP Vi hI U hU
  exact ArtinGaloisProofs.l3b.main (h := h) hn ψ hψ φ hφ hw v wv e he hL P hP hI hU

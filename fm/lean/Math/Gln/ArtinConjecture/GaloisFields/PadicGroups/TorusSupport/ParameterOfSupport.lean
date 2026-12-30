import Gln.ArtinConjecture.GaloisFields.PadicGroups.TorusSupport.SupportOfParameter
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

theorem weilDeligne_iso_refl₂ {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.Iso V V := ⟨1, by simp, fun w => by simp⟩

theorem irr_chr {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (μ : Chr (WeilDeligneTheory.ptV k v)) (hc : Continuous μ) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1, cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ σ) = ch μ ∧ ∀ w, sc (r _ 1 σ) w = μ (a _ w) := by
  obtain ⟨ρ, g, e⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_surj (x := WeilDeligneTheory.ptV k v) (Fin 1) (ch μ) (by rw [BaseChangeAndInduction.dim_charClass hc]; exact one_pos)
    (by rw [BaseChangeAndInduction.dim_charClass hc, Fintype.card_fin])
  let σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1 := ⟨ρ.Y, ρ.π, g.1, RegularReciprocity.WeilDeligneComparison₂.irr_of' g.2⟩
  have hσ : cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ σ) = ch μ := e
  obtain ⟨η, hη, hcl, -, hcc⟩ := one_of σ
  obtain rfl : η = μ := TameTaylorWilesSystems.S1.characterClass_injective (hcl.symm.trans hσ)
  exact ⟨σ, hσ, fun w => par_chr hL (weilDeligne_iso_refl₂ _) hcc w⟩

theorem conv {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n : ℕ} (hn0 : 0 < n) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (μ : Fin n → Chr (WeilDeligneTheory.ptV k v)) (hc : ∀ i, Continuous (μ i))
    (hb : ∀ i, ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (WeilDeligneTheory.ptV k v).K)‖ ^ t)
    (hs : supp (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i)) :
    ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsSum U 0 (r _ n τ) ∧ ∀ i g, (U i).ρ g 0 0 = μ i (a _ g) := by
  choose t htb ht using hb
  choose σ hσ hsc using fun i => irr_chr hL (μ i) (hc i)
  have hnx : ∀ i, LocalHarmonicAnalysis.GeometricLemma.nx (ch (μ i)) = t i := fun i => normExponent_character (hc i) (ht i)
  obtain ⟨L, hsL, hLm, hmem, -, -⟩ := sorted_chars μ hc
  have g : (underlyingRep₂ τ).Good := ⟨τ.smooth, irred_of τ⟩
  obtain ⟨M, hM, hEL⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) (by rw [dm_class_eq_card g]; simpa using hn0)
  have hMs : (M : Multiset (Cl (WeilDeligneTheory.ptV k v))) = L := ((LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq hEL).supp_eq_of_subquotient_supercuspidal hM).symm.trans (hs.trans hLm.symm)
  have hperm : M.Perm L := Multiset.coe_eq_coe.1 hMs
  have hmemM : ∀ c ∈ M, ∃ i, c = ch (μ i) := fun c hcM => hmem c (hperm.mem_iff.1 hcM)
  have close : ∀ l : List (Cl (WeilDeligneTheory.ptV k v)), (∀ c ∈ l, ∃ i, c = ch (μ i)) →
      ∀ c ∈ l, ∀ d ∈ l, |LocalHarmonicAnalysis.GeometricLemma.nx c - LocalHarmonicAnalysis.GeometricLemma.nx d| < 1 := fun l hl c hcl d hdl => by
    obtain ⟨i, rfl⟩ := hl c hcl
    obtain ⟨j, rfl⟩ := hl d hdl
    rw [hnx, hnx]
    have := htb i
    have := htb j
    rw [abs_lt] at *
    constructor <;> linarith
  have cuL : ∀ l : List (Cl (WeilDeligneTheory.ptV k v)), (∀ c ∈ l, ∃ i, c = ch (μ i)) → ∀ c ∈ l, LocalHarmonicAnalysis.ClassTwistDual.Cu c :=
    fun l hl c hcl => by obtain ⟨i, rfl⟩ := hl c hcl; exact BaseChangeAndInduction.cuspidal_charClass (hc i)
  have hIrM := irreducible_of_exponents_close M (cuL M hmemM) (close M hmemM)
  have hIrL := irreducible_of_exponents_close L (cuL L hmem) (close L hmem)
  have G := WeilDeligneTheory.F.psi_good (WeilDeligneTheory.ptV k v)
  have gφ := LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct.gp G hIrM (fun c hcM => LocalHarmonicAnalysis.LinkedSegments.Cu.gp G (cuL M hmemM c hcM)) (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq hEL)
  have hELL : LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) L := by
    simpa using LocalHarmonicAnalysis.LinkedSegments.sort LocalHarmonicAnalysis.DescendingProductExponents.cuspIrr LocalHarmonicAnalysis.ClassTwistDual.gelfand_kazhdan_generic_holds G gφ hsL [] M hM hperm (by simpa using hEL)
  have hQ := (LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct.sq hIrL (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq hELL)).2
  exact ⟨fun i => r _ 1 (σ i), lang_sorted hL τ μ σ hc t ht hσ hsc L hsL hLm hQ, fun i g => hsc i g⟩

end ArtinGaloisProofs.TorusCuspidalSupport

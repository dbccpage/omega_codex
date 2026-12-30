import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.NormalisedSphericalWhittaker

variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {n : ℕ}

theorem sup_eq' (u : Matrix (Fin n) (Fin n) (v.adicCompletion F)) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

theorem mem_Wh_of_mem_Wh_rp (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (ψ : AddChar (v.adicCompletion F) Circle) {W : GL (Fin n) (v.adicCompletion F) → ℂ}
    (h : W ∈ AutomorphicRepresentationsGL.Wh (ArtinGaloisProofs.FormLocalComponentsFinite.rp σ) ψ) : W ∈ σ.Wh ψ := by
  obtain ⟨Λ, hΛ, y, rfl⟩ := h
  refine ⟨Λ, y, fun u hu hd b => ?_, rfl⟩
  have hU : SymplecticTransfer.UniT u := fun i j hji => by
    rcases hji.lt_or_eq with l | e
    · rw [Matrix.one_apply_ne l.ne']; exact hu l
    · rw [e, hd i, Matrix.one_apply_eq]
  have := hΛ u hU b
  rw [sup_eq'] at this
  exact this

theorem mem_Wh_of_iso {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') {ψ : AddChar x.K Circle} {W : x.G m → ℂ}
    (hW : W ∈ σ.Wh ψ) : W ∈ σ'.Wh ψ := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g a, σ'.π g (e a) = e (σ.π g a) := fun g a => by simpa using he g a
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, fun u hu hd b => ?_, funext fun g => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he', e.symm_apply_apply, e.symm_apply_apply, hΛ u hu hd]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he', e.symm_apply_apply]

theorem psi_cont (ψ : AddChar (v.adicCompletion F) Circle) (h : ∀ y : v.adicCompletion F, ‖y‖ ≤ 1 → ψ y = 1) :
    Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (continuousAt_const (y := ψ x)).congr ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with z hz
  have hz' : ‖z - x‖ ≤ 1 := by rwa [← dist_eq_norm]
  have e : ψ z = ψ x * ψ (z - x) := by rw [← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [e, h _ hz', mul_one]

theorem loc_swap {φ φ' : RamanujanSelberg.G F n → ℂ} (h0 : φ' ≠ 0) (S : Finset (RamanujanSelberg.Pl F)) (t : ∀ u : RamanujanSelberg.Pl F, u ∉ S → Multiset ℂ)
    (h : ∀ u (hu : u ∉ S), RamanujanSelberg.Sat u φ (t u hu)) (h' : ∀ u (hu : u ∉ S), RamanujanSelberg.Sat u φ' (t u hu))
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (hσ : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v φ' σ := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := hσ
  have hS : ∀ᶠ u in cofinite, u ∉ S := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with u hu
    simpa using hu
  refine ⟨?_, T, hT0, hTe, fun y hy => ⟨(hTc y hy).1, ?_⟩⟩
  · filter_upwards [hS] with u hu
    exact ⟨_, h' u hu⟩
  · filter_upwards [(hTc y hy).2, hS] with u hu hu' a ha
    rw [ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique h0 ha (h' u hu')]
    exact hu _ (h u hu')

theorem exists_spherical_mem_whittakerModel (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (hσ : ArtinGalois.Aut.Loc v φ σ) (ψ : AddChar (v.adicCompletion F) Circle)
    (hc : Continuous ψ) (hU : SymplecticTransfer.Unram v ψ) :
    ∃ W : GL (Fin n) (v.adicCompletion F) → ℂ, W ∈ σ.Wh ψ ∧ W 1 = 1 ∧ ∀ x ∈ RamanujanSelberg.KO v n, ∀ y, W (y * x) = W y := by
  have hne : ψ ≠ 1 := by
    obtain ⟨x, -, hx⟩ := hU.2
    intro e
    exact hx (by rw [e]; rfl)
  obtain ⟨ψ', π, hL, hs, e⟩ := ArtinGaloisProofs.FormLocalComponentsFinite.loc_iso hn hσ
  obtain ⟨π₀, -, hL₀⟩ := RamanujanSelberg.down F ⟨n, hn, φ, hφ⟩
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π₀ u := by
    filter_upwards [hσ.1, hs] with u ha' h1
    obtain ⟨b, hb⟩ := ha'
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ' π u hL).1 b (h1 b hb)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π₀ u hL₀).1 b hb).2]
  have e2 := (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π₀ hn hsat v).1
  have hS := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π₀ v hL₀).1 a ha
  obtain ⟨hG, hIL, hSph, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π₀ v
  obtain ⟨α, hα⟩ := hSph.1 hS.1
  have hgen : AutomorphicRepresentationsGL.Generic (π₀.loc v) ψ := by
    obtain ⟨c, rfl⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.exists_shift (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) hc hne
    exact RankinSelbergTheory.gen_shift (LocalHarmonicAnalysis.Ms.loc_gen hn hIL) c
  obtain ⟨W, hW, hcs⟩ := RankinSelbergTheory.sph_cs hG hα hc hU hgen
  refine ⟨W, mem_Wh_of_mem_Wh_rp σ ψ ?_, RankinSelbergTheory.cs_one hcs, fun x hx y => RankinSelbergTheory.cs_K hcs ?_ y⟩
  · rw [ArtinGaloisProofs.F8B_tor.whittaker_eq_of_iso (x := LocalCorrespondence.lf v) e, ArtinGaloisProofs.F8B_tor.whittaker_eq_of_iso (x := LocalCorrespondence.lf v) e2]; exact hW
  · rw [← (RamanujanSelberg.hkL F n v).1]; exact hx

end ArtinGaloisProofs.NormalisedSphericalWhittaker

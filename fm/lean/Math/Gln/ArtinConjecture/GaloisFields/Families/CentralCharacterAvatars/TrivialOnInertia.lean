import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.SatakeParameter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.InertiaFromWeil
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.AvatarRamification
open NumberField IsDedekindDomain Matrix
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine Rep)
open LocalCorrespondence (lf)

theorem sat_cen {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {φ1 : RamanujanSelberg.G F 1 → ℂ}
    (hφ : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (hz : ∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = φ1 (RamanujanSelberg.blockScalarDiagonal 1 z) * φ g)
    {w : RamanujanSelberg.Pl F} (hu : ArtinGalois.Aut.Unr w φ) : ∃ c : ℂ, RamanujanSelberg.Sat w φ1 {c} := by
  obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hu
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hφ.ne
  obtain ⟨g1, hg1⟩ := Function.ne_iff.1 hne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem hφ hs hg0 hψ
  have h1 : ∀ z, φ1 (RamanujanSelberg.blockScalarDiagonal 1 z) = ArtinGaloisProofs.F8B_cen.cc φ g0 z := fun z => by
    rw [ArtinGaloisProofs.F8B_cen.cc, hz, mul_div_cancel_right₀ _ hg0]
  have hK : ∀ k ∈ RamanujanSelberg.KO w 1, ∀ g, φ1 (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ1 g := by
    rintro k ⟨k0, rfl⟩ g
    obtain ⟨d, rfl⟩ : ∃ d, RamanujanSelberg.blockScalarDiagonal 1 d = g := ⟨_, ArtinGaloisProofs.e_tw.diagonal_det_fin_one g⟩
    obtain ⟨e, rfl⟩ : ∃ e, RamanujanSelberg.blockScalarDiagonal 1 e = k0 := ⟨_, ArtinGaloisProofs.e_tw.diagonal_det_fin_one k0⟩
    rw [← ArtinGaloisProofs.e_tw.diagonal_embedding_map, ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ← ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, h1, h1, ArtinGaloisProofs.F8B_cen.cc_mul hφ hg0]
    set u := Units.map (w.adicCompletionIntegers F).subtype.toMonoidHom e with hu'
    have hmem : RamanujanSelberg.blockScalarDiagonal n u ∈ RamanujanSelberg.KO w n := by
      refine ⟨RamanujanSelberg.blockScalarDiagonal n e, Units.ext ?_⟩
      rw [ArtinGaloisProofs.F8B_cen.val_scalarGL]
      show (RamanujanSelberg.blockScalarDiagonal n e : GL (Fin n) (w.adicCompletionIntegers F)).val.map (w.adicCompletionIntegers F).subtype = _
      rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.diagonal_map (map_zero _)]
      rfl
    have hc : ArtinGaloisProofs.F8B_cen.cc φ g0 (ArtinGaloisProofs.F8B_cen.loc w u) = 1 := by
      have h := ha.2.1 _ hmem g1
      rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, G.cen] at h
      exact mul_right_cancel₀ hg1 (h.trans (one_mul _).symm)
    rw [hc, mul_one]
  refine ⟨a.prod, rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  rw [ArtinGaloisProofs.e_tw.hecke_one hK]
  interval_cases i
  · have hd : RamanujanSelberg.blockScalarDiagonal (n := 1) 0 ϖ = 1 := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
    simp [hd, Multiset.esymm, Multiset.powersetCard_zero_left]
  · obtain ⟨d, rfl⟩ : ∃ d, RamanujanSelberg.blockScalarDiagonal 1 d = g := ⟨_, ArtinGaloisProofs.e_tw.diagonal_det_fin_one g⟩
    have e := (G.cen (ArtinGaloisProofs.F8B_cen.loc w ϖ) g1).symm.trans (ArtinGaloisProofs.F8B_cen.apply_dia_uniformizer_mul_of_satake ha ϖ hϖ g1)
    rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ← ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, h1, h1, ArtinGaloisProofs.F8B_cen.cc_mul hφ hg0, mul_right_cancel₀ hg1 e]
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

theorem centralCharacterAvatar_eq_one_on_inertia [ArtinGalois.Fam.CanP] {B : ArtinGalois.Fam.Base} {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    (hI : ArtinGalois.Fam.AutomorphicInputs) (hφ : RamanujanSelberg.IsCuspForm φ) {ρ : Rep B.p 1} (hρ : ArtinGalois.Fam.IsCentralCharacterAvatar B φ ρ) {w : RamanujanSelberg.Pl K}
    (hw : (B.p : 𝓞 K) ∉ w.asIdeal) (hu : ArtinGalois.Aut.Unr w φ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPw : P.under (𝓞 K) = w.asIdeal) : ∀ g ∈ Ine P ⊓ Gal K, ρ g = 1 := by
  intro g hg
  obtain ⟨φ1, h1, hz, sph, -, -, hwd⟩ := hρ
  obtain ⟨c, hc⟩ := sat_cen hφ hu.1 hz hu
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨i, hi, -, hlift⟩ := ArtinGaloisProofs.InertiaWeilLift.loc_lift P hP w hPw.symm
  obtain ⟨⟨V, σ, hσ, -⟩, -, hsat⟩ := (hI.smo K 1 φ1 one_pos ⟨h1, sph⟩).1 ar ε r hL w
  have hpar : ArtinGalois.Aut.HasFiniteLocalParameter r w φ1 (r _ _ σ) := ⟨σ, hσ, ArtinSoluble.Z.Form.FC.iso_refl _⟩
  have hself : φ1 ∈ ArtinGalois.Aut.SatakeSpan φ1 :=
    Submodule.subset_span ⟨sph, h1, Filter.Eventually.of_forall fun _ _ h => h⟩
  obtain ⟨⟨-, hinv⟩, -⟩ := (hsat _ {c} hpar).1 ⟨φ1, hself, h1.ne, hc⟩
  have hwd' := (hwd ar ε r hL w σ i hσ hi).1 hw
  obtain ⟨b, hb, himg⟩ := hlift g hg
  have e := ArtinGaloisProofs.UnramifiedSatakeFrobenius.read_wd hwd' himg
  have hb1 : (r _ _ σ).ρ b 0 0 = 1 := by
    have hk : (Pi.single 0 1 : Fin 1 → ℂ) ∈ (r _ _ σ).inv := hinv ▸ Submodule.mem_top
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hk
    have := congrFun (hk b hb) 0
    simpa [sub_eq_zero] using this
  rw [hb1] at e
  have e1 : (ρ g).val 0 0 = 1 := B.iC.injective (e.symm.trans (map_one _).symm)
  apply Units.ext
  ext k l
  rw [Subsingleton.elim k 0, Subsingleton.elim l 0, e1, Units.val_one, Matrix.one_apply_eq]

end ArtinGaloisProofs.AvatarRamification

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.TwistedSatakeParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Families
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

open Matrix

variable {k : Fld} [NumberField k] [IsCMField k]

theorem charpoly_restrict_top {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] (f : M →ₗ[ℂ] M)
    (S : Submodule ℂ M) (hS : S = ⊤) (h : ∀ y ∈ S, f y ∈ S) : (f.restrict h).charpoly = f.charpoly := by
  subst hS
  rw [← LinearEquiv.charpoly_conj (Submodule.topEquiv) (f.restrict h)]
  congr 1
  try (ext y; simp [LinearEquiv.conj_apply])

theorem roots_iso {y : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : LocalCorrespondence.WD y n) (U : LocalCorrespondence.WD y m)
    (hI : (h ▸ V : LocalCorrespondence.WD y m).Iso U) (hU : U.Unr) (Φ : y.W)
    (hst : ∀ z ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin z ∈ V.inertiaInvariantsKerMonodromy) :
    (LinearMap.charpoly ((V.ρ Φ).mulVecLin.restrict hst)).roots = (U.ρ Φ).charpoly.roots := by
  subst h
  obtain ⟨X, hXN0, hXρ0⟩ := hI
  have hXN : U.N * X.val = X.val * V.N := hXN0
  have hXρ : ∀ w, U.ρ w * X.val = X.val * V.ρ w := fun w => hXρ0 w
  have htop : V.inertiaInvariantsKerMonodromy = ⊤ := by
    rw [eq_top_iff]; intro z _
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
      intro w hw
      have hUw : (U.ρ w - 1) *ᵥ (X.val *ᵥ z) = 0 := by
        have : X.val *ᵥ z ∈ U.inv := hU.2 ▸ Submodule.mem_top
        simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at this
        exact this w hw
      have hm : (U.ρ w - 1) * X.val = X.val * (V.ρ w - 1) := by rw [sub_mul, mul_sub, hXρ, one_mul, mul_one]
      have h1 : X.val *ᵥ ((V.ρ w - 1) *ᵥ z) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hm, ← Matrix.mulVec_mulVec]
        exact hUw
      have h2 := congrArg (fun t => (X⁻¹ : GL (Fin n) ℂ).val *ᵥ t) h1
      have h3 : (V.ρ w - 1) *ᵥ z = 0 := by simpa [Matrix.mulVec_mulVec] using h2
      exact h3
    · rw [LinearMap.mem_ker]
      have hN : V.N = 0 := by
        have h1 : X.val * V.N = 0 := by rw [← hXN, hU.1, zero_mul]
        have h2 := congrArg (fun t => (X⁻¹ : GL (Fin n) ℂ).val * t) h1
        simpa [← mul_assoc] using h2
      rw [hN]; simp
  have e1 : LinearMap.charpoly ((V.ρ Φ).mulVecLin.restrict hst) = (V.ρ Φ).charpoly := by
    rw [charpoly_restrict_top _ _ htop hst, Matrix.charpoly_mulVecLin]
  have e2 : V.ρ Φ = (X⁻¹ : GL (Fin n) ℂ).val * U.ρ Φ * X.val := by
    rw [mul_assoc, hXρ, ← mul_assoc]; simp
  rw [e1, e2, Matrix.coe_units_inv, Matrix.charpoly_units_conj']

theorem cast_unr {y : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (U : LocalCorrespondence.WD y m) (hU : U.Unr) :
    ((h ▸ (h.symm ▸ U : LocalCorrespondence.WD y n) : LocalCorrespondence.WD y m).Iso U) ∧ (h.symm ▸ U : LocalCorrespondence.WD y n).inertiaInvariantsKerMonodromy = ⊤ := by
  subst h
  refine ⟨⟨1, by simp, fun w => by simp⟩, ?_⟩
  simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, hU.1, hU.2]

theorem tw_local (f g : RamanujanSelberg.Form k) (hf : Sph f.φ) (hg : Sph g.φ) (u : ℝ)
    (H : EqAtAlmostAllPlaces (cuspFormDatum g) fun w j => cuspFormDatum f w j * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I * j))
    (v : RamanujanSelberg.Pl k) (b : Multiset ℂ) (hb : ArtinGalois.Fam.SatAt v g.φ b) :
    ∃ a, ArtinGalois.Fam.SatAt v f.φ a ∧ b = a.map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I)) := by
  obtain ⟨hn, hsat⟩ := tw_sat f g hf hg u H
  obtain ⟨n, pos, φ, cu⟩ := f
  obtain ⟨n', pos', ψ, cu'⟩ := g
  simp only at hn hsat hb hf hg ⊢
  subst hn
  have hcuf : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := ⟨cu, hf⟩
  have hcug : ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := ⟨cu', hg⟩
  have hSmf : ∀ χ ∈ ArtinGalois.Aut.SatakeSpan φ, χ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm χ := fun χ hχ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k n' φ pos hcuf χ hχ h0).1
  have hSmg : ∀ χ ∈ ArtinGalois.Aut.SatakeSpan ψ, χ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm χ := fun χ hχ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k n' ψ pos hcug χ hχ h0).1
  obtain ⟨πf, -, hLf⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n'), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down k (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF pos φ cu)
  obtain ⟨πg, -, hLg⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n'), π.Unitary ∧ RamanujanSelberg.Link ψ π := RamanujanSelberg.down k (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF pos ψ cu')
  set z : ℂ := (u : ℂ) * I with hz
  have hqv : ∀ w : RamanujanSelberg.Pl k, (SymplecticTransfer.qv w : ℂ) = ((RamanujanSelberg.q w : ℝ) : ℂ) := fun w => by simp [SymplecticTransfer.qv, RamanujanSelberg.q]
  have htw : ∀ w, (πf.loc w).Sph → ((πf.twAbs z).loc w).Sph ∧
      RamanujanSelberg.satR (πf.twAbs z) w = (RamanujanSelberg.satR πf w).map (· * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I)) := by
    intro w hw
    have hw' := ArtinGaloisProofs.sm2_count.sph_tw πf z w hw
    refine ⟨hw', ?_⟩
    obtain ⟨t, ht⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds k n' πf w).2.2.1).1 hw
    obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds k n' (πf.twAbs z) w).2.2.1).1 hw'
    rw [(RamanujanSelberg.satakeLocalComponentProperties_holds k n' πf w).2.2.2 t ht, (RamanujanSelberg.satakeLocalComponentProperties_holds k n' (πf.twAbs z) w).2.2.2 α hα, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs ht hα]
    unfold AutomorphicRepresentationsGL.ms
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [hqv, mul_assoc, ← Complex.cpow_add _ _ (q_ne w),
      show z + ((-u : ℝ) : ℂ) * I = 0 by rw [hz]; push_cast; ring, Complex.cpow_zero, mul_one]
  have hae : ∀ᶠ w in cofinite, RamanujanSelberg.satR πg w = RamanujanSelberg.satR (πf.twAbs z) w := by
    filter_upwards [hsat, hf] with w hw hsp
    obtain ⟨a, ha⟩ := hsp
    have e1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n' ψ πg w hLg).1 _ (hw a ha)
    have e2 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n' φ πf w hLf).1 a ha
    rw [e1.2, (htw w e2.1).2, e2.2]
  have sm := RamanujanSelberg.strongMultiplicityOneSatake_holds k n' πg (πf.twAbs z) pos hae v
  obtain ⟨hgs, hgb⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd pos hcug hSmg πg hLg v b hb
  have hts : ((πf.twAbs z).loc v).Sph := sm.2.1.1 hgs
  have hfs : (πf.loc v).Sph := ArtinGaloisProofs.TwistedRankinSelbergLog.sph_of_twAbs hts
  refine ⟨RamanujanSelberg.satR πf v, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.satakeAt_of_spherical_component pos hcuf πf hLf v hfs, ?_⟩
  rw [← hgb, sm.2.2, (htw v hfs).2]

theorem roots_eq (tr : Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ)
    (ha : ArtinGalois.Fam.SatAt v f.φ a) : roots f v = a := by
  have hUnr : ArtinGalois.Aut.Unr v f.φ := by
    obtain ⟨ψ, hψ, h0, hs⟩ := ha; exact ⟨hf, ψ, hψ, h0, a, hs⟩
  by_cases h1 : ∃ a', RamanujanSelberg.Sat v f.φ a'
  · obtain ⟨a', ha'⟩ := h1
    have e : roots f v = a' := by
      have : roots f v = ArtinGalois.Pair.sat f.φ v := by
        unfold ArtinGalois.PW.roots ArtinGalois.Pair.sat; rw [dif_pos ⟨a', ha'⟩, dif_pos ⟨a', ha'⟩]
      rw [this, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha']
    rw [e]
    exact satAt_uniq f hf ⟨f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩,
      f.cusp.ne, ha'⟩ ha
  have claim : ∀ (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n) (Φ : (LocalCorrespondence.lf v).W), LocalCorrespondence.LF.deg Φ = -1 → ∀ a1 ε1 r1, LocalCorrespondence.IsLocalLanglandsData a1 ε1 r1 →
      ArtinGalois.Aut.HasFiniteLocalParameter r1 v f.φ V → ∀ hst : (∀ z ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin z ∈ V.inertiaInvariantsKerMonodromy),
      (LinearMap.charpoly ((V.ρ Φ).mulVecLin.restrict hst)).roots = a := by
    intro V Φ hΦ a1 ε1 r1 hL1 hP hst
    obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.msd.fam tr hL1 f hf
    obtain ⟨hh, hI⟩ := (tr.compF a1 ε1 r1 hL1 k f hf).2.2 φ hφ
    have hN := np a1 ε1 r1 hL1 k f φ hφ
    have hfu : (φ.fin v).Unr := (hN.2.2.1 v).2 hUnr
    obtain ⟨g, hg, hfg, hgu⟩ := hN.2.2.2
    obtain ⟨a', ha'⟩ := hgu v hfu
    have hφg : ArtinGalois.Par.OfForm r1 g φ := hN.1 g hg hfg
    obtain ⟨-, hroots⟩ := (np a1 ε1 r1 hL1 k g φ hφg).2.1 v a' ha'
    rw [roots_iso hh V (φ.fin v) ((hI v V).1 hP) hfu Φ hst, hroots Φ hΦ]
    obtain ⟨hn, hse⟩ := near_sat f g hf hg hfg
    exact satAt_uniq f hf (satAt_form f g hn hf hg hse ⟨g.φ, Submodule.subset_span ⟨hg, g.cusp,
      Eventually.of_forall fun _ _ h => h⟩, g.cusp.ne, ha'⟩) ha
  obtain ⟨a0, ε, r, hL⟩ := tr.llc.2.2.1
  have hex : ∃ (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n) (Φ : (LocalCorrespondence.lf v).W), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Aut.HasFiniteLocalParameter r v f.φ V) ∧ ∀ z ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin z ∈ V.inertiaInvariantsKerMonodromy := by
    obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.msd.fam tr hL f hf
    obtain ⟨hh, hI⟩ := (tr.compF a0 ε r hL k f hf).2.2 φ hφ
    obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.msd.frob tr (LocalCorrespondence.lf v)
    have hN := np a0 ε r hL k f φ hφ
    have hfu : (φ.fin v).Unr := (hN.2.2.1 v).2 hUnr
    have hc := cast_unr hh (φ.fin v) hfu
    refine ⟨hh.symm ▸ φ.fin v, Φ, hΦ, ⟨a0, ε, r, hL, (hI v _).2 hc.1⟩, fun z _ => ?_⟩
    rw [hc.2]; trivial
  unfold ArtinGalois.PW.roots
  rw [dif_neg h1, dif_pos hex]
  obtain ⟨hΦ, ⟨a1, ε1, r1, hL1, hP⟩, hst⟩ := hex.choose_spec.choose_spec
  exact claim _ _ hΦ a1 ε1 r1 hL1 hP hst

end ArtinGaloisProofs.SpectralLiftPlaceIndependence

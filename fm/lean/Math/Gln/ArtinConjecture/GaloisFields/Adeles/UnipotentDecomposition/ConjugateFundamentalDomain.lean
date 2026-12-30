import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnipotentDecomposition
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.UnipotentConjugationInvariance
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {r : ℕ}

theorem bar_mem {u : RamanujanSelberg.G k r} (hu : u ∈ AdelicUpperUnipotent k r) : g.bar u ∈ AdelicUpperUnipotent k r := by
  rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq] at hu ⊢
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · show g.c (u.val i j) = 0
    rw [hu.1 h, map_zero]
  · show g.c (u.val i i) = 1
    rw [hu.2 i, map_one]

theorem conj_mem_rationalPoints {u : RamanujanSelberg.G k r} (hu : u ∈ RationalGeneralLinear k r) : g.bar u ∈ RationalGeneralLinear k r := by
  obtain ⟨γ, rfl⟩ := hu
  refine ⟨GeneralLinearGroup.map (IsCMField.complexConj k).toRingHom γ, ?_⟩
  ext i j
  exact (g.hc.2 _).symm

theorem bar_mul (x y : RamanujanSelberg.G k r) : g.bar (x * y) = g.bar x * g.bar y := map_mul _ x y

theorem bar_cont : Continuous (g.bar : RamanujanSelberg.G k r → RamanujanSelberg.G k r) := by
  have h : Continuous (RingHom.mapMatrix g.c.toRingHom : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) →+* _).toMonoidHom :=
    continuous_id.matrix_map g.hc.1
  exact Continuous.units_map _ h

def sg (hcc : ∀ x, g.c (g.c x) = x) : AdelicUpperUnipotent k r ≃* AdelicUpperUnipotent k r where
  toFun u := ⟨g.bar u.1, bar_mem g u.2⟩
  invFun u := ⟨g.bar u.1, bar_mem g u.2⟩
  left_inv u := Subtype.ext (Units.ext (Matrix.ext fun i j => hcc _))
  right_inv u := Subtype.ext (Units.ext (Matrix.ext fun i j => hcc _))
  map_mul' x y := Subtype.ext (bar_mul g x.1 y.1)

theorem main (hcc : ∀ x, g.c (g.c x) = x) (F : RamanujanSelberg.G k r → ℂ)
    (hF : ∀ γ : RamanujanSelberg.G k r, γ ∈ RationalGeneralLinear k r → γ ∈ AdelicUpperUnipotent k r → ∀ u, F (γ * u) = F u)
    (hI : IntegrableOn (fun u : AdelicUpperUnipotent k r => F u) (g.Z r).DU (g.Z r).μU) :
    IntegrableOn (fun u : AdelicUpperUnipotent k r => F (g.bar u)) (g.Z r).DU (g.Z r).μU ∧
      ∫ u in (g.Z r).DU, F (g.bar u) ∂(g.Z r).μU = ∫ u in (g.Z r).DU, F u ∂(g.Z r).μU := by
  set Z := g.Z r
  have := Z.hU
  have := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := r)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  have := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular (k := k) (r := r)
  let σ := sg (r := r) g hcc
  have hc : Continuous σ := ((bar_cont g).comp continuous_subtype_val).subtype_mk _
  have hcs : Continuous σ.symm := hc
  let h : AdelicUpperUnipotent k r ≃ₜ AdelicUpperUnipotent k r := { σ.toEquiv with continuous_toFun := hc, continuous_invFun := hcs }
  have he : MeasurableEmbedding σ := h.measurableEmbedding
  have : (Z.μU.map σ).IsHaarMeasure := σ.isHaarMeasure_map Z.μU hc hcs
  set s := Measure.haarScalarFactor (Z.μU.map σ) Z.μU
  have hs : Z.μU.map σ = s • Z.μU := Measure.isMulLeftInvariant_eq_smul _ _
  have hq : Measure.QuasiMeasurePreserving σ Z.μU Z.μU :=
    ⟨hc.measurable, by rw [hs]; exact Measure.smul_absolutelyContinuous⟩
  let Γ := (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)
  have hmem : ∀ γ : Γ, σ γ.1 ∈ Γ := fun γ => conj_mem_rationalPoints g γ.2
  let e : Γ → Γ := fun γ => ⟨σ γ.1, hmem γ⟩
  have hinv : Function.Involutive e := fun γ => Subtype.ext (σ.left_inv γ.1)
  have hsemi : ∀ γ : Γ, Function.Semiconj σ (e γ • ·) (γ • ·) := fun γ x => by
    show σ (σ γ.1 * x) = γ.1 * σ x
    rw [map_mul, show σ (σ γ.1) = γ.1 from σ.left_inv γ.1]
  have hfd : IsFundamentalDomain Γ (σ ⁻¹' Z.DU) Z.μU := Z.fdU.preimage_of_equiv hq hinv.bijective hsemi
  have : SMulInvariantMeasure (AdelicUpperUnipotent k r) (AdelicUpperUnipotent k r) Z.μU :=
    ⟨fun c t _ => measure_preimage_mul Z.μU c t⟩
  have : SMulInvariantMeasure Γ (AdelicUpperUnipotent k r) Z.μU :=
    ⟨fun c t _ => measure_preimage_mul Z.μU c.1 t⟩
  have h1 : Z.μU (σ ⁻¹' Z.DU) = 1 := by rw [← Z.one]; exact hfd.measure_eq Z.fdU
  have hmp : MeasurePreserving σ Z.μU Z.μU := by
    refine ⟨hc.measurable, ?_⟩
    have h2 := he.map_apply Z.μU Z.DU
    rw [h1, hs, Measure.smul_apply, Z.one] at h2
    have h3 : s = 1 := by simpa [ENNReal.smul_def] using h2
    rw [hs, h3, one_smul]
  have hf : ∀ (γ : Γ) (x : AdelicUpperUnipotent k r), F (σ (γ • x)).1 = F (σ x).1 := fun γ x => by
    show F (σ (γ.1 * x)).1 = _
    rw [map_mul]
    exact hF _ (hmem γ) (σ γ.1).2 _
  have hi : IntegrableOn (fun u : AdelicUpperUnipotent k r => F (σ u).1) (σ ⁻¹' Z.DU) Z.μU :=
    (hmp.integrableOn_comp_preimage he).2 hI
  refine ⟨(Z.fdU.integrableOn_iff hfd hf).2 hi, ?_⟩
  calc ∫ u in Z.DU, F (σ u).1 ∂Z.μU = ∫ u in σ ⁻¹' Z.DU, F (σ u).1 ∂Z.μU := Z.fdU.setIntegral_eq hfd hf
    _ = ∫ u in Z.DU, F u ∂Z.μU := hmp.setIntegral_preimage_emb he (fun u : AdelicUpperUnipotent k r => F u.1) _

end ArtinGaloisProofs.UnipotentConjugationInvariance

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.conjugationPreservesUnipotentIntegral_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjugationPreservesUnipotentIntegral := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjugationPreservesUnipotentIntegral
  intro k _ _ g r hcc F hF hI
  exact ArtinGaloisProofs.UnipotentConjugationInvariance.main g hcc F hF hI

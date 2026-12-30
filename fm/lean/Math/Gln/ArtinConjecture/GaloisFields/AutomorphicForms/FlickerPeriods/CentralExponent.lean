import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.SmoothPeriodStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ComplexComponent
set_option autoImplicit false
open NumberField Filter IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodSatakeTransport

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem sat_tr (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hl : RamanujanSelberg.Link f.φ π) :
    ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α ∧ RamanujanSelberg.Sat w f.φ (AutomorphicRepresentationsGL.ms α) := by
  filter_upwards [hs] with v ⟨a, ha⟩
  obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl).1 a ha
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π v
  obtain ⟨α, hα⟩ := hsph.1 h1
  refine ⟨α, hα, ?_⟩
  rw [← hsat α hα, h2]
  exact ha

theorem model (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (e : RamanujanSelberg.G k f.n ≃ₜ* RamanujanSelberg.GK k f.n) (he : RamanujanSelberg.IsAdelicModelComparison e) :
    ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π.Unitary ∧ RamanujanSelberg.Link f.φ π ∧ ArtinGalois.AutomorphyLiftingGlobalData.Rel e f.φ π := by
  obtain ⟨π, hU, hL⟩ := RamanujanSelberg.down k f
  have hloc : ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.satR π v = a := fun v a h =>
    ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hL).1 a h).2
  refine ⟨π, hU, hL, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he f.pos π hU f.φ ?_, ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he f.pos π hU f.φ hs ?_⟩
  · filter_upwards [hs] with v ⟨a, ha⟩
    rw [hloc v a ha]
    exact ha
  · exact Eventually.of_forall fun v a ha => (hloc v a ha).symm

section
open ArtinGaloisProofs.a12_conj

variable [IsCMField k]

omit [IsCMField k] in
theorem scalarMatrix_apply_diag {n : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (i : Fin n) : ((RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G k n) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i i = z := by
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem fix_of (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {n : ℕ} (hn : 0 < n)
    (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : ℝ) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : e (RamanujanSelberg.blockScalarDiagonal n z) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) : c z.val = z.val := by
  let i0 : Fin n := ⟨0, hn⟩
  have h2 : z.val.2 = 1 := by
    have := congrArg (fun g : RamanujanSelberg.GK k n => (g.2 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) i0 i0) hz
    simp only [(he _).2.2] at this
    change (((RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G k n) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i0 i0).2 = _ at this
    rw [scalarMatrix_apply_diag] at this
    simpa [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI] using this
  have h1 : tau c z.val.1 = z.val.1 := by
    funext w
    have hw : w.IsComplex := NumberField.IsTotallyComplex.isComplex w
    have := congrArg (fun g : RamanujanSelberg.GK k n => (g.1.2 ⟨w, hw⟩ : Matrix (Fin n) (Fin n) ℂ) i0 i0) hz
    simp only [(he _).2.1] at this
    have hx : extensionEmbedding w (z.val.1 w) = (Complex.exp t) := by
      simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI] at this
      change extensionEmbedding w ((((RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G k n) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i0 i0).1 w) = _ at this
      rw [scalarMatrix_apply_diag] at this
      exact this
    apply (extensionEmbedding w).injective
    rw [ArtinGaloisProofs.ComplexPlaceAdditiveCharacter.tau_star c hc w, hx, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
  rw [c_eq c hc, h1, h2]
  have : sig c 1 = 1 := by
    unfold sig
    have : inF (1 : FiniteAdeleRing (𝓞 k) k) = eF := rfl
    rw [this, map_finiteIdempotent_snd c hc]
  rw [this]
  conv_rhs => rw [split_eq z.val, h2]

theorem centralExponent_eq_zero_of_invariant (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ)
    (descentField1 : ∀ u : (RamanujanSelberg.Ad k)ˣ, c u.val = u.val → ∀ x, f.φ (RamanujanSelberg.blockScalarDiagonal f.n u * x) = f.φ x)
    (e : RamanujanSelberg.G k f.n ≃ₜ* RamanujanSelberg.GK k f.n) (he : RamanujanSelberg.IsAdelicModelComparison e) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e f.φ π) :
    AutomorphicRepresentationsGL.Cen π.1 0 := by
  obtain ⟨⟨s, hsC⟩, -⟩ := π.2
  have hmem : (fun g => f.φ (e.symm g)) ∈ π.1 :=
    hR.1 f.φ (Submodule.subset_span ⟨hs, f.cusp, Eventually.of_forall fun _ _ h => h⟩)
  obtain ⟨x0, hx0⟩ : ∃ x, f.φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  have key : ∀ t : ℝ, Complex.exp (s * t) = 1 := by
    intro t
    obtain ⟨z, hz⟩ := (RamanujanSelberg.isoB k f.n e he).2.2.2.2.1 (AutomorphicRepresentationsGL.aI t)
    have hfix := fix_of c hc f.pos e he t z hz
    have h1 : f.φ (e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * e x0)) = Complex.exp (s * t) * f.φ (e.symm (e x0)) :=
      hsC _ hmem t (e x0)
    rw [← hz, ← map_mul, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply,
      descentField1 z hfix] at h1
    exact (mul_right_cancel₀ hx0 (h1.symm.trans (one_mul _).symm))
  have hs0 : s = 0 := by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (by simpa using key 1)
    by_contra hne
    have hm0 : (m : ℂ) ≠ 0 := by
      rintro h0
      exact hne (by rw [hm, h0, zero_mul])
    have h := key (1 / (2 * m))
    rw [hm] at h
    have e2 : (↑m * (2 * ↑Real.pi * Complex.I)) * (((1 / (2 * m) : ℝ)) : ℂ) = ↑Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [e2, Complex.exp_pi_mul_I] at h
    norm_num at h
  subst hs0
  exact hsC

end

end ArtinGaloisProofs.PeriodSatakeTransport

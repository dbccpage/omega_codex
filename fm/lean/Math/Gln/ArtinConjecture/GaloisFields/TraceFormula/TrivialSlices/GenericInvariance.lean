import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.ValuationNorm
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ps
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem scalar_mul_comm_adelicGL {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * x = x * RamanujanSelberg.blockScalarDiagonal N z := by
  apply Units.ext
  ext a b
  have h1 : ∀ w : RamanujanSelberg.Pl k, True := fun _ => trivial
  show ((RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val * x.val) a b = (x.val * (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val) a b
  have hd : (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val = Matrix.diagonal fun _ => (z : RamanujanSelberg.Ad k) := by
    show Matrix.diagonal _ = _
    congr 1
    funext c
    rw [if_pos c.2]
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem scalar_mul_act {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (y a : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * g.act y a = g.act (RamanujanSelberg.blockScalarDiagonal N z * y) a := by
  unfold GlobalChoices.act
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, scalar_mul_comm_adelicGL z a⁻¹]

theorem component_act_mem_integralGL_iff (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) (X a : RamanujanSelberg.G k N) (ha : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) :
    cpt w (g.act X a) ∈ RamanujanSelberg.KO w N ↔ cpt w X ∈ RamanujanSelberg.KO w N := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt]
  have h1 := ha w
  have h2 := component_bar_mem_integralGL g hC w a (ha (conjOf w))
  constructor
  · intro h
    have := (RamanujanSelberg.KO w N).mul_mem (h1) ((RamanujanSelberg.KO w N).mul_mem h ((RamanujanSelberg.KO w N).inv_mem h2))
    simpa [mul_assoc] using this
  · intro h
    exact (RamanujanSelberg.KO w N).mul_mem ((RamanujanSelberg.KO w N).mul_mem ((RamanujanSelberg.KO w N).inv_mem h1) h) h2

theorem cen_split {N : ℕ} (v : (places k).V) (hsp : (places k).split v) (Φ : Matrix (Fin N) (Fin N) (g.Qs v hsp).x.K → ℂ)
    (ω : (g.Qs v hsp).x.Kˣ →* ℂˣ)
    (hch : ∀ (z : (g.Qs v hsp).x.Kˣ) s, Φ ((z : (g.Qs v hsp).x.K) • s) = (ω z : ℂ) * Φ s) (z : (RamanujanSelberg.Ad k)ˣ) (X : RamanujanSelberg.G k N) :
    Φ (cpt (g.Qs v hsp).w (RamanujanSelberg.blockScalarDiagonal N z * X)).val = (ω (Units.mk0 (pw (g.Qs v hsp).w z.val) (pw_units_val_ne_zero _ z)) : ℂ) * Φ (cpt (g.Qs v hsp).w X).val := by
  rw [← hch]
  congr 1
  rw [component_scalar_mul₂]
  rfl

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem fac_gen_ne (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (hT1 : cpt v.1 T₀ = 1) (hT2 : cpt (conjOf v.1) T₀ = 1)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (hvS : v ∉ (W0 T Tw n gc).S) (hvE : v ∉ E₀) (hμ : ∀ p ∈ μ.support, pl p ≠ v)
    (y a : RamanujanSelberg.G k (2 * n + 1)) (hy : g.InAdelicSymmetricSpace y) (ha : ∀ w, cpt w a ∈ RamanujanSelberg.KO w _) (hne : fac g D v y ≠ 0) :
    fac g D v (g.act y a) = fac g D v y := by
  have hy' : g.InAdelicSymmetricSpace (g.act y a) := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC hy a
  obtain ⟨A1, -⟩ := fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ y hy
  obtain ⟨z, hz, k1, k2⟩ := A1 hne
  have hzy := inS_scalar_mul_of_norm_one g hC z hz hy
  have hzy' := inS_scalar_mul_of_norm_one g hC z hz hy'
  have B1 := (fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ _ hzy).2 k1
  have k1' : cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g.act y a) ∈ RamanujanSelberg.KO v.1 _ := by
    rw [scalar_mul_act, component_act_mem_integralGL_iff g hC _ _ _ ha]; exact k1
  have B2 := (fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ _ hzy').2 k1'
  by_cases hsp : (places k).split v
  · obtain ⟨f, -, -, hP, -, -⟩ := hD
    obtain ⟨ω, E, hTest, -⟩ := hP.2.2.1 v hsp
    have hch := hTest.2.2
    have hw : (g.Qs v hsp).w = v.1 := (g.hs v hsp).1
    have key : ∀ X : RamanujanSelberg.G k (2 * n + 1), fac g D v (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * X) =
        (ω (Units.mk0 (pw (g.Qs v hsp).w z.val) (pw_units_val_ne_zero _ z)) : ℂ) * fac g D v X := by
      intro X
      unfold fac
      rw [dif_pos hsp, dif_pos hsp]
      exact cen_split g v hsp (D.Φs v hsp) ω hch z X
    rw [key] at B1 B2
    have hω : (ω (Units.mk0 (pw (g.Qs v hsp).w z.val) (pw_units_val_ne_zero _ z)) : ℂ) ≠ 0 := Units.ne_zero _
    exact mul_left_cancel₀ hω (B2.trans B1.symm)
  · have hc := conj_inert v hsp
    have hn := norm_z g hC z hz v.1
    rw [hc] at hn
    have hn1 : ‖pw v.1 z.val‖ = 1 := by
      have h0 : 0 ≤ ‖pw v.1 z.val‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖pw v.1 z.val‖ - 1)]
    have kk : ∀ X : RamanujanSelberg.G k (2 * n + 1), cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * X) ∈ RamanujanSelberg.KO v.1 _ → cpt v.1 X ∈ RamanujanSelberg.KO v.1 _ :=
      fun X hX => mem_KO_of_smul_mem_KO v.1 _ _ (pw v.1 z.val) hn1 (component_scalar_mul₂ v.1 z X) hX
    have C1 := (fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ _ hy).2 (kk _ k1)
    have C2 := (fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ _ hy').2 (kk _ k1')
    rw [C1, C2]

theorem fac_gen (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (hT1 : cpt v.1 T₀ = 1) (hT2 : cpt (conjOf v.1) T₀ = 1)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (hvS : v ∉ (W0 T Tw n gc).S) (hvE : v ∉ E₀) (hμ : ∀ p ∈ μ.support, pl p ≠ v)
    (y a : RamanujanSelberg.G k (2 * n + 1)) (hy : g.InAdelicSymmetricSpace y) (ha : ∀ w, cpt w a ∈ RamanujanSelberg.KO w _) :
    fac g D v (g.act y a) = fac g D v y := by
  by_cases h0 : fac g D v y = 0
  · by_contra hne
    have hy' : g.InAdelicSymmetricSpace (g.act y a) := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC hy a
    have ha' : ∀ w, cpt w a⁻¹ ∈ RamanujanSelberg.KO w _ := fun w => by rw [map_inv]; exact (RamanujanSelberg.KO w _).inv_mem (ha w)
    have := fac_gen_ne g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ (g.act y a) a⁻¹ hy' ha' (by rw [h0] at hne; exact hne)
    rw [act_act_inv] at this
    exact hne (by rw [h0, ← this, h0])
  · exact fac_gen_ne g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ y a hy ha h0

end Ps
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures

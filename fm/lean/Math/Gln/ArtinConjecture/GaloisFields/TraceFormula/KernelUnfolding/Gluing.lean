import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.RationalCentre
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem kernel_unfolding_gluing {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a)
    (R : Set (RamanujanSelberg.G k N)) (hRGQ : R ⊆ RationalGeneralLinear k N)
    (hdec : ∀ γ ∈ RationalGeneralLinear k N, ∃! ρ, ρ ∈ R ∧ ∃ h ∈ (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N, γ = h * ρ)
    (e : g.RationalSymmetricSpaceModCenter N ≃ R) (he : ∀ s, ∃ z : kˣ, z.val * IsCMField.complexConj k z.val = 1 ∧
      s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 (e s).1)
    (hslab : ∀ γ ∈ RationalGeneralLinear k N, ∀ x : RamanujanSelberg.G k N, ab (γ * x) = ab x)
    (Φ φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ s (z : kˣ), z.val * IsCMField.complexConj k z.val = 1 → g.InAdelicSymmetricSpace s →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (hcont : ∀ s : g.RationalSymmetricSpaceModCenter N, Continuous fun y => Φ (g.act s.out.1.1 y))
    (hφc : Continuous φ) (hφi : ∀ γ ∈ RationalGeneralLinear k N, ∀ x, φ (γ * x) = φ x) (hφb : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (habs : ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂(g.Z N).μ < ⊤) :
    peterssonProduct g (g.θ Φ) φ = ∫ x in (⋃ ρ : R, ρ.1 • (g.Z N).D) ∩ determinantSlab₂, Φ (g.act 1 x) * conj (φ x) ∂(g.Z N).μ := by
  have := (g.Z N).h
  have hGQc : (RationalGeneralLinear k N : Set (RamanujanSelberg.G k N)).Countable := Set.countable_coe_iff.mp (countable_GQ (k := k) (N := N))
  have hRc : Countable R := (Set.Countable.mono hRGQ hGQc).to_subtype
  set μ := (g.Z N).μ with hμ
  set D := (g.Z N).D with hD
  set ν := μ.restrict (determinantSlab₂ : Set (RamanujanSelberg.G k N)) with hν
  have hpre : ∀ ρ ∈ RationalGeneralLinear k N, (fun x => ρ * x) ⁻¹' (determinantSlab₂ : Set (RamanujanSelberg.G k N)) = determinantSlab₂ := fun ρ hρ => by
    ext x; simp [determinantSlab₂, hslab ρ hρ]
  have hmp : ∀ ρ ∈ RationalGeneralLinear k N, MeasurePreserving (fun x => ρ * x) ν ν := fun ρ hρ => by
    refine ⟨measurable_const_mul ρ, ?_⟩
    have hemb := (MeasurableEquiv.mulLeft ρ).measurableEmbedding
    calc (μ.restrict determinantSlab₂).map (fun x => ρ * x) = (μ.restrict ((fun x => ρ * x) ⁻¹' determinantSlab₂)).map (fun x => ρ * x) := by
          rw [hpre ρ hρ]
      _ = (μ.map fun x => ρ * x).restrict determinantSlab₂ := (hemb.restrict_map μ determinantSlab₂).symm
      _ = μ.restrict determinantSlab₂ := by rw [map_mul_left_eq_self]
  have hDν : NullMeasurableSet D ν := (g.Z N).fd.nullMeasurableSet.mono Measure.restrict_le_self
  have hresD : ν.restrict D = μ.restrict (D ∩ determinantSlab₂) := Measure.restrict_restrict₀ hDν
  have hdisj : Pairwise fun ρ ρ' : R => AEDisjoint ν (ρ.1 • D) (ρ'.1 • D) := by
    intro ρ ρ' hne
    have h0 := (g.Z N).fd.aedisjoint (i := (⟨ρ.1, hRGQ ρ.2⟩ : RationalGeneralLinear k N)) (j := ⟨ρ'.1, hRGQ ρ'.2⟩)
      (by intro h; apply hne; exact Subtype.ext (by simpa using congrArg Subtype.val h))
    have h1 : μ (ρ.1 • D ∩ ρ'.1 • D) = 0 := h0
    show ν (ρ.1 • D ∩ ρ'.1 • D) = 0
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h1.le)
  have hterm : ∀ s x, Φ (g.act s.out.1.1 x) = Φ (g.act 1 ((e s).1 * x)) := by
    intro s x
    obtain ⟨z, hz, hs⟩ := he s
    rw [hs, act_scalar_mul, act_act_one]
    exact hZ _ z hz (inS_act_one g hcc _)
  have hθ : ∀ x, g.θ Φ x = ∑' ρ : R, Φ (g.act 1 (ρ.1 * x)) := by
    intro x
    simp only [GlobalChoices.θ, hterm]
    exact e.tsum_eq (fun ρ : R => Φ (g.act 1 (ρ.1 * x)))
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := hdec 1 (RationalGeneralLinear k N).one_mem
  have hF0c : Continuous fun y => Φ (g.act 1 y) := by
    have c := hcont (e.symm ⟨ρ₀, hρ₀⟩)
    simp only [hterm, Equiv.apply_symm_apply] at c
    convert c.comp (continuous_const_mul ρ₀⁻¹) using 1
    ext y; simp
  set f : RamanujanSelberg.G k N → ℂ := fun y => Φ (g.act 1 y) * conj (φ y) with hfdef
  have hf : Continuous f := hF0c.mul (Complex.continuous_conj.comp hφc)
  obtain ⟨C, hC⟩ := hφb
  have hfin : ∫⁻ x in D, ∑' ρ : R, ‖f (ρ.1 * x)‖ₑ ∂ν < ⊤ := by
    calc ∫⁻ x in D, ∑' ρ : R, ‖f (ρ.1 * x)‖ₑ ∂ν
        ≤ ∫⁻ x in D, (∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ) * ENNReal.ofReal C ∂ν := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.tsum_mul_right]
          simp only [hterm]
          rw [e.tsum_eq (fun ρ : R => ‖Φ (g.act 1 (ρ.1 * x))‖ₑ * ENNReal.ofReal C)]
          refine ENNReal.tsum_le_tsum fun ρ => ?_
          simp only [hfdef, enorm_mul]
          gcongr
          rw [← ofReal_norm, Complex.norm_conj]
          exact ENNReal.ofReal_le_ofReal (hC _)
      _ = (∫⁻ x in D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂μ) * ENNReal.ofReal C := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hresD]
      _ < ⊤ := ENNReal.mul_lt_top habs ENNReal.ofReal_lt_top
  have hfd := fd_union μ (RationalGeneralLinear k N) ((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N) (sup_le inf_le_left (rationalCentre_le_rationalPoints (k := k)))
    R hRGQ hdec D (g.Z N).fd
  have hDKν : NullMeasurableSet (⋃ ρ : R, ρ.1 • D) ν := hfd.nullMeasurableSet.mono Measure.restrict_le_self
  have hmain := unfold_gen ν R D (fun ρ hρ => hmp ρ (hRGQ hρ)) hDν hdisj f hf hfin
  show ∫ x in D ∩ determinantSlab₂, g.θ Φ x * conj (φ x) ∂μ = _
  rw [← hresD, ← Measure.restrict_restrict₀ hDKν, ← hmain]
  congr 1
  funext x
  rw [hθ, ← tsum_mul_right]
  refine tsum_congr fun ρ => ?_
  simp only [hfdef, hφi ρ.1 (hRGQ ρ.2)]
end ArtinGaloisProofs.MeanTestUnfolding

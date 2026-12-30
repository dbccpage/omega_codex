import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.DerivativeTransport
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix NumberField
noncomputable section
open scoped Classical Pointwise
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {N : ℕ} [IsTotallyComplex k]

theorem hC_le (g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (w : AutomorphicRepresentationsGL.CP k) (i j : Fin N) :
    ‖(((hC g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1) i j‖ ≤ LocalHarmonicAnalysis.FlathNumberField.d1 g := by
  have e : (((hC g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1) i j =
      ((LocalHarmonicAnalysis.FlathNumberField.matL g - LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))) i j).2 w := by
    show LocalHarmonicAnalysis.FlathNumberField.eC w ((g : Matrix (Fin N) (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) i j) - (1 : Matrix (Fin N) (Fin N) ℂ) i j =
      (((g : Matrix (Fin N) (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) i j).1 -
        (((1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) : Matrix (Fin N) (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) i j).1).2 w
    simp only [LocalHarmonicAnalysis.FlathNumberField.eC, RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, Pi.evalRingHom_apply,
      Units.val_one, Matrix.one_apply, Prod.snd_sub, Pi.sub_apply]
    split_ifs <;> rfl
  rw [e]
  calc _ ≤ ‖((LocalHarmonicAnalysis.FlathNumberField.matL g - LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))) i j).2‖ := norm_le_pi_norm _ w
    _ ≤ ‖(LocalHarmonicAnalysis.FlathNumberField.matL g - LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))) i j‖ := norm_snd_le _
    _ ≤ ‖LocalHarmonicAnalysis.FlathNumberField.matL g - LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))‖ :=
        (norm_le_pi_norm (LocalHarmonicAnalysis.FlathNumberField.matL g - LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) : Fin N → Fin N → _) i).trans'
          (norm_le_pi_norm _ j)
    _ = LocalHarmonicAnalysis.FlathNumberField.d1 g := rfl

theorem isNearOne_complexComponent (g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (ε : ℝ) (h : LocalHarmonicAnalysis.FlathNumberField.dL g ≤ ε) : IsNearOne ε (hC g) := by
  have hd : LocalHarmonicAnalysis.FlathNumberField.dL g = max (LocalHarmonicAnalysis.FlathNumberField.d1 g) (LocalHarmonicAnalysis.FlathNumberField.d1 g⁻¹) := rfl
  rw [hd] at h
  intro w i j
  refine ⟨(hC_le g w i j).trans ((le_max_left _ _).trans h), ?_⟩
  have : (hC g w)⁻¹ = hC g⁻¹ w := (map_inv (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w)) g).symm
  rw [this]
  exact (hC_le g⁻¹ w i j).trans ((le_max_right _ _).trans h)

theorem adelicGroupTransfer_one : LocalHarmonicAnalysis.FlathNumberField.tG (1 : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) = 1 := by
  rw [← map_one (LocalHarmonicAnalysis.FlathNumberField.jG (K := k) (ι := Fin N)), LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]

theorem infinite_entry_eq_one_of_infinitePart_eq_one (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (w : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k))
    (hw : LocalHarmonicAnalysis.FlathNumberField.pI w = 1) (i j : Fin N) :
    (((e.symm (LocalHarmonicAnalysis.FlathNumberField.tG w) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0 := by
  set u := e.symm (LocalHarmonicAnalysis.FlathNumberField.tG w)
  funext v
  have h2 := (he u).2.1 ⟨v, isC v⟩
  rw [e.apply_symm_apply] at h2
  have hL : (((LocalHarmonicAnalysis.FlathNumberField.tG w).1.2 ⟨v, isC v⟩ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
    show ((((LocalHarmonicAnalysis.FlathNumberField.pI w : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k)) : Matrix (Fin N) (Fin N) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k)) i j).2 ⟨v, isC v⟩) = _
    rw [hw]
    simp only [Units.val_one, Matrix.one_apply]
    split_ifs <;> rfl
  rw [h2] at hL
  have hR : (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC v))
      (((u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v) = (1 : Matrix (Fin N) (Fin N) ℂ) i j := hL
  rw [← (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC v)).symm_apply_apply
    (((u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v), hR]
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl

theorem smooth_of_smoothAlong_of_level_of_growth (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (F : RamanujanSelberg.G k N → ℂ) (hs : IsSmoothAtInfinity₃ F)
    (hU : ∃ U : Set (RamanujanSelberg.G k N), IsOpen U ∧ (1 : RamanujanSelberg.G k N) ∈ U ∧ ∀ u ∈ U,
      (∀ i j, ((u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0) → ∀ g, F (g * u) = F g)
    (hgr : ∀ Ω₁ Ω₂ : Set (RamanujanSelberg.G k N), IsCompact Ω₁ → IsCompact Ω₂ → ∃ p : ℝ, 0 ≤ p ∧ ∀ m : List (LieAlgebraBasisIndex k N), ∃ C : ℝ,
      ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ∀ (t : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k)) (h : ℝ), UnitaryConverseTheorem.A.IsArchimedeanOfSize t h →
        ‖der m F (x * e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t) * y)‖ ≤ C * Real.exp (p * h)) :
    UnitaryConverseTheorem.A.Sm (fun g => F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g))) := by
  have hT : Continuous (fun g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) => e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)) :=
    e.symm.continuous.comp UnitaryConverseTheorem.A.continuous_toGLAdeles
  refine ⟨((hs []).1).comp hT, ?_, ?_⟩
  · obtain ⟨U, hUo, hU1, hUF⟩ := hU
    have hmem : (fun g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) => e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)) ⁻¹' U ∈ 𝓝 1 := by
      refine hT.continuousAt.preimage_mem_nhds ?_
      simp only [adelicGroupTransfer_one, map_one]
      exact hUo.mem_nhds hU1
    filter_upwards [hmem] with w hw hpI x
    show F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG (x * w))) = F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG x))
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, map_mul]
    exact hUF _ hw (infinite_entry_eq_one_of_infinitePart_eq_one e he w hpI) _
  · intro Ω₁ Ω₂ h1 h2
    obtain ⟨Nc, hNc, hNcn⟩ := exists_compact_mem_nhds (1 : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N)
    set Ωa := (fun g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) => e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)) '' Ω₁
    set Ωb := ((fun g : GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) => e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)) '' Ω₂) *
      ((fun c => e.symm (ComplexPlacesEmbedding k N c)) '' Nc)
    have hΩa : IsCompact Ωa := h1.image hT
    have hΩb : IsCompact Ωb := (h2.image hT).mul (hNc.image (e.symm.continuous.comp continuous_Yh))
    obtain ⟨p, hp0, hCm⟩ := hgr Ωa Ωb hΩa hΩb
    choose Cf hCf using hCm
    refine ⟨p, hp0, fun J => ?_⟩
    obtain ⟨C0, ε0, hC0, hε0, hcore⟩ := core (W := AutomorphicRepresentationsGL.CP k) (r := N) J hNcn
    have hfin : {l : List (AutomorphicRepresentationsGL.CP k × I0 N) | l.length ≤ J}.Finite := List.finite_length_le _ _
    obtain ⟨B, hB⟩ := (hfin.image fun l => Cf (l.map ιL)).bddAbove
    refine ⟨C0 * max B 0, ε0, by positivity, hε0, fun x hx kk hk t h hSz ε l hε hεε hl hsm => ?_⟩
    have hl1 : ∀ y ∈ l, LocalHarmonicAnalysis.FlathNumberField.pF y = 1 := fun y hy => (hsm y hy).1
    rw [iteratedDifference_transport e F (x * t * kk) l hl1]
    have := hcore (ArchimedeanRestriction e F (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG (x * t * kk)))) (isSmoothAlongBasis_archimedeanRestriction e he F hs _) 1 (max B 0 * Real.exp (p * h))
      ε (l.map hC) hε hεε (by simp [hl]) (fun y hy => by
        simp only [List.mem_map] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        exact isNearOne_complexComponent y' ε (hsm y' hy').2) (fun l' hl' c hc => by
        rw [derl_HF_eq_der_map e he, one_mul, UnitaryConverseTheorem.A.toGLAdeles_mul, UnitaryConverseTheorem.A.toGLAdeles_mul, map_mul, map_mul]
        beta_reduce
        rw [mul_assoc (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG x) * e.symm (LocalHarmonicAnalysis.FlathNumberField.tG t))]
        have hb := hCf (l'.map ιL) _ ⟨x, hx, rfl⟩ _ (Set.mul_mem_mul ⟨kk, hk, rfl⟩ ⟨c, hc, rfl⟩) t h hSz
        refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact (hB ⟨l', hl', rfl⟩).trans (le_max_left _ _))
    calc _ ≤ C0 * ε ^ J * (max B 0 * Real.exp (p * h)) := this
      _ = C0 * max B 0 * ε ^ J * Real.exp (p * h) := by ring

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness

import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.FactorisationDefs
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section lift
variable {k : Fld} [NumberField k] [IsCMField k]

omit [IsCMField k] in
theorem lift_mul {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ) (c : ℂ)
    (x : ArtinGalois.Pair.Dat k) : lift Sg π (fun t => c * F t) x = c * lift Sg π F x := by
  unfold lift
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun t _ => ?_
  ring

theorem lift_bound {m r : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ)
    (C B : ℝ) (hB : ∀ t, ‖G t‖ ≤ B) (hB0 : 0 ≤ B)
    (hC : ∀ (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) →
      ‖lift Sg π F x‖ ≤ C) :
    ∀ x, (∃ S, IsDatumOfIsobaricSum Sg r S x) → ‖lift Sg π G x‖ ≤ (B + 1) * C := by
  rintro x ⟨S, hS⟩
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have e : G = fun t => ((B + 1 : ℝ) : ℂ) * (((B + 1 : ℝ) : ℂ)⁻¹ * G t) := by
    funext t
    have : ((B + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB1.ne'
    field_simp
  rw [e, lift_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB1.le]
  refine mul_le_mul_of_nonneg_left (hC S x hS _ fun t => ?_) hB1.le
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB1.le]
  rw [inv_mul_le_iff₀ hB1]
  linarith [hB t]

theorem lift_cut {m r : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ)
    (hm : Measurable (lift Sg π G)) (C B : ℝ) (hB : ∀ t, ‖G t‖ ≤ B) (hB0 : 0 ≤ B)
    (hC : ∀ (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) →
      ‖lift Sg π F x‖ ≤ C) :
    ∃ Fc : ArtinGalois.Pair.Dat k → ℂ, IsBoundedMeasurable₃ Fc ∧ ∀ x, (∃ S, IsDatumOfIsobaricSum Sg r S x) → Fc x = lift Sg π G x := by
  have key := lift_bound (r := r) Sg π G C B hB hB0 hC
  refine ⟨fun x => if ‖lift Sg π G x‖ ≤ (B + 1) * C then lift Sg π G x else 0, ⟨?_, ?_⟩, ?_⟩
  · exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const
  · refine ⟨max ((B + 1) * C) 0, fun x => ?_⟩
    dsimp only
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · simp
  · intro x hx
    simp [key x hx]
end lift

section oneK
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem slice_integral_eq_spectralDensity (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (hreg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.IsRegularSliceOffPlace Z Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (jS : ℕ) (hSg : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jS B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ),
        Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν')
    (jA : ℕ) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (CL : ℝ) (hLB : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k),
      m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) → ‖lift Sg π F x‖ ≤ CL)
    (hLM : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Continuous F →
      Measurable (lift Sg π F))
    (h : GT T₀ r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    (Sg' : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ)
    (hU' : Z.Unr Sg') (hI' : Z.InPoincareClosure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)))
    (hSM' : Z.IsWhittakerSpectralMeasure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)) ν d)
    {m : ℕ} (π : Fin m → Form k) (hm : m ≤ r) (G : (Fin m → ℝ) → ℂ) (hG : Continuous G) (hGc : HasCompactSupport G) :
    ∫ x, lift Sg' π G x * d x ∂ν = ∫ x, lift Sg π G x * K x h ∂ν₀ ∧
      Integrable (fun x => lift Sg π G x * K x h) ν₀ := by
  obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jS h hlc hcs
  obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jA h hlc hcs
  obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L' B' hreg.2.1 hInH' hL' hLev' hB' hSob'
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  have e1 := hSg Sg' Sg _ L B ν ν₁ d d₁ hU' hreg.2.1 hI' hInH hL hLev hB hSob hSM' hSM₁ m π G hG.measurable ⟨BG, hBG⟩
  obtain ⟨Fc, hFc, hFcx⟩ := lift_cut (r := r) Sg π G (hLM Sg m π G hG) CL (max BG 0)
    (fun t => (hBG t).trans (le_max_left _ _)) (le_max_right _ _) (fun S x hX F hF => hLB Sg m π S x hm hX F hF)
  obtain ⟨hint, hF⟩ := hK h hlc hcs ν₁ d₁ hSM₁
  have e2 := hF Fc hFc
  have a1 : ∫ x, lift Sg π G x * d₁ x ∂ν₁ = ∫ x, Fc x * d₁ x ∂ν₁ :=
    integral_congr_ae (hSM₁.2.2.2.1.mono fun x hx => by dsimp only; rw [hFcx x hx])
  have a2 : ∫ x, Fc x * K x h ∂ν₀ = ∫ x, lift Sg π G x * K x h ∂ν₀ :=
    integral_congr_ae (hX0.mono fun x hx => by dsimp only; rw [hFcx x hx])
  refine ⟨e1.trans (a1.trans (e2.trans a2)), ?_⟩
  obtain ⟨BF, hBF⟩ := hFc.2
  have i1 : Integrable (fun x => Fc x * K x h) ν₀ :=
    hint.bdd_mul hFc.1.aestronglyMeasurable (Filter.Eventually.of_forall hBF)
  exact i1.congr (hX0.mono fun x hx => by simp only; rw [hFcx x hx])
end oneK

section emb
theorem mulSingle_mul_mulSingle_eq_update {I : Type} [DecidableEq I] {f : I → Type} [∀ i, Monoid (f i)] {i j : I} (hij : i ≠ j) (a : f i)
    (b : f j) : Pi.mulSingle i a * Pi.mulSingle j b = Function.update (Pi.mulSingle j b) i a := by
  funext t
  by_cases hti : t = i
  · subst hti
    rw [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one]
  · rw [Function.update_of_ne hti, Pi.mul_apply, Pi.mulSingle_eq_of_ne hti, one_mul]

theorem mul_ms' {I : Type} [DecidableEq I] {f : I → Type} [∀ i, Monoid (f i)] {i j : I} (hij : i ≠ j) (a : f i)
    (b : f j) : Pi.mulSingle i a * Pi.mulSingle j b = Function.update (Pi.mulSingle i a) j b := by
  funext t
  by_cases htj : t = j
  · subst htj
    rw [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hij), one_mul]
  · rw [Function.update_of_ne htj, Pi.mul_apply, Pi.mulSingle_eq_of_ne htj, mul_one]

theorem mulSingle_mul_mul_mulSingle_mul {I : Type} [DecidableEq I] {f : I → Type} [∀ i, Monoid (f i)] {i j : I} (hij : i ≠ j) (a p : f i)
    (b q : f j) : Pi.mulSingle i (a * p) * Pi.mulSingle j (b * q) =
      (Pi.mulSingle i a * Pi.mulSingle j b) * (Pi.mulSingle i p * Pi.mulSingle j q) := by
  have hc : Commute (Pi.mulSingle j b : ∀ t, f t) (Pi.mulSingle i p) := Pi.mulSingle_commute (Ne.symm hij) b p
  rw [Pi.mulSingle_mul, Pi.mulSingle_mul, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, hc.eq]
end emb

theorem addChar_inv_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (χ : AddChar B Circle) (f : A →+ B) :
    (χ⁻¹).compAddMonoidHom f = (χ.compAddMonoidHom f)⁻¹ := by
  ext a
  simp [AddChar.inv_apply, map_neg]

section tv
theorem integral_norm_density_le {X : Type} [MeasurableSpace X] {ν₁ ν₀ : Measure X} [IsFiniteMeasure ν₁] {d₁ k : X → ℂ}
    (hd : Measurable d₁) (hd1 : ∀ x, ‖d₁ x‖ ≤ 1) (hk : Measurable k)
    (hF : ∀ F : X → ℂ, IsBoundedMeasurable₃ F → ∫ x, F x * d₁ x ∂ν₁ = ∫ x, F x * k x ∂ν₀) :
    ∫ x, ‖k x‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := by
  let F : X → ℂ := fun x => if k x = 0 then 0 else (starRingEnd ℂ) (k x) / (‖k x‖ : ℂ)
  have hFm : Measurable F := by
    refine Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const ?_
    exact ((Complex.continuous_conj.measurable).comp hk).div (Complex.measurable_ofReal.comp hk.norm)
  have hFb : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    simp only [F]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hFk : ∀ x, F x * k x = (‖k x‖ : ℂ) := by
    intro x
    simp only [F]
    split_ifs with h
    · simp [h]
    · have hn : (‖k x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      push_cast; ring
  have e := hF F ⟨hFm, 1, hFb⟩
  simp only [hFk] at e
  have h1 : ((∫ x, ‖k x‖ ∂ν₀ : ℝ) : ℂ) = ∫ x, F x * d₁ x ∂ν₁ := by
    rw [e, integral_complex_ofReal]
  have h2 : ‖∫ x, F x * d₁ x ∂ν₁‖ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact Filter.Eventually.of_forall fun x => norm_nonneg _
    · exact (Integrable.of_bound (μ := ν₁) hd.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hd1 x))
    · exact Filter.Eventually.of_forall fun x => by
        dsimp only; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hFb x)
  have h3 : ∫ x, ‖k x‖ ∂ν₀ ≤ ‖((∫ x, ‖k x‖ ∂ν₀ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact Real.le_norm_self _
  rw [h1] at h3
  exact h3.trans h2
end tv

section sper
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem slice_per (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (hreg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.IsRegularSliceOffPlace Z Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (hKm : ∀ f : GT T₀ r → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => K x f)
    (jS : ℕ) (hSg : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jS B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ),
        Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν')
    (jA : ℕ) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (CL : ℝ) (hLB : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k),
      m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) → ‖lift Sg π F x‖ ≤ CL)
    (hLM : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Continuous F →
      Measurable (lift Sg π F))
    (jT : ℕ) (hTV : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jT B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν')
    (hD : ℤ → GT T₀ r → ℂ) (hlc : ∀ j, IsLocallyConstant (hD j)) (hcs : ∀ j, HasCompactSupport (hD j))
    (Sgt : ℤ → Finset (RamanujanSelberg.Pl k)) (νt : ℤ → Measure (ArtinGalois.Pair.Dat k)) (dt : ℤ → ArtinGalois.Pair.Dat k → ℂ)
    (hdata : ∀ j, Z.Unr (Sgt j) ∧ Z.InPoincareClosure (Sgt j) (Z.P fun g => h₀ g * hD j (prT T₀ g)) ∧
      Z.IsWhittakerSpectralMeasure (Sgt j) (Z.P fun g => h₀ g * hD j (prT T₀ g)) (νt j) (dt j))
    (hsum : Summable fun j => (νt j Set.univ).toReal)
    {m : ℕ} (π : Fin m → Form k) (hm : m ≤ r) (G : (Fin m → ℝ) → ℂ) (hG : Continuous G) (hGc : HasCompactSupport G) :
    (∀ j, ∫ x, lift (Sgt j) π G x * dt j x ∂νt j = ∫ x, lift Sg π G x * K x (hD j) ∂ν₀) ∧
    (∀ j, Integrable (fun x => lift Sg π G x * K x (hD j)) ν₀) ∧
    Summable fun j => ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ := by
  have one := fun j => slice_integral_eq_spectralDensity Z hreg hX0 hK jS hSg jA hEx CL hLB hLM (hD j) (hlc j) (hcs j) (Sgt j) (νt j) (dt j)
    (hdata j).1 (hdata j).2.1 (hdata j).2.2 π hm G hG hGc
  refine ⟨fun j => (one j).1, fun j => (one j).2, ?_⟩
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  set Cb : ℝ := (max BG 0 + 1) * CL with hCb
  have hlb : ∀ᵐ x ∂ν₀, ‖lift Sg π G x‖ ≤ Cb := hX0.mono fun x hx =>
    lift_bound (r := r) Sg π G CL (max BG 0) (fun t => (hBG t).trans (le_max_left _ _)) (le_max_right _ _)
      (fun S x hX F hF => hLB Sg m π S x hm hX F hF) x hx
  have bound : ∀ j, ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ |Cb| * (νt j Set.univ).toReal := by
    intro j
    obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jA (hD j) (hlc j) (hcs j)
    obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L B hreg.2.1 hInH hL hLev hB hSob
    obtain ⟨hint, hFK⟩ := hK (hD j) (hlc j) (hcs j) ν₁ d₁ hSM₁
    haveI : IsFiniteMeasure ν₁ := hSM₁.1
    have t1 : ∫ x, ‖K x (hD j)‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ :=
      integral_norm_density_le hSM₁.2.1 hSM₁.2.2.1 (hKm _ (hlc j) (hcs j)) hFK
    obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jT (hD j) (hlc j) (hcs j)
    have t2 := hTV Sg (Sgt j) _ L' B' ν₁ (νt j) d₁ (dt j) hreg.2.1 (hdata j).1 hInH' (hdata j).2.1 hL' hLev' hB'
      hSob' hSM₁ (hdata j).2.2
    haveI : IsFiniteMeasure (νt j) := (hdata j).2.2.1
    have i1 : Integrable (fun x => ‖d₁ x‖) ν₁ := Integrable.of_bound (μ := ν₁) hSM₁.2.1.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hSM₁.2.2.1 x)
    have i2 : Integrable (fun x => ‖dt j x‖) (νt j) :=
      Integrable.of_bound (μ := νt j) (hdata j).2.2.2.1.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact (hdata j).2.2.2.2.1 x)
    have t3 : ∫ x, ‖d₁ x‖ ∂ν₁ = ∫ x, ‖dt j x‖ ∂νt j := by
      rw [integral_norm_eq_lintegral_enorm hSM₁.2.1.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm (hdata j).2.2.2.1.aestronglyMeasurable, t2]
    have t4 : ∫ x, ‖dt j x‖ ∂νt j ≤ (νt j Set.univ).toReal := by
      calc ∫ x, ‖dt j x‖ ∂νt j ≤ ∫ x, (1 : ℝ) ∂νt j :=
            integral_mono i2 (integrable_const 1) fun x => (hdata j).2.2.2.2.1 x
        _ = (νt j Set.univ).toReal := by simp [measureReal_def]
    have t5 : ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ ∫ x, |Cb| * ‖K x (hD j)‖ ∂ν₀ := by
      refine integral_mono_ae (one j).2.norm (hint.norm.const_mul _) ?_
      filter_upwards [hlb] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)
    rw [integral_const_mul] at t5
    calc ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ |Cb| * ∫ x, ‖K x (hD j)‖ ∂ν₀ := t5
      _ ≤ |Cb| * (νt j Set.univ).toReal :=
          mul_le_mul_of_nonneg_left (t1.trans (t3.trans_le t4)) (abs_nonneg _)
  exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) bound (hsum.mul_left _)
end sper

end ArtinGaloisProofs.SliceClassKernel

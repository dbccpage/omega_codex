import Gln.ArtinConjecture.GaloisFields.Adeles.VolumeGrowth.GridCoveringKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanDecompositionKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem AX_mono {a b : ℝ} (h : a ≤ b) {x : GL (Fin r) (InfiniteAdeles k)} (hx : x ∈ BoundedArchimedeanElements (k := k) a) : x ∈ BoundedArchimedeanElements (k := k) b :=
  fun i j w => ⟨(hx i j w).1.trans h, (hx i j w).2.trans h⟩

theorem triple (a1 a2 a3 : GL (Fin r) (InfiniteAdeles k)) (c T : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (h1 : a1 ∈ BoundedArchimedeanElements (k := k) c) (h2 : a2 ∈ BoundedArchimedeanElements (k := k) T) (h3 : a3 ∈ BoundedArchimedeanElements (k := k) c) :
    a1 * a2 * a3 ∈ BoundedArchimedeanElements (k := k) (r * (r * c * T) * c) := by
  have hrc : 0 ≤ (r : ℝ) * c * T := by positivity
  intro i j w
  constructor
  · rw [Units.val_mul, Units.val_mul]
    exact mul_ent _ _ (r * c * T) c hrc
      (mul_ent _ _ c T hc (fun i j w => (h1 i j w).1) (fun i j w => (h2 i j w).1)) (fun i j w => (h3 i j w).1) i j w
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, Units.val_mul, Units.val_mul]
    have := mul_ent _ _ (r * c * T) c hrc
      (mul_ent _ _ c T hc (fun i j w => (h3 i j w).2) (fun i j w => (h2 i j w).2)) (fun i j w => (h1 i j w).2) i j w
    exact this

theorem main (Z : Fix k r) (hr : 0 < r) (Ω : Set (RamanujanSelberg.G k r)) (hΩ : IsCompact Ω) : ∃ B C : ℝ, ∀ T : ℝ, 1 ≤ T →
    Z.μ (Ω * {g : RamanujanSelberg.G k r | IsArchimedeanElement g ∧ htI g ≤ T} * Ω) ≤ ENNReal.ofReal (C * T ^ B) := by
  haveI := Z.h
  obtain ⟨c0, hc0⟩ := hΩ.exists_bound_of_continuousOn (cont_htI (k := k) (r := r)).continuousOn
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = max c0 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := hcd ▸ le_max_right _ _
  have hc : ∀ ω ∈ Ω, htI ω ≤ c := fun ω h =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hc0 ω h).trans (hcd ▸ le_max_left _ _))
  obtain ⟨C₀, B₀, hcov⟩ := cover (k := k) hr
  obtain ⟨KA, hKA, hAK⟩ := AX_sub_range (k := k) (r := r) 2
  let K2 : Set (GL (Fin r) (FiniteAdelesOfField₂ k)) := pF '' Ω * pF '' Ω
  have hK2 : IsCompact K2 := (hΩ.image continuous_finitePartHom).mul (hΩ.image continuous_finitePartHom)
  let E : Set (RamanujanSelberg.G k r) := (fun q : GL (Fin r) (InfiniteAdeles k) × GL (Fin r) (FiniteAdelesOfField₂ k) => gI q.1 * gF q.2) '' (KA ×ˢ K2)
  have hE : IsCompact E :=
    (hKA.prod hK2).image ((continuous_infiniteEmbed.comp continuous_fst).mul (continuous_finiteEmbed.comp continuous_snd))
  have hEf : Z.μ E < ⊤ := hE.measure_lt_top
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨B₀, C₀ * ((r : ℝ) ^ 2 * c ^ 2) ^ B₀ * (Z.μ E).toReal, fun T hT => ?_⟩
  have hX : 1 ≤ (r : ℝ) ^ 2 * c ^ 2 * T := by
    have : 1 ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr'
    have : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have : 1 ≤ (r : ℝ) ^ 2 * c ^ 2 := one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)
    exact one_le_mul_of_one_le_of_one_le this hT
  obtain ⟨P, hPc, hPcov⟩ := hcov _ hX
  have hsub : Ω * {g : RamanujanSelberg.G k r | IsArchimedeanElement g ∧ htI g ≤ T} * Ω ⊆ ⋃ p ∈ P, (fun h => (gI p)⁻¹ * h) ⁻¹' E := by
    rintro g ⟨_, ⟨ω, hω, s, ⟨hsA, hsT⟩, rfl⟩, ω', hω', rfl⟩
    have hpg : pI (ω * s * ω') ∈ BoundedArchimedeanElements (k := k) ((r : ℝ) ^ 2 * c ^ 2 * T) := by
      rw [map_mul, map_mul]
      have := triple (pI ω) (pI s) (pI ω') c T (by linarith) (by linarith)
        (AX_mono (hc ω hω) (infinitePart_mem_boundedArchimedeanElements ω)) (AX_mono hsT (infinitePart_mem_boundedArchimedeanElements s)) (AX_mono (hc ω' hω') (infinitePart_mem_boundedArchimedeanElements ω'))
      have e : (r : ℝ) * (r * c * T) * c = (r : ℝ) ^ 2 * c ^ 2 * T := by ring
      rw [e] at this
      exact this
    obtain ⟨p, hp, hpx⟩ := hPcov _ hpg
    refine Set.mem_biUnion hp ?_
    show (gI p)⁻¹ * (ω * s * ω') ∈ E
    refine ⟨(p⁻¹ * pI (ω * s * ω'), pF (ω * s * ω')), ⟨hAK hpx, ?_⟩, ?_⟩
    · show pF (ω * s * ω') ∈ pF '' Ω * pF '' Ω
      rw [map_mul, map_mul, pF_eq_one_of_archG s hsA, mul_one]
      exact Set.mul_mem_mul ⟨ω, hω, rfl⟩ ⟨ω', hω', rfl⟩
    · show gI (p⁻¹ * pI (ω * s * ω')) * gF (pF (ω * s * ω')) = (gI p)⁻¹ * (ω * s * ω')
      rw [map_mul, map_inv, mul_assoc, ← decomp]
  calc Z.μ (Ω * {g : RamanujanSelberg.G k r | IsArchimedeanElement g ∧ htI g ≤ T} * Ω)
      ≤ Z.μ (⋃ p ∈ P, (fun h => (gI p)⁻¹ * h) ⁻¹' E) := measure_mono hsub
    _ ≤ ∑ p ∈ P, Z.μ ((fun h => (gI p)⁻¹ * h) ⁻¹' E) := measure_biUnion_finset_le _ _
    _ = ∑ p ∈ P, Z.μ E := Finset.sum_congr rfl fun p _ => measure_preimage_mul _ _ _
    _ = ENNReal.ofReal (P.card * (Z.μ E).toReal) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hEf.ne]
    _ ≤ ENNReal.ofReal (C₀ * ((r : ℝ) ^ 2 * c ^ 2) ^ B₀ * (Z.μ E).toReal * T ^ (B₀ : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_natCast]
      calc (P.card : ℝ) * (Z.μ E).toReal ≤ C₀ * ((r : ℝ) ^ 2 * c ^ 2 * T) ^ B₀ * (Z.μ E).toReal :=
            mul_le_mul_of_nonneg_right hPc ENNReal.toReal_nonneg
        _ = C₀ * ((r : ℝ) ^ 2 * c ^ 2) ^ B₀ * (Z.μ E).toReal * T ^ B₀ := by rw [mul_pow]; ring

end ArtinGaloisProofs.ArchimedeanDecompositionKey

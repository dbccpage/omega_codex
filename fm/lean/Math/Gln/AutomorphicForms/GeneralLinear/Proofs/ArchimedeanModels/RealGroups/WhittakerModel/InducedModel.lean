import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ElementsAtInfinity
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Complex RamanujanSelberg Matrix MeasureTheory Filter
open scoped Classical ComplexConjugate ContDiff

namespace GeneralLinearForms.Proofs₂.ArchimedeanModelTransfer
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SatakeSystemBackground

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem iiT (L : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (h : φ ∈ NormalisedPrincipalSeries L) (g : GL (Fin n) 𝕜) : (fun y => φ (y * g)) ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g₀ => ?_, fun y t x hy => ?_⟩
  · obtain ⟨Φ, hΦ, he⟩ := h.1 g₀
    refine ⟨fun x => Φ (fun a b => (Matrix.of x * g.val) a b), ?_, fun z => ?_⟩
    · refine hΦ.comp (ContDiff.contDiffOn ?_) fun x hx => ?_
      · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        refine ContDiff.sum fun c _ => ?_
        exact ((contDiff_apply_apply ℝ 𝕜 a c).mul contDiff_const)
      · show (Matrix.of fun a b => (Matrix.of x * g.val) a b).det ≠ 0
        have : (Matrix.of fun a b => (Matrix.of x * g.val) a b) = Matrix.of x * g.val := rfl
        rw [this, Matrix.det_mul]
        exact mul_ne_zero hx (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero
    · have := he (z * g)
      simp only [MonoidHom.id_apply] at this ⊢
      rw [← mul_assoc] at this
      exact this
  · have := h.2 y t (x * g) hy
    simp only [mul_assoc] at this ⊢
    exact this

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

theorem trans (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (x : ι → List CharacterEntry) (P : (ι → GL (Fin n) 𝕜 → ℂ) → AdelicBoundedContinuous k n) (hP : IsPrincipalSeriesIntertwiner₂ A 𝒱 x P)
    (φ : ι → GL (Fin n) 𝕜 → ℂ) (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) (z : ι → GL (Fin n) 𝕜) (l : List ι) (hl : l.Nodup) :
    RtH ((l.map fun i => jA A i (z i)).prod) (P φ) = P (fun i => if i ∈ l then fun y => φ i (y * z i) else φ i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have hm : ∀ j, (fun i => if i ∈ l then fun y => φ i (y * z i) else φ i) j ∈ NormalisedPrincipalSeries (mir (x j)) := by
      intro j
      by_cases h : j ∈ l
      · simp only [h, if_true]; exact iiT _ _ (hφ j) _
      · simp only [h, if_false]; exact hφ j
    rw [List.map_cons, List.prod_cons, map_mul, ContinuousLinearMap.mul_apply, ih (List.nodup_cons.1 hl).2]
    have h1 := hP.eq _ hm i (z i)
    show RepresentationAtInfinitePlace A i (z i) _ = _
    rw [← h1]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [Function.update_of_ne h, h]

theorem main : GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → GeneralLinearForms.MirabolicExpansion.St_co1 → GeneralLinearForms.MirabolicExpansion.CoefficientFourierRelation → GeneralLinearForms.AdelicAnalysis.St_cusp → ElementAtInfinityEqProductOfParts → SmoothVectorsFormSubspace → SmoothVectorsStableUnderDerivatives → ExistsBorelEquivariantFunctional → ExistsEquivariantMapToCuspForms → PrincipalSeriesWhittakerFunctional → ExistsArchimedeanWhittakerModel := by
  intro cmp nuk co1 co4 cusp pjE vs topA plc pfe mdY k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 c hμ hc hU hne
  obtain ⟨𝒱, hV⟩ := vs k f.n 𝒰
  obtain ⟨y₀, ℓ₀, x, τ, _, _, hP, _⟩ := plc k 𝕜 μ ι A f M 𝒰 𝒱 hμ hU hne hV
  obtain ⟨ν, hν⟩ := nuk 𝕜 f.n
  obtain ⟨P, h1, h2, h3⟩ := pfe k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  have hIP : IsPrincipalSeriesIntertwiner₂ A 𝒱 x P := ⟨h1, h2, fun φ h => (h3 φ h).1, fun φ h => (h3 φ h).2.1, fun φ h => (h3 φ h).2.2⟩
  have hlen : ∀ i, (x i).length = f.n := fun i => (hP.em i (Finset.mem_univ i)).1
  have hcl : ∀ v ∈ 𝒱, v = 0 ∨ InCuspidalClass f v := fun v hv => (hU.2 v ((hV v).1 hv).1).1
  have hY := mdY k 𝕜 μ ι A f 𝒱 x P c hμ hc hlen hcl hIP
  have hck : (c : k) ≠ 0 := by rcases hc with rfl | rfl <;> simp
  set κ : G k f.n → ℂ := fun y => if h : glInfiniteComponent y = 1 then (hY y h).choose else 0 with hκ
  have hform : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ y x', glInfiniteComponent y = 1 →
      co (c : k) 0 (P φ) (y * jE x') = κ y * ∏ i, Wf μ (c : 𝕜) (mir (x i)) (φ i) (A.gI i x') := by
    intro φ hφ y x' hy
    have e1 : co (c : k) 0 (P φ) (y * jE x') = co (c : k) 0 (RtH (jE x') (P φ)) y := ((co1 k f.n c).rt 0 (P φ) (jE x') y).symm
    have e2 : RtH (jE x') (P φ) = P (fun i y => φ i (y * A.gI i x')) := by
      rw [pjE k 𝕜 ι A f.n x']
      have := trans A 𝒱 x P hIP φ hφ (fun i => A.gI i x') Finset.univ.toList (Finset.nodup_toList _)
      simpa [pj] using this
    rw [e1, e2]
    have e3 := (hY y hy).choose_spec (fun i y => φ i (y * A.gI i x')) fun i => iiT _ _ (hφ i) _
    rw [e3]
    simp only [hκ, hy, dif_pos]
    rfl
  refine ⟨fun i => mir (x i), fun i => by simp [mir, hlen i], κ, ?_, fun φ hφ => ?_⟩
  · obtain ⟨φ, hφ, hne0⟩ := h1
    have hmem := (h3 φ hφ).1
    obtain ⟨hcf, _⟩ := (hcl _ hmem).resolve_left hne0
    have hcu : IsCuspidalFunction₂ (P φ : G k f.n → ℂ) := (cusp k f.n _).1 hcf
    have hw : co (c : k) 0 (P φ) ≠ 0 := (co4 k f.n c (P φ) hck hcu).2 hne0
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hw
    have hgi : glInfiniteComponent (g * (jE (glInfiniteComponent g))⁻¹) = 1 := by
      rw [map_mul, map_inv, ((cmp k f.n).jE (glInfiniteComponent g)).1, mul_inv_cancel]
    refine ⟨g * (jE (glInfiniteComponent g))⁻¹, hgi, fun h0 => hg ?_⟩
    have := hform φ hφ _ (glInfiniteComponent g) hgi
    rw [inv_mul_cancel_right, h0, zero_mul] at this
    simpa using this
  · have hmem := (h3 φ hφ).1
    exact ⟨P φ, ((hV _).1 hmem).1, ((hV _).1 hmem).2, (topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV _ hmem).2.1, hform φ hφ⟩

end GeneralLinearForms.Proofs₂.ArchimedeanModelTransfer

import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.RationalNonvanishingPoint

noncomputable section

open Classical

namespace PadicSections.G.SectionNonvanishingBasePoint

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem exists_base_fixed_point_section_ne_zero (hS0a : S0a) (hS0b : S0b) (hS0d : S0d) (hDv : Dv) (hS3 : S3) (hSx0 : PlaceDivisorThirteenthStatement)
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L2 : IntermediateField K Ω) (hL2 : IsAlgClosedFiniteTrdeg L2) {m : ℕ} (hm2 : 2 ≤ m) (hpm : ¬ p ∣ m)
    {Ψ : T.M → Ω} (hΨ : Ψ ∈ T.Sec L2 (m ^ 2) (m • (0 : T.M))) {Z : T.M} (hΨZ : Ψ Z ≠ 0) :
    ∃ Y, T.IsFixedOverSubfield (k0 K k Ω) Y ∧ Ψ Y ≠ 0 := by
  have hC0 := c0_of p K k Ω hp hU
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC0.1
  have hmm : 2 ≤ m ^ 2 := by nlinarith
  have hz : ∀ L : IntermediateField K Ω, T.IsFixedOverSubfield L (m • (0 : T.M)) := fun L σ _ => by
    rw [smul_zero, smul_zero]
  obtain ⟨b, hb, hbk⟩ := SpecializationLiftBaseField.exists_rational_lift_torsionQuotient hDv hp hU T hT m hpm
  haveI : Finite (T.TorsionQuotient m) := (hDv p K k Ω hp hU h T hT m hpm).2.1
  letI := Fintype.ofFinite (T.TorsionQuotient m)
  have S3L2 := hS3 p K k Ω hp hU h T hT L2 hL2 m 0 hm2 hpm (fun σ _ => smul_zero σ) b hb hbk
  have S3k := hS3 p K k Ω hp hU h T hT _ hk0 m 0 hm2 hpm (fun σ _ => smul_zero σ) b hb hbk
  set φ : T.TorsionQuotient m → T.M → Ω := fun x X => T.ϑ (m • X + 0 + b x) / T.χx (m • b x) X with hφdef
  have hmem : Ψ ∈ Submodule.span L2 (Set.range φ) := by
    rw [S3L2.2]; exact Submodule.subset_span hΨ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L2).1 hmem
  obtain ⟨x0, hx0⟩ : ∃ x0, c x0 ≠ 0 := by
    by_contra hc0
    push_neg at hc0
    apply hΨZ
    rw [← hc]
    simp [hc0]
  have hcx0 : ((c x0 : L2) : Ω) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  obtain ⟨π, hπ⟩ : ∃ π : Module.Dual (k0 K k Ω) Ω, π (c x0 : Ω) ≠ 0 := by
    by_contra hπ
    push_neg at hπ
    exact hcx0 ((Module.forall_dual_apply_eq_zero_iff (k0 K k Ω) _).1 hπ)
  have dS := hS0d p K k Ω hp hU h T hT _ hk0 (m ^ 2) (m • (0 : T.M)) hmm (hz _)
  let Ssub : Submodule (k0 K k Ω) (T.M → Ω) :=
    { carrier := T.Sec (k0 K k Ω) (m ^ 2) (m • (0 : T.M))
      add_mem' := fun {a b} ha hb => dS.2.1 a b ha hb
      zero_mem' := dS.1
      smul_mem' := fun a f hf => by
        have := dS.2.2 (a : Ω) a.2 f hf
        convert this using 1
        first | rfl | (funext X; rfl) | (skip) }
  have hspan : Submodule.span (k0 K k Ω) (Set.range φ) ≤ Ssub := by
    rw [S3k.2]; exact Submodule.span_le.2 (fun f hf => hf)
  have hφmem : ∀ x, φ x ∈ T.Sec (k0 K k Ω) (m ^ 2) (m • (0 : T.M)) :=
    fun x => hspan (Submodule.subset_span ⟨x, rfl⟩)
  set G : T.M → Ω := ∑ x, π (c x : Ω) • φ x with hGdef
  have hGmem : G ∈ T.Sec (k0 K k Ω) (m ^ 2) (m • (0 : T.M)) :=
    Ssub.sum_mem (fun x _ => Ssub.smul_mem _ (hφmem x))
  have hG0 : G ≠ 0 := by
    intro h0
    have li := (Fintype.linearIndependent_iff).1 S3k.1 (fun x => π (c x : Ω)) h0
    exact hπ (by simpa using li x0)
  obtain ⟨X1, hX1⟩ : ∃ X, G X ≠ 0 := by
    by_contra hc0
    push_neg at hc0
    exact hG0 (funext hc0)
  have aSk := hS0a p K k Ω hp hU h T hT _ hk0
  have hcov : ∀ Y, T.IsFixedOverSubfield (k0 K k Ω) Y → ∃ x, φ x Y ≠ 0 := by
    intro Y _
    obtain ⟨B', hB', hB's, hB'n⟩ := aSk.2.2.2 (m ^ 2) (m • (0 : T.M)) {Y} hmm (hz _)
    have hD' := aSk.1 (m ^ 2) B' hmm hB'
    rw [hB's] at hD'
    have : T.ThetaTranslateProduct B' ∈ Submodule.span (k0 K k Ω) (Set.range φ) := by
      rw [S3k.2]; exact Submodule.subset_span hD'
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    by_contra hc0
    push_neg at hc0
    apply hB'n Y (by simp)
    rw [← hd]
    simp [Finset.sum_apply, hc0]
  obtain ⟨Y, hY, hGY⟩ := SpecializationLiftBaseField.exists_rationalPoint_ne_zero hSx0 hS0b hp hU T hT hmm (hz _) hGmem φ hφmem hcov hX1
  refine ⟨Y, hY, ?_⟩
  have hval : ∀ x, φ x Y ∈ k0 K k Ω := fun x =>
    ThetaSectionValuesAtFixedPoints.section_value_mem_of_isRationalPoint hS0a hp hU T hT _ hk0 hmm (hz _) (hφmem x) hY
  intro h0
  apply hGY
  set e : T.TorsionQuotient m → k0 K k Ω := fun x => ⟨φ x Y, hval x⟩ with hedef
  have e1 : Ψ Y = ∑ x, e x • ((c x : L2) : Ω) := by
    rw [← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, hedef]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Algebra.smul_def, Algebra.smul_def, mul_comm]
    rfl
  have e3 : G Y = ((π (∑ x, e x • ((c x : L2) : Ω)) : k0 K k Ω) : Ω) := by
    rw [map_sum]
    simp only [hGdef, Finset.sum_apply, Pi.smul_apply, map_smul, hedef]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Algebra.smul_def, smul_eq_mul, mul_comm]
    rfl
  rw [e3, ← e1, h0, map_zero]
  rfl

end PadicSections.G.SectionNonvanishingBasePoint

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.BasePointRationality

noncomputable section

open Classical

namespace PadicSections.G.DefinitionFieldPushforward

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PowerSubfieldChain

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem gl_push (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    {L : IntermediateField K Ω} {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) : C.gs σ D ∈ RationallySpannedDivisors C (L.map σ.toAlgHom) := by
  intro N
  have hpush : C.gs σ (D + C.nInf N) = C.gs σ D + C.nInf N := by
    show B.HDiv.push (C.lift σ) (D + C.nInf N) = _
    rw [map_add]
    exact congrArg (C.gs σ D + ·) (PadicSections.G.GaloisLiftRiemannRochSpace.galoisConj_nInf hp hU hC σ N)
  unfold Cv.IsSpannedOverSubfield
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx => hx.1)
  intro f hf
  set g := (C.lift σ).σ.symm f with hg
  have hgf : (C.lift σ).σ g = f := by rw [hg, RingEquiv.apply_symm_apply]
  have hgL : g ∈ B.LSp (D + C.nInf N) := by
    rw [DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ), hgf]
    show f ∈ B.LSp (C.gs σ (D + C.nInf N))
    rw [hpush]; exact hf
  rw [hD N] at hgL
  rw [← hgf]
  have claim : ∀ x ∈ Submodule.span Ω ((B.LSp (D + C.nInf N) : Set C.F) ∩ C.FunctionSubfieldOver L),
      (C.lift σ).σ x ∈ Submodule.span Ω ((B.LSp (C.gs σ D + C.nInf N) : Set C.F) ∩
        C.FunctionSubfieldOver (L.map σ.toAlgHom)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine Submodule.subset_span ⟨?_, PadicSections.G.GaloisLiftRiemannRochSpace.lift_mem_functionsOver_map hC σ L x hx.2⟩
      have := (DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ) _ x).1 hx.1
      show (C.lift σ).σ x ∈ B.LSp (C.gs σ D + C.nInf N)
      rw [← hpush]; exact this
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c x _ h1 =>
      rw [PadicSections.G.GaloisActionBiforms.lift_semi hC σ c x]
      exact Submodule.smul_mem _ _ h1
  exact claim g hgL

theorem fl_add_of_mem_lattice {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X z : T.M) (hz : z ∈ T.Λ) :
    T.fl (X + z) = T.fl X := by
  apply le_antisymm
  · refine (PadicSections.G.FieldOfSumSeparable.fieldOfDefinition_add_le_sup hT X z).trans ?_
    rw [hT.o5c z hz, sup_bot_eq]
  · have e : X = (X + z) + -z := by abel
    conv_lhs => rw [e]
    refine (PadicSections.G.FieldOfSumSeparable.fieldOfDefinition_add_le_sup hT _ _).trans ?_
    rw [hT.o5c _ (T.Λ.neg_mem hz), sup_bot_eq]

theorem perf_iter (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (r : ℕ) :
    ∀ c ∈ k0 K k Ω, ∃ d ∈ k0 K k Ω, d ^ p ^ r = c := by
  induction r with
  | zero => intro c hc; exact ⟨c, hc, by simp⟩
  | succ r ih =>
    intro c hc
    obtain ⟨d, hd, hdp⟩ := ih c hc
    obtain ⟨d', hd', hd'p⟩ := PadicSections.G.PBasisExpansionBaseField.k0_perfect hp hU d hd
    exact ⟨d', hd', by rw [pow_succ', pow_mul, hd'p, hdp]⟩

theorem algEquiv_map_mem_qa (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {a₀ a : T.M} (ha : T.Gen h (k0 K k Ω) a) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (hy : σ • a₀ - a ∈ T.Λ) : ∀ x ∈ SectionRatioField₂ (k0 K k Ω) T a₀, σ x ∈ SectionRatioField₂ (k0 K k Ω) T a := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hle : SectionRatioField₂ (k0 K k Ω) T a₀ ≤ (SectionRatioField₂ (k0 K k Ω) T a).map σ.symm.toAlgHom := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (hx | ⟨n, A, f, f', hn, hA, hf, hf', hne, rfl⟩)
    · refine (IntermediateField.mem_map _).mpr ⟨x, IntermediateField.subset_adjoin K _ (Or.inl hx), ?_⟩
      show σ.symm x = x
      rw [AlgEquiv.symm_apply_eq, hσ x hx]
    · have hs := Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hCl n A f' hn hA hf'
      have hrg := (Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hCl n A f hn hA hf).2.2.2 f' hf'
      have hf'0 : f' ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
      have hfa : f' a ≠ 0 := hs.1 hf'0 a ha
      have e1 := (hrg.1 a₀ hne).2.2 σ hσ
      have e2 : σ • a₀ = a + (σ • a₀ - a) := by abel
      have e3 := (hrg.1 a hfa).2.1 _ hy
      rw [← e2] at e3
      refine (IntermediateField.mem_map _).mpr ⟨f a / f' a, IntermediateField.subset_adjoin K _
        (Or.inr ⟨n, A, f, f', hn, hA, hf, hf', hfa, rfl⟩), ?_⟩
      show σ.symm (f a / f' a) = f a₀ / f' a₀
      rw [AlgEquiv.symm_apply_eq]
      have := e1.symm.trans e3
      simpa only [Pi.div_apply] using this.symm
  intro x hx
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).mp (hle hx)
  rw [← hyx]
  simpa using hy

end PadicSections.G.DefinitionFieldPushforward

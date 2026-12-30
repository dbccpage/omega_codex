import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.Part02

noncomputable section

open Classical

namespace PadicSections.G.SpanOfPthPowers

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.KernelAndRootSpanning PadicSections.G.FrobeniusSpanRoots

theorem span_pow (hK : KernelSpannedOverSubfield) (hP : LogDerivSolutionsArePthPowerMultiples) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (hd0 : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
    (hdE : ∀ (E : IntermediateField K Ω), ∀ f ∈ C.FunctionSubfieldOver E, Δ.dr f ∈ C.FunctionSubfieldOver E)
    (E : IntermediateField K Ω) (g' : C.F) (Z Z' : C.Dv) (N : ℤ)
    (hdiv : B.IsDivOf Ω C.F g' (p • Z' - Z)) (hg : g' ≠ 0) (hZ : Z ∈ RationallySpannedDivisors C E)
    (hdl : Δ.dl g' ∈ C.FunctionSubfieldOver E) :
    B.LSp (Z' + C.nInf N) ≤
      Submodule.span Ω ((B.LSp (Z' + C.nInf N) : Set C.F) ∩ {e | g' * e ^ p ∈ C.FunctionSubfieldOver E}) := by
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of K C.F
  let φ : C.F →ₗ[Ω] C.F := (↑Δ.dr : C.F →ₗ[Ω] C.F) - LinearMap.mulLeft Ω (Δ.dl g')
  have hφa : ∀ x, φ x = Δ.dr x - Δ.dl g' * x := fun x => rfl
  have hφ : ∀ x ∈ C.FunctionSubfieldOver E, φ x ∈ C.FunctionSubfieldOver E := by
    intro x hx
    rw [hφa]
    exact (C.FunctionSubfieldOver E).sub_mem (hdE E x hx) ((C.FunctionSubfieldOver E).mul_mem hdl hx)
  have hO := hK p K k Ω hp hU C hC E (B.LSp (Z + C.nInf (p * N))) φ (hZ (p * N)) hφ
  have hroot : ∀ c : Ω, ∃ d : Ω, d ^ p = c := fun c => by
    have := hU.2.2.1
    exact IsAlgClosed.exists_pow_nat_eq c hp.pos
  intro f hf
  apply frob_span p hp hroot
  set T := ((B.LSp (Z' + C.nInf N) : Set C.F) ∩ {e | g' * e ^ p ∈ C.FunctionSubfieldOver E}) with hT
  have hmem : g' * f ^ p ∈ B.LSp (Z + C.nInf (p * N)) ⊓ LinearMap.ker φ := by
    obtain ⟨h1, h2⟩ := (hP p K k Ω hp hU C hC Δ hd0 g' Z Z' N hdiv hg (g' * f ^ p)).2 ⟨f, hf, rfl⟩
    refine ⟨h1, ?_⟩
    show g' * f ^ p ∈ LinearMap.ker φ
    rw [LinearMap.mem_ker, hφa, h2, sub_self]
  rw [hO] at hmem
  have hsub : ((B.LSp (Z + C.nInf (p * N)) ⊓ LinearMap.ker φ : Submodule Ω C.F) : Set C.F) ∩
      (C.FunctionSubfieldOver E : Set C.F) ⊆ (LinearMap.mulLeft Ω g') '' ((fun e => e ^ p) '' T) := by
    rintro s ⟨⟨hs1, hs2⟩, hs3⟩
    have hs2' : Δ.dr s = Δ.dl g' * s := by
      have h := LinearMap.mem_ker.1 hs2
      rw [hφa, sub_eq_zero] at h
      exact h
    obtain ⟨e, he, rfl⟩ := (hP p K k Ω hp hU C hC Δ hd0 g' Z Z' N hdiv hg s).1 ⟨hs1, hs2'⟩
    exact ⟨e ^ p, ⟨e, ⟨he, hs3⟩, rfl⟩, rfl⟩
  have h3 : g' * f ^ p ∈ Submodule.span Ω ((LinearMap.mulLeft Ω g') '' ((fun e => e ^ p) '' T)) :=
    Submodule.span_mono hsub hmem
  rw [Submodule.span_image] at h3
  obtain ⟨y, hy, hyeq⟩ := h3
  have hy' : y = f ^ p := by
    rw [LinearMap.mulLeft_apply] at hyeq
    exact mul_left_cancel₀ hg hyeq
  exact hy' ▸ hy

end PadicSections.G.SpanOfPthPowers

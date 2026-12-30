import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.StabilityStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PullbackClassEquivariant : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)) (a : 𝓕.T.M) (E : 𝓕.Zm.C.Dv), HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' a E →
      ∃ a' : 𝓕.T.M, HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' a' (B.HDiv.push (ka (ρZ g)) E)

theorem actionPairPreservesSpan_of2 (hAu0 : CurveAutomorphismProperties) (hKc : PullbackClassEquivariant) : ActionPairPreservesSpan := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' g
  have h𝓕' := h𝓕
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hZm, -⟩ := h𝓕'
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hAu : ρZ g ∈ RationalAutomorphisms k 𝓕.Zm.C := hPa.2.2.2.1 g
  have hdl := (hAu0 p k k Ω (Fact.out) hU2 𝓕.Zm.C hMd0 Δ' (ρZ g) hAu).2.2.2.2.1
  have hgen : ∀ (a : 𝓕.T.M) (E : 𝓕.Zm.C.Dv) (f : 𝓕.Zm.C.F), HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' a E → f ≠ 0 →
      B.IsDivOf Ω 𝓕.Zm.C.F f (p • E) → Δ'.sh (ρZ g) (Δ'.dl f) ∈ Sl p Δ' 𝓕.T 𝓕.π' := by
    intro a E f hK hf hd
    obtain ⟨a', hK'⟩ := hKc p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa g a E hK
    apply Submodule.subset_span
    refine ⟨a', B.HDiv.push (ka (ρZ g)) E, ρZ g f, hK', by simpa using hf, ?_, hdl f⟩
    have := PadicSections.G.SUnitsModPowers.isDivOf_push (ka (ρZ g)) hd
    rw [map_nsmul] at this
    exact this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, E, f, hK, hf, hd, rfl⟩ := hx
    exact hgen a E f hK hf hd
  | zero => simpa [CoordinateDerivation₂.sh] using (Sl p Δ' 𝓕.T 𝓕.π').zero_mem
  | add x y _ _ hx hy =>
    have : Δ'.sh (ρZ g) (x + y) = Δ'.sh (ρZ g) x + Δ'.sh (ρZ g) y := by simp [CoordinateDerivation₂.sh, add_mul]
    rw [this]
    exact add_mem hx hy
  | smul c x _ hx =>
    have : Δ'.sh (ρZ g) (c • x) = c • Δ'.sh (ρZ g) x := by simp [CoordinateDerivation₂.sh, smul_mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ c hx

end PadicSections.G.Mv

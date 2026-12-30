import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open AutomorphicRepComparison (Fin' Pre IsCapelliFinite Mod IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsAdelicSubquotientIso HasSubquotientSatakeParameter InIndI AtI hk)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
namespace Fin2
section mods
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem lie_zero' {𝕜 : Type} [RCLike 𝕜] (j : RamanujanSelberg.GLFin n 𝕜 →* G K n) (X) : lieDerivativeAlong j X (0 : Fa K n) = 0 := by
  funext g
  show deriv (fun _ : ℝ => (0 : ℂ)) 0 = 0
  simp
theorem stable_bot₂ : IsAdelicLieCompactSubmodule (⊥ : Submodule ℂ (Fa K n)) := by
  intro φ hφ
  rw [Submodule.mem_bot] at hφ
  subst hφ
  have hr : ∀ g : G K n, rt g (0 : Fa K n) = 0 := fun g => rfl
  refine ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k _ => ?_, fun h => ?_⟩
  · rw [lie_zero']; exact zero_mem _
  · rw [lie_zero']; exact zero_mem _
  · rw [lie_zero']; exact zero_mem _
  · rw [hr]; exact zero_mem _
  · rw [hr]; exact zero_mem _
theorem stable_of_locally_stable {A : Submodule ℂ (Fa K n)} (h : ∀ φ ∈ A, ∃ U, IsAdelicLieCompactSubmodule U ∧ φ ∈ U ∧ U ≤ A) : IsAdelicLieCompactSubmodule A := by
  intro φ hφ
  obtain ⟨U, hU, hφU, hUA⟩ := h φ hφ
  obtain ⟨⟨a, b⟩, c, d⟩ := hU φ hφU
  exact ⟨⟨fun w X => hUA (a w X), fun w => ⟨fun X => hUA ((b w).1 X), fun X => hUA ((b w).2 X)⟩⟩,
    fun k hk => hUA (c k hk), fun x => hUA (d x)⟩
theorem stable_sInf {S : Set (Submodule ℂ (Fa K n))} (hS : ∀ U ∈ S, IsAdelicLieCompactSubmodule U) : IsAdelicLieCompactSubmodule (sInf S) := by
  intro φ hφ
  rw [Submodule.mem_sInf] at hφ
  refine ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k hk => ?_, fun x => ?_⟩ <;>
    refine Submodule.mem_sInf.2 fun U hU => ?_
  · exact (hS U hU φ (hφ U hU)).1.1 w X
  · exact ((hS U hU φ (hφ U hU)).1.2 w).1 X
  · exact ((hS U hU φ (hφ U hU)).1.2 w).2 X
  · exact (hS U hU φ (hφ U hU)).2.1 k hk
  · exact (hS U hU φ (hφ U hU)).2.2 x
theorem exists_irr (f : Fa K n) (h0 : f ≠ 0) (I : Submodule ℂ (Fa K n)) (hI : IsAdelicLieCompactSubmodule I) (hf : f ∈ I) :
    ∃ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ ∧ V₁ ≤ I ∧ f ∈ V₁ ∧ f ∉ V₀ := by
  set V₁ : Submodule ℂ (Fa K n) := sInf {U | IsAdelicLieCompactSubmodule U ∧ f ∈ U} with hV₁
  have s₁ : IsAdelicLieCompactSubmodule V₁ := stable_sInf fun U hU => hU.1
  have f₁ : f ∈ V₁ := Submodule.mem_sInf.2 fun U hU => hU.2
  have l₁ : ∀ U, IsAdelicLieCompactSubmodule U → f ∈ U → V₁ ≤ U := fun U hU hfU => sInf_le ⟨hU, hfU⟩
  let s : Set (Submodule ℂ (Fa K n)) := {U | IsAdelicLieCompactSubmodule U ∧ U ≤ V₁ ∧ f ∉ U}
  have hb : (⊥ : Submodule ℂ (Fa K n)) ∈ s :=
    ⟨stable_bot₂, bot_le, fun h => h0 ((Submodule.mem_bot ℂ).1 h)⟩
  obtain ⟨V₀, -, hm⟩ := zorn_le_nonempty₀ s (fun c hc hch y hy => by
    have hne : c.Nonempty := ⟨y, hy⟩
    have hd := hch.directedOn
    have hmem : ∀ z, z ∈ sSup c ↔ ∃ U ∈ c, z ∈ U := fun z => Submodule.mem_sSup_of_directed hne hd
    refine ⟨sSup c, ⟨stable_of_locally_stable fun φ hφ => ?_, sSup_le fun U hU => (hc hU).2.1, fun h => ?_⟩,
      fun z hz => le_sSup hz⟩
    · obtain ⟨U, hU, hφU⟩ := (hmem φ).1 hφ
      exact ⟨U, (hc hU).1, hφU, le_sSup hU⟩
    · obtain ⟨U, hU, hfU⟩ := (hmem f).1 h
      exact (hc hU).2.2 hfU) ⊥ hb
  obtain ⟨s₀, l₀, f₀⟩ := hm.prop
  refine ⟨V₀, V₁, ⟨s₀, s₁, lt_of_le_of_ne l₀ fun h => f₀ (h ▸ f₁), fun U hU h0U hU1 => ?_⟩,
    l₁ I hI hf, f₁, f₀⟩
  by_cases hfU : f ∈ U
  · exact Or.inr (le_antisymm hU1 (l₁ U hU hfU))
  · exact Or.inl (le_antisymm (hm.le_of_ge ⟨hU, hU1, hfU⟩ h0U) h0U)
end mods
end Fin2
theorem fin2_main : Fin2 := by
  intro hO hS hSe hH hW hWI
  refine ⟨fun K _ _ r m π hm => ⟨hO K r m π hm, ?_⟩, fun K _ _ r m π hm T hT => ?_⟩
  · obtain ⟨f, T, f0, gT, wf, tf, fx⟩ := hSe K r m π hm
    obtain ⟨⟨I, hI, sI⟩, hIn⟩ := hS K r m π hm
    have fi : InIndI π f := hIn T f gT wf tf
    obtain ⟨V₀, V₁, hir, hle, f₁, f₀⟩ := Fin2.exists_irr f f0 I sI ((hI f).2 fi)
    refine ⟨V₀, V₁, hir, fun g hg => (hI g).1 (hle hg), fun v hv => ?_⟩
    obtain ⟨hc, he⟩ := hH K r m π hm v hv
    have hK : RamanujanSelberg.KO v (∑ i, m i) = SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)) := (RamanujanSelberg.hkL K _ v).1
    refine ⟨hc, f, f₁, f₀, fun k hk => fx v hv k (hK ▸ hk), fun ϖ hϖ i hi => ?_⟩
    rw [he f fi (fx v hv) ϖ hϖ i hi, sub_self]
    exact zero_mem _
  · obtain ⟨⟨U, fU, hU⟩, -⟩ := hW K r m π hm T hT
    exact ⟨U, fU, fun f hf ht => hU f (hWI K r m π hm f hf) ht⟩
end IsobaricSumTheory
end

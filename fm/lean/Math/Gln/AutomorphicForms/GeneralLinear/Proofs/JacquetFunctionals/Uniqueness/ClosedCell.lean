import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.PowerMultiplication

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessClosedCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_k1 → ExponentListShiftRules → PartitionOfUnityLeibnizRule → LoweringOperatorIterate → WhittakerTypeLieAction → MultiplicationByCoordinatePower → St_u1 := by
  intro hk1 hlst hvE hsit htypL hu1b 𝕜 _ n c ι _ w k p L l hS hC hT A
  have hL := (htypL 𝕜 (n + 1) c L l hC).2 ((htypL 𝕜 (n + 1) c L l hC).1 hT)
  have hpow : ∀ (F : GL (Fin (n + 1)) 𝕜 → ℂ), Sm F → ∀ (a b : Fin (n + 1)), a < b → ∀ j : ℕ, Sm (fun g => vv 0 g ^ j * F g) ∧
      dH a b (fun g => vv 0 g ^ j * F g) = fun g => vv 0 g ^ j * dH a b F g := by
    intro F hF a b hab j
    have hb0 : b ≠ 0 := fun e => by subst e; exact absurd hab (Fin.not_lt_zero _)
    induction j with
    | zero => simpa using hF
    | succ j ih =>
      have e : (fun g => vv 0 g ^ (j + 1) * F g) = fun g => vv 0 g * (vv 0 g ^ j * F g) := by
        funext g; rw [pow_succ]; ring
      rw [e]
      obtain ⟨v1, -, v3, -⟩ := hvE 𝕜 n _ ih.1
      refine ⟨(hk1 𝕜 (n + 1) _ _ (v1 0).1 ih.1).2.2.2.1, ?_⟩
      rw [v3 a b 0, ih.2]
      funext g
      rw [if_neg hb0, zero_add, pow_succ]; ring
  induction A with
  | zero => intro f _; simp [LoweringIterate]
  | succ A ih =>
    intro f hf
    rw [ih f hf]
    set G := LoweringIterate w k p L A f with hG
    have hGm : G ∈ NormalisedPrincipalSeries (n := n + 1) (sh1 L n (-(A : ℤ) • tau 𝕜)) := (hsit 𝕜 n (c0 c) ι w k p hS L A).1 f hf
    have hl2 : sh1 (sh1 L n (-(A : ℤ) • tau 𝕜)) n (-tau 𝕜) = sh1 L n (-((A + 1 : ℕ) : ℤ) • tau 𝕜) := by
      rw [(hlst n L 0 0 (-(A : ℤ) • tau 𝕜) (-tau 𝕜)).2.2.2.2.2.1]
      congr 1
      push_cast
      module
    have := (hS (sh1 L n (-(A : ℤ) • tau 𝕜)) (l.comp (LinearMap.mulLeft ℂ fun g => vv 0 g ^ A)) (l.comp (LinearMap.mulLeft ℂ fun g => vv 0 g ^ (A + 1)))
      (by
        intro G' _
        show l (fun g => vv 0 g ^ A * (vv 0 g * G' g)) = l (fun g => vv 0 g ^ (A + 1) * G' g)
        congr 1; funext g; rw [pow_succ]; ring)
      (by
        intro F hF a b hab
        show l (fun g => vv 0 g ^ A * dH a b F g) = _ * l (fun g => vv 0 g ^ A * F g)
        rw [← (hpow F hF.1 a b hab A).2]
        exact hL _ (hu1b 𝕜 n L A F hF).1 a b hab)
      G hGm).2
    rw [hl2] at this
    exact this

end GeneralLinearForms.Proofs₂.UniquenessClosedCell

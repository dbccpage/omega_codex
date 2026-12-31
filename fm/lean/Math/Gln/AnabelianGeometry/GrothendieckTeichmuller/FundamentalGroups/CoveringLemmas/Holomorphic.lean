import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part01

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology

private theorem primitive_endpoint_ratio_unique {X H : Type} [Group H] (φ : X → X → H) (f : unitInterval → X)
    (ψ χ : unitInterval → H) (h : Prim φ f ψ) (k : Prim φ f χ) :
    ψ 1 * (ψ 0)⁻¹ = χ 1 * (χ 0)⁻¹ := by
  have l : IsLocallyConstant fun s => (χ s)⁻¹ * ψ s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [h t, k t] with s a b
    rw [a, b]; group
  have e : (χ 1)⁻¹ * ψ 1 = (χ 0)⁻¹ * ψ 0 := l.apply_eq_of_preconnectedSpace 1 0
  calc ψ 1 * (ψ 0)⁻¹ = χ 1 * ((χ 1)⁻¹ * ψ 1) * (ψ 0)⁻¹ := by group
    _ = χ 1 * (χ 0)⁻¹ := by rw [e]; group

theorem holonomy_of_cover (hHolCov : HolCov) :
    Hol := by
  intro X H _ _ φ hφ
  obtain ⟨cov, hc⟩ := hHolCov X H H φ hφ
  let _ : TopologicalSpace (X × H) := covT φ H
  have pr : ∀ (f : unitInterval → X) (Γ : unitInterval → X × H), Continuous Γ →
      (∀ s, (Γ s).1 = f s) → Prim φ f fun s => (Γ s).2 := by
    intro f Γ hΓ e
    obtain rfl : (fun s => (Γ s).1) = f := funext e
    exact (hc unitInterval _ (fun s => (Γ s).2) (cov.continuous.comp hΓ)).1 hΓ
  let L : ∀ (x y : X) (γ : Path x y) (c : H), C(unitInterval, X × H) := fun x y γ c =>
    cov.liftPath γ.toContinuousMap (x, c) γ.source
  have L1 : ∀ x y γ c s, (L x y γ c s).1 = γ s := fun x y γ c s =>
    congrFun (cov.liftPath_lifts γ.toContinuousMap (x, c) γ.source) s
  have L0 : ∀ x y γ c, L x y γ c 0 = (x, c) := fun x y γ c =>
    cov.liftPath_zero γ.toContinuousMap (x, c) γ.source
  let v : ∀ x y : X, Path x y → H := fun x y γ => (L x y γ 1 1).2
  have Lp : ∀ x y (γ : Path x y) c, Prim φ γ fun s => (L x y γ c s).2 := fun x y γ c =>
    pr _ _ (L x y γ c).continuous (L1 x y γ c)
  have hv : ∀ x y (γ : Path x y) ψ, Prim φ γ ψ → v x y γ = ψ 1 * (ψ 0)⁻¹ := by
    intro x y γ ψ hψ
    rw [primitive_endpoint_ratio_unique φ γ ψ _ hψ (Lp x y γ 1), L0, inv_one, mul_one]
  have h1 : ∀ x y z p q, v x z (p.trans q) = v y z q * v x y p := by
    intro x y z p q
    let A : Path (x, (1 : H)) (y, v x y p) :=
      ⟨L x y p 1, L0 x y p 1, Prod.ext ((L1 x y p 1 1).trans p.target) rfl⟩
    let B : Path (y, v x y p) (L y z q (v x y p) 1) := ⟨L y z q (v x y p), L0 _ _ _ _, rfl⟩
    have e : ∀ s, ((A.trans B) s).1 = (p.trans q) s := by
      intro s
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact L1 _ _ _ _ _
      · exact L1 _ _ _ _ _
    rw [hv _ _ _ _ (pr _ _ (A.trans B).continuous e), hv _ _ _ _ (Lp y z q (v x y p)),
      Path.source, Path.target, L0]
    simp
  have h2 : ∀ x y (p q : Path x y), p.Homotopic q → v x y p = v x y q := by
    intro x y p q h
    exact congrArg Prod.snd
      (cov.liftPath_apply_one_eq_of_homotopicRel h (x, 1) p.source q.source)
  refine Classical.epsilon_spec (p := IsHol φ) ⟨PathGroupoidUniversalGroup.lift v h1 h2, fun x y γ =>
    ⟨⟨_, Lp x y γ 1⟩, fun ψ hψ => ?_⟩⟩
  rw [PathGroupoidUniversalGroup.lift_apply_ucls, hv x y γ ψ hψ]

end PadicSections.GrothendieckTeichmullerTheory.T

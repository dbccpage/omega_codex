import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

namespace WindingLiftAdditive

theorem lift (g : C(unitInterval, ℂ)) (hg : ∀ s, g s ≠ 0) :
    ∃ θ : C(unitInterval, ℂ), ∀ s, g s = Complex.exp (θ s) := by
  let γ' : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨g s, hg s⟩, g.continuous.subtype_mk _⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ' (Complex.log (g 0))
    (by ext; simp [γ', Complex.exp_log (hg 0)])
  refine ⟨Γ, fun s => ?_⟩
  have := congrArg Subtype.val (congrFun hΓ s)
  simpa [γ'] using this.symm

theorem key {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x : X)
    (γ : Path x x) : ∃ (θ : C(unitInterval, ℂ)) (n : ℤ), (∀ s, f (γ s) = Complex.exp (θ s)) ∧
      θ 1 - θ 0 = 2 * Real.pi * Complex.I * n := by
  obtain ⟨θ, hθ⟩ := lift (f.comp γ.toContinuousMap) (fun s => hf _)
  have h0 := hθ 0
  have h1 := hθ 1
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.source, Path.target] at h0 h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h1.symm.trans h0)
  refine ⟨θ, n, fun s => hθ s, ?_⟩
  rw [hn]; ring

theorem zi_add_eq_mul (n n' : ℤ) : zi (n + n') = zi n * zi n' := by
  unfold zi; rw [ofAdd_add, map_mul]

end WindingLiftAdditive

theorem WindingLiftAdditive.main (h1 : P1.All) : WindingAndOrder.WDb := by
  intro X _ f hf
  have hc : ∀ a b : ProfiniteInt₃, a * b = b * a := h1.zh.1
  refine ⟨fun w w' x hw hw' p hp => ?_, fun f' w w' w'' x hf' hw hw' hw'' p hp => ?_⟩
  · have hS : Set.EqOn w w' (Subgroup.closure (PathClassesBetween x x) : Set (G X)) := by
      intro q hq
      induction hq using Subgroup.closure_induction with
      | mem q hq =>
        obtain ⟨γ, rfl⟩ := hq
        obtain ⟨θ, n, hθ, hn⟩ := WindingLiftAdditive.key f hf x γ
        rw [hw x γ θ n hθ hn, hw' x γ θ n hθ hn]
      | one => simp
      | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
      | inv a _ ha => rw [map_inv, map_inv, ha]
    have := hS.closure w.continuous w'.continuous
    exact this (by rw [← Subgroup.topologicalClosure_coe]; exact hp)
  · have hS : Set.EqOn (fun q => w'' q) (fun q => w q * w' q)
        (Subgroup.closure (PathClassesBetween x x) : Set (G X)) := by
      intro q hq
      induction hq using Subgroup.closure_induction with
      | mem q hq =>
        obtain ⟨γ, rfl⟩ := hq
        obtain ⟨θ, n, hθ, hn⟩ := WindingLiftAdditive.key f hf x γ
        obtain ⟨θ', n', hθ', hn'⟩ := WindingLiftAdditive.key f' hf' x γ
        have hs : ∀ s, (f * f') (γ s) = Complex.exp ((θ + θ') s) := by
          intro s; simp [hθ s, hθ' s, Complex.exp_add]
        have hd : (θ + θ') 1 - (θ + θ') 0 = 2 * Real.pi * Complex.I * ((n + n' : ℤ) : ℂ) := by
          simp only [ContinuousMap.add_apply]; push_cast
          linear_combination hn + hn'
        show w'' (cls γ) = w (cls γ) * w' (cls γ)
        rw [hw'' x γ _ _ hs hd, hw x γ θ n hθ hn, hw' x γ θ' n' hθ' hn', WindingLiftAdditive.zi_add_eq_mul]
      | one => simp
      | mul a b _ _ ha hb =>
        simp only at ha hb ⊢
        rw [map_mul, map_mul, map_mul, ha, hb, mul_assoc, mul_assoc, ← mul_assoc (w' a),
          hc (w' a) (w b), mul_assoc]
      | inv a _ ha =>
        simp only at ha ⊢
        rw [map_inv, map_inv, map_inv, ha, mul_inv_rev, hc]
    have := hS.closure w''.continuous (w.continuous.mul w'.continuous)
    exact this (by rw [← Subgroup.topologicalClosure_coe]; exact hp)

end PadicSections.GrothendieckTeichmullerTheory

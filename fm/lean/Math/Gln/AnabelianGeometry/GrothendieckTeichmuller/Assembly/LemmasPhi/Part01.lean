import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial Filter Topology

section
variable {Y : Type} [TopologicalSpace Y] {w : Y → ℂ}
theorem exists_log_lift_path_of_Lg {x y : Y} {γ : Path x y} {u a : ℂ} (h : IsLogarithmAlongPath w γ u) (ha : Complex.exp a = w x) :
    ∃ θ : Path a (a + u), ∀ s, w (γ s) = Complex.exp (θ s) := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨⟨⟨fun s => θ s + (a - θ 0), by fun_prop⟩, by simp, by simp only; linear_combination h2⟩, fun s => ?_⟩
  change _ = Complex.exp (θ s + (a - θ 0))
  rw [Complex.exp_add, Complex.exp_sub, ha, (congrArg w γ.source).symm.trans (h1 0), h1,
    div_self (Complex.exp_ne_zero _), mul_one]
theorem Lg_trans {x y z : Y} {γ : Path x y} {δ : Path y z} {u v : ℂ} (h : IsLogarithmAlongPath w γ u) (k : IsLogarithmAlongPath w δ v) :
    IsLogarithmAlongPath w (γ.trans δ) (u + v) := by
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨η, k1⟩ := exists_log_lift_path_of_Lg k (a := θ 1) (by rw [← h1, γ.target])
  refine ⟨((⟨θ, rfl, rfl⟩ : Path (θ 0) (θ 1)).trans η).toContinuousMap, fun s => ?_, ?_⟩
  · simp only [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs
    exacts [h1 _, k1 _]
  · simp only [Path.coe_toContinuousMap, Path.source, Path.target]; linear_combination h2
theorem Lg_symm {x y : Y} {γ : Path x y} {u : ℂ} (h : IsLogarithmAlongPath w γ u) : IsLogarithmAlongPath w γ.symm (-u) := by
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨θ.comp ⟨_, unitInterval.continuous_symm⟩, fun s => h1 _, by simp [← h2]⟩
theorem exists_loop_Lg_mul_cls_eq_zpow {x : Y} {δ : Path x x} {u : ℂ} (h : IsLogarithmAlongPath w δ u) (n : ℤ) :
    ∃ η : Path x x, IsLogarithmAlongPath w η (u * n) ∧ cls η = cls δ ^ n := by
  induction n with
  | zero => exact ⟨δ.trans δ.symm, by simpa using Lg_trans h (Lg_symm h), by simp [cls_trans, cls_symm]⟩
  | succ n ih =>
    obtain ⟨η, a, b⟩ := ih
    exact ⟨δ.trans η, by convert Lg_trans h a using 1; push_cast; ring, by rw [cls_trans, b, zpow_add_one]⟩
  | pred n ih =>
    obtain ⟨η, a, b⟩ := ih
    exact ⟨δ.symm.trans η, by convert Lg_trans (Lg_symm h) a using 1; push_cast; ring,
      by rw [cls_trans, b, cls_symm, zpow_sub_one]⟩
end

theorem cyc_holds₃ : ConvexTimesAnnulusCyclic := by
  intro V _ _ U R hU hR h0
  have A : ∀ (x y : {v : V × ℂ // v.1 ∈ U ∧ ‖v.2‖ ∈ R}) (γ δ : Path x y) u, IsLogarithmAlongPath (fun v => v.1.2) γ u →
      IsLogarithmAlongPath (fun v => v.1.2) δ u → cls γ = cls δ := by
    intro x y γ δ u hγ hδ
    have ha := Complex.exp_log (x := x.1.2) fun e => h0 (by simpa [e] using x.2.2)
    have cv : Convex ℝ (U ×ˢ (Complex.reLm ⁻¹' (Real.exp ⁻¹' R))) :=
      hU.prod ((hR.preimage_mono Real.exp_monotone).convex.linear_preimage _)
    let e : C(↥(U ×ˢ (Complex.reLm ⁻¹' (Real.exp ⁻¹' R))), {v : V × ℂ // v.1 ∈ U ∧ ‖v.2‖ ∈ R}) :=
      ⟨fun q => ⟨(q.1.1, Complex.exp q.1.2), q.2.1, by rw [Complex.norm_exp]; exact q.2.2⟩, by fun_prop⟩
    have L : ∀ γ : Path x y, IsLogarithmAlongPath (fun v => v.1.2) γ u → ∃ (a b : _) (η : Path a b),
        a.1 = (x.1.1, Complex.log x.1.2) ∧ b.1 = (y.1.1, Complex.log x.1.2 + u) ∧ profinitePathMap e (cls η) = cls γ := by
      intro γ h
      obtain ⟨θ, h1⟩ := exists_log_lift_path_of_Lg h ha
      have m : ∀ s, ((γ s).1.1, θ s) ∈ U ×ˢ (Complex.reLm ⁻¹' (Real.exp ⁻¹' R)) := fun s =>
        ⟨(γ s).2.1, by have := (γ s).2.2; rwa [h1 s, Complex.norm_exp] at this⟩
      exact ⟨⟨_, m 0⟩, ⟨_, m 1⟩, ⟨⟨fun s => ⟨_, m s⟩, by fun_prop⟩, rfl, rfl⟩, by simp, by simp,
        (gmap_cls_eq_cls_map _ _).trans (cls_congr _ _ fun s => Subtype.ext (Prod.ext rfl (h1 s).symm))⟩
    obtain ⟨a, b, η, a1, a2, a3⟩ := L γ hγ
    obtain ⟨a', b', η', b1, b2, b3⟩ := L δ hδ
    obtain rfl : a = a' := Subtype.ext (a1.trans b1.symm)
    obtain rfl : b = b' := Subtype.ext (a2.trans b2.symm)
    have := cv.contractibleSpace ⟨_, a.2⟩
    rw [← a3, ← b3, cls_hom (SimplyConnectedSpace.paths_homotopic η η')]
  refine fun x y => ⟨A x y, fun γ δ n hγ hδ => ?_⟩
  obtain ⟨η, a, b⟩ := exists_loop_Lg_mul_cls_eq_zpow hδ n
  exact (A x x γ η _ hγ a).trans b

end PadicSections.GrothendieckTeichmullerTheory.X

import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace WindingFunctorExistence
open Complex

variable {X : Type} [TopologicalSpace X]

theorem key (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) {x y : X} {p q : Path x y} (H : p.Homotopic q)
    (θ θ' : C(unitInterval, ℂ)) (h : ∀ s, f (p s) = exp (θ s)) (h' : ∀ s, f (q s) = exp (θ' s)) :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by
  let F : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  have e0 : exp (θ 0 - θ' 0) = 1 := by
    rw [exp_sub, ← h, ← h', p.source, q.source, div_self (hf x)]
  obtain ⟨K⟩ := H.map F
  have L := isCoveringMap_exp.liftHomotopyRel K (f₀' := θ)
    (f₁' := θ' + ContinuousMap.const _ (θ 0 - θ' 0)) ⟨0, .inl rfl, by simp⟩
    (funext fun s => Subtype.ext (h s).symm)
    (funext fun s => Subtype.ext (by
      change exp (θ' s + (θ 0 - θ' 0)) = f (q s)
      rw [exp_add, e0, mul_one, h']))
  have e1 : θ 1 = θ' 1 + (θ 0 - θ' 0) := L.fst_eq_snd (x := 1) (.inr rfl)
  rw [e1]; ring

theorem lifts (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) {x y : X} (p : Path x y) (e : ℂ)
    (he : f x = exp e) :
    ∃ θ : C(unitInterval, ℂ), (∀ s, f (p s) = exp (θ s)) ∧ θ 0 = e := by
  let F : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨θ, h1, h2⟩ := isCoveringMap_exp.exists_path_lifts (F.comp p.toContinuousMap) e
    (Subtype.ext (by
      change f (p 0) = exp e
      rw [p.source, he]))
  exact ⟨θ, fun s => (congrArg Subtype.val (congrFun h1 s)).symm, h2⟩

theorem num (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x y : X) (p : Path x y) :
    ∃ n : ℤ, ∀ θ : C(unitInterval, ℂ), (∀ s, f (p s) = exp (θ s)) →
      θ 1 - θ 0 - log (f y) + log (f x) = 2 * Real.pi * I * n := by
  obtain ⟨θ, h, h0⟩ := lifts f hf p _ (exp_log (hf x)).symm
  have : exp (θ 1) = exp (log (f y)) := by rw [← h, p.target, exp_log (hf y)]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
  refine ⟨n, fun θ' h' => ?_⟩
  rw [key f hf (Path.Homotopic.refl p) θ' θ h' h, hn, h0]; ring

theorem two_pi_I_mul_int_cancel {m n : ℤ} (h : (2 * Real.pi * I * m : ℂ) = 2 * Real.pi * I * n) : m = n :=
  Int.cast_injective (mul_left_cancel₀ two_pi_I_ne_zero h)

end WindingFunctorExistence

open Complex WindingFunctorExistence in
theorem WindingFunctorExistence.main (h1 : P1.All) : WindingAndOrder.WDa := by
  intro X _ f hf
  choose N hN using num f hf
  have a1 : ∀ x y z (p : Path x y) (q : Path y z), Multiplicative.ofAdd (N x z (p.trans q)) =
      Multiplicative.ofAdd (N y z q) * Multiplicative.ofAdd (N x y p) := by
    intro x y z p q
    rw [← ofAdd_add]
    congr 1
    obtain ⟨θ, h, -⟩ := lifts f hf p _ (exp_log (hf x)).symm
    obtain ⟨θ', h', h0⟩ := lifts f hf q (θ 1) (by rw [← h, p.target])
    let Γ : Path (θ 0) (θ' 1) := (⟨θ, rfl, rfl⟩ : Path (θ 0) (θ 1)).trans ⟨θ', h0, rfl⟩
    have e := hN x z (p.trans q) Γ.toContinuousMap (fun s => by
      change _ = exp (Γ s)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact h _
      · exact h' _)
    have s0 : Γ.toContinuousMap 0 = θ 0 := Γ.source
    have s1 : Γ.toContinuousMap 1 = θ' 1 := Γ.target
    rw [s0, s1] at e
    apply two_pi_I_mul_int_cancel
    rw [← e, Int.cast_add, mul_add, ← hN _ _ _ _ h, ← hN _ _ _ _ h', h0]; ring
  have a2 : ∀ x y (p q : Path x y), p.Homotopic q →
      Multiplicative.ofAdd (N x y p) = Multiplicative.ofAdd (N x y q) := by
    intro x y p q H
    congr 1
    obtain ⟨θ, h, -⟩ := lifts f hf p _ (exp_log (hf x)).symm
    obtain ⟨θ', h', -⟩ := lifts f hf q _ (exp_log (hf x)).symm
    apply two_pi_I_mul_int_cancel
    rw [← hN _ _ _ _ h, ← hN _ _ _ _ h', key f hf H θ θ' h h']
  refine ⟨Hat.lift (Hat.of.comp (PathGroupoidUniversalGroup.lift (fun x y p => Multiplicative.ofAdd (N x y p)) a1 a2)), ?_⟩
  intro x γ θ n h hn
  have : N x x γ = n := two_pi_I_mul_int_cancel (by rw [← hN _ _ _ _ h, ← hn]; ring)
  rw [cls, Hat.lift_of, MonoidHom.comp_apply, PathGroupoidUniversalGroup.lift_apply_ucls, this]; rfl

end PadicSections.GrothendieckTeichmullerTheory

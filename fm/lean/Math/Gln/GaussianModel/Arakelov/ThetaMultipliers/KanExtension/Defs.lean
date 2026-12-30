import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ToricExtension
import Gln.GaussianModel.Arakelov.GradedModules.BaseChange

noncomputable section
namespace Arakelov.Theta
open CategoryTheory Pres GaussianVarieties
open GaussianVarieties.Heart (Bundle)

variable {G B R : Type} [AddCommGroup G] [Ring B] [Ring R] [Algebra Qbar R] {𝒯 : Graded G B} {r : ℕ} (K : Bundle R r) (ξ : 𝒯.Axes r)

variable (𝒯 R) in
structure Const where
  ring : R →+* B
  mem (t) : ring t ∈ 𝒯.deg 0

variable (c : Const R 𝒯)

def Const.diff (p : ℕ) : Matrix (K.cx.V (p + 1)) (K.cx.V p) B := (K.cx.d p).map (eval ξ c.ring)

theorem Const.has_diff (p) : Has 𝒯 ((K.tw p - K.tw (p + 1)) • ξ.unit) (c.diff K ξ p) := fun i j => eval_mem ξ c.mem (K.cx.maps p i j)

theorem Const.diff_mul (p) : c.diff K ξ (p + 1) * c.diff K ξ p = 0 := by rw [Const.diff, Const.diff, ← Matrix.map_mul, K.cx.d_d]; simp

abbrev system : Pres ξ := ⟨fun _ => K.tw 1 • ξ.unit, fun _ => K.tw 0 • ξ.unit, _, (c.has_diff K ξ 0).maps⟩

abbrev low (w : ℕ) : Pres ξ := free ξ (ι := .of (Fin (r + 1) × K.cx.V 2)) fun _ => (K.tw 2 - w) • ξ.unit

def cover (w : ℕ) : low K ξ w ⟶ system K ξ c := homMk (.of fun i j => ξ.form i.1 ^ w * c.diff K ξ 1 i.2 j)
  (fun i j => Graded.mul_mem (Graded.pow_mem (ξ.mem i.1) w) (c.has_diff K ξ 1 i.2 j) (by dsimp; module)) <| mem_null .zero <| by
    ext i j
    simpa [Matrix.mul_apply, Finset.mul_sum, mul_assoc] using congr(ξ.form i.1 ^ w * $(c.diff_mul K ξ 0) i.2 j).symm

structure Probes.Rounds {ξ : 𝒯.Axes r} (𝒢 : Probes ξ) (X : Pres ξ) (𝓕 : Filter G) (k n : ℕ) : Prop where
  opens {P} : 𝒢.good P → ∀ᶠ d in 𝓕, 𝒢.good (P.twist d)
  free {P : Pres ξ} : P.rel = 0 → (∀ i, -(k • ξ.unit) - P.src i ∈ ξ.cone) → 𝒢.good P
  regular {C D Λ : Type} [Ring C] [Ring D] [Ring Λ] {𝒞 : Graded G C} {𝒟 : Graded G D} {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E)
    (η : Monomials 𝒯 𝒞) (y : Fin (r + 1) → C) : (∀ j, y j ∈ 𝒞.deg ξ.unit ∧ η.ring (y j) = ξ.form j) →
      ∀ a ∈ ξ.window 0 n, (Φ.toric 𝒢 X η).KoszulExact y (ξ.from a)

variable {A C D Λ : Type} [Ring A] [CommRing C] [Ring D] [Ring Λ] {𝒜 : Graded G A} (𝒞 : Graded G C) {𝒟 : Graded G D}

variable (R) in
@[simps] def tensorConst : Const R (𝒞.tensor R) := ⟨Algebra.TensorProduct.includeRight.toRingHom, Graded.tmul_mem 𝒞.one_mem⟩

variable (R) in
def tensorMonomials : Monomials (𝒞.tensor R) 𝒞 where
  ring := Algebra.TensorProduct.includeLeftRingHom.codRestrict _ fun s => Subring.mem_center_iff.2 fun z =>
    z.inductionOn (motive := (Commute · (s ⊗ₜ 1))) (fun f t => (Commute.all f s).tmul (.one_right t)) fun _ _ => .add_left
  mem h := Graded.tmul_mem h 1

@[simp] theorem tensorMonomials_apply (t) : ((tensorMonomials R 𝒞).ring t).1 = t ⊗ₜ 1 := rfl

variable {ξ 𝒞} in
theorem Steps.Whole.regular {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} {Φ : Steps ξ θ E} {𝒢 : Probes ξ} {η : Monomials 𝒯 𝒞} (W : Φ.Whole 𝒜 𝒢 η) {X 𝓕 k n}
    (h : 𝒢.Rounds X 𝓕 k n) {y : Fin (r + 1) → C} (e : ∀ j, y j ∈ 𝒞.deg ξ.unit ∧ η.ring (y j) = ξ.form j) {a} (m : a ∈ ξ.window 0 n) :
    (W.mod X).KoszulExact (W.φ <| y ·) (ξ.from a) := by
  have : (W.mod X).koszul (W.φ <| y ·) (ξ.from a) = (Φ.toric 𝒢 X η).koszul y (ξ.from a) := LinearMap.ext fun v => funext fun U => by
    refine (Graded.Mod.koszul_apply ..).trans (.trans (Finset.sum_congr rfl fun j k => ?_) (Graded.Mod.koszul_apply (Φ.toric 𝒢 X η) ..).symm)
    have : y j ∈ 𝒞.deg (ξ.from a U - ξ.from a (U.erase j)) := Graded.cast (e j).1 (by simp only [Graded.Axes.from, ← Finset.card_erase_add_one k]; module)
    rw [W.mod_act (W.φ.mem this), W.act_toric _ this]; simp only [dite_eq_left this]
  exact (congrArg (fun d : Module.End Λ _ => d.ker ≤ d.range) this).mpr (h.regular Φ η y e a m)

end Arakelov.Theta

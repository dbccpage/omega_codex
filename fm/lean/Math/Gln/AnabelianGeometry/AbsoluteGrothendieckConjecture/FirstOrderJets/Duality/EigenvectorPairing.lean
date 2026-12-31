import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.OperatorOnCupProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.LinearAlgebra

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem sub_smul_mem_ZZ {Φ Ψ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Φ ∈ CrossedHomsToDual p W) (hΨ : Ψ ∈ CrossedHomsToDual p W) (a : ℂ_[p]) :
    Φ - a • Ψ ∈ CrossedHomsToDual p W :=
  ⟨fun m => (hΦ.1 m).sub ((hΨ.1 m).const_smul a), fun m m' y z hm => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hΦ.2 m m' y z hm - a * hΨ.2 m m' y z hm⟩

theorem exists_cupProduct_sub_smul_vanishing_at_cusp (D : Module.End ℂ_[p] (W →ₗ[ℂ_[p]] (F → ℂ_[p]))) (hD : ∀ Φ ∈ CrossedHomsToDual p W, D Φ ∈ CrossedHomsToDual p W)
    (f : F → ℂ_[p]) (x : F) (k la : ℂ_[p])
    (hS : ∀ Φ ∈ CrossedHomsToDual p W, ∀ h, coboundaryEqCupProduct Φ f h → coboundaryEqCupProduct (D Φ) f (T h - k • h) ∧ T h x = h x)
    (hx : ∀ h, coboundaryEqCupProduct (0 : W →ₗ[ℂ_[p]] (F → ℂ_[p])) f h → h x = 0)
    {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Φ ∈ CrossedHomsToDual p W) (hg : Φ ∈ D.maxGenEigenspace la) {h : F → ℂ_[p]}
    (hh : coboundaryEqCupProduct Φ f h) : ∃ h', coboundaryEqCupProduct (D Φ - la • Φ) f h' ∧ h' x = 0 := by
  have h1 : ∀ Φ ∈ CrossedHomsToDual p W, ∀ h, coboundaryEqCupProduct Φ f h → coboundaryEqCupProduct (D Φ - la • Φ) f (T h - k • h - la • h) ∧
      (T h - k • h - la • h) x = (1 - k - la) * h x := fun Φ hΦ h hh => by
    obtain ⟨e1, e2⟩ := hS Φ hΦ h hh
    refine ⟨⟨e1.1.sub (hh.1.const_smul la), fun y z m hm => ?_⟩, ?_⟩
    · have e3 := e1.2 y z m hm
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e3 ⊢
      linear_combination e3 - la * hh.2 y z m hm
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e2]
      ring
  have h2 : ∀ N : ℕ, ∀ Φ ∈ CrossedHomsToDual p W, ((D - la • 1) ^ N) Φ = 0 → ∀ h, coboundaryEqCupProduct Φ f h →
      (1 - k - la) ^ N * h x = 0 := by
    intro N
    induction N with
    | zero =>
      intro Φ _ h0 h hh
      rw [show Φ = 0 from h0] at hh
      rw [hx h hh, mul_zero]
    | succ N ih =>
      intro Φ hΦ h0 h hh
      obtain ⟨e1, e2⟩ := h1 Φ hΦ h hh
      have := ih _ (sub_smul_mem_ZZ (hD Φ hΦ) hΦ la) (by rw [pow_succ] at h0; exact h0) _ e1
      rw [e2] at this
      rw [pow_succ, mul_assoc, this]
  obtain ⟨N, hN⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hg
  obtain ⟨e1, e2⟩ := h1 Φ hΦ h hh
  refine ⟨_, e1, ?_⟩
  rw [e2]
  rcases mul_eq_zero.1 (h2 N Φ hΦ hN h hh) with h0 | h0
  · rw [eq_zero_of_pow_eq_zero h0, zero_mul]
  · rw [h0, mul_zero]

theorem exists_cupProduct_vanishing_of_mem_span (S : Set (F → ℂ_[p])) (hd : ∀ f ∈ Submodule.span ℂ_[p] S, ∀ y, inverseDifference f y ∈ W)
    (Ψ : W →ₗ[ℂ_[p]] (F → ℂ_[p])) (x : F) (hS : ∀ f ∈ S, ∃ h, coboundaryEqCupProduct Ψ f h ∧ h x = 0) :
    ∀ f ∈ Submodule.span ℂ_[p] S, ∃ h, coboundaryEqCupProduct Ψ f h ∧ h x = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero =>
    refine ⟨0, ⟨continuous_const, fun y z m hm => ?_⟩, rfl⟩
    rw [show m = 0 from Subtype.ext (hm.trans (funext fun w => by simp [inverseDifference]))]
    simp
  | add f g hf hg h1 h2 =>
    obtain ⟨h1, e1, e2⟩ := h1
    obtain ⟨h2, e3, e4⟩ := h2
    refine ⟨h1 + h2, ⟨e1.1.add e3.1, fun y z m hm => ?_⟩, by simp [e2, e4]⟩
    rw [show m = ⟨_, hd f hf y⟩ + ⟨_, hd g hg y⟩ from Subtype.ext (hm.trans (funext fun w => by
      simp only [inverseDifference, Submodule.coe_add, Pi.add_apply]; ring)), map_add]
    simp only [Pi.add_apply]
    linear_combination e1.2 y z ⟨_, hd f hf y⟩ rfl + e3.2 y z ⟨_, hd g hg y⟩ rfl
  | smul a f hf h1 =>
    obtain ⟨h1, e1, e2⟩ := h1
    refine ⟨a • h1, ⟨e1.1.const_smul a, fun y z m hm => ?_⟩, by simp [e2]⟩
    rw [show m = a • ⟨_, hd f hf y⟩ from Subtype.ext (hm.trans (funext fun w => by
      simp only [inverseDifference, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)), map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * e1.2 y z ⟨_, hd f hf y⟩ rfl

theorem additive_hom_cusp_eq_zero {g : ℕ} {α β : Fin g → F} {x : F} (hr : rel α β ![x] = 1) {h : F → ℂ_[p]}
    (hh : ∀ y z, h (y * z) = h y + h z) : h x = 0 := by
  let φ : F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun y => Multiplicative.ofAdd (h y)) fun y z => by
    rw [hh, ofAdd_add]
  have e := congrArg φ hr
  rw [rel, map_mul, map_one, map_list_prod, List.prod_eq_one (fun u hu => by
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, map_mul, map_inv] at hu
    obtain ⟨i, rfl⟩ := hu
    simp), one_mul] at e
  simpa [φ] using e

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂

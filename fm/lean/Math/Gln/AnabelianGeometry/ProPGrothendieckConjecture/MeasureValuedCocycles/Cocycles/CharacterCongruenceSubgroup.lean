import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.ReductionOfContinuousFunction

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime]

def characterCongruenceSubgroup₂ {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (h : Continuous χ) (n : ℕ) : OpenSubgroup G where
  toSubgroup := ((PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom _).comp χ)).ker
  isOpen' := ((isLocallyConstant_toZModPow₉ n).comp_continuous (Units.continuous_val.comp h)).isOpen_fiber 1

theorem mem_characterCongruenceSubgroup_iff {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {h : Continuous χ} {n : ℕ} {g : G} :
    g ∈ characterCongruenceSubgroup₂ χ h n ↔ PadicInt.toZModPow n (χ g : ℤ_[p]) = 1 := Iff.rfl

theorem padicMeasure_eq_zero_of_const_of_apply_zero {j k : ℕ} {a : ∀ k, LC p j k → ZMod (p ^ k)} (ha : IsPadicMeasure a) (h : ∀ r, a k (LocallyConstant.const _ r) = 0)
    (h' : ∀ φ : LC p j k, φ 0 = 0 → a k φ = 0) (φ : LC p j k) : a k φ = 0 := by
  rw [← sub_add_cancel φ (LocallyConstant.const _ (φ 0)), ha.1, h, h' _ (sub_self (φ 0)), add_zero]

theorem local_cocycle_lemma_of_lemmas : LocallyConstantContinuousLift → CocycleIntegration → LocalCocycleLemma := by
  intro hE hI p _ G W _ _ _ χ J hA
  refine ⟨hA.2.1, fun j m hm ha g hg k => padicMeasure_eq_zero_of_const_of_apply_zero (hm.1 g) (hm.2.1 g k) fun φ h0 => ?_⟩
  obtain ⟨n, Φ, hc, h1, h2⟩ := hE p j k j φ h0
  obtain ⟨κ, kc, k1, k2⟩ := (hI p G χ j Φ hc).2 m hm
  let ψ : characterCongruenceSubgroup₂ χ hA.1 n →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => ofAdd (κ x)) fun x y => by
    change ofAdd (κ (x.1 * y.1)) = _
    rw [k2 x y 1 fun t => by rw [one_mul]; exact h2 _ (mem_characterCongruenceSubgroup_iff.1 x.2) t, one_mul, ofAdd_add]
  have h3 := hA.2.2 _ ψ (continuous_ofAdd.comp (kc.comp continuous_subtype_val)) fun w x hx => by
    obtain ⟨a, -, h4⟩ := ha w
    change ofAdd (κ x) = ofAdd 0
    congr 1
    refine padicInt_ext_toZModPow fun l => ?_
    rw [← k1 x l (reduceContinuousFunction hc l) fun _ => rfl, h4 x hx l _ (reduceContinuousFunction hc l) fun t => ?_, sub_self, map_zero]
    change PadicInt.toZModPow l (Φ t) = _ * PadicInt.toZModPow l _
    rw [← h2 _ (mem_characterCongruenceSubgroup_iff.1 x.2) t, map_mul, map_pow]
    rfl
  have h5 : κ g = 0 := DFunLike.congr_fun h3 ⟨g, mem_characterCongruenceSubgroup_iff.2 (by rw [hg]; exact map_one _)⟩
  rw [k1 g k φ fun t => (h1 t).symm, h5, map_zero]
end ProPGrothendieck.MeasureValuedCocycles

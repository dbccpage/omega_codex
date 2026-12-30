import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.Projectivity

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_free (hI : In p) (hP : Pow_Cut p) (hK : Kch_Cut p) (hG : CurveGroupExists p) (hD : DivisibilityStatement p) :
    FreenessStatement p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S hπ hS
  classical
  have hproj := curveGroup_projective_of_nonempty p hI hP hK hG hD hπ hS
  have hfin : (fr_L p F : Set (F → ZMod p)).Finite := by
    by_contra hinf
    obtain ⟨T, hTs, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (p ^ (2 * gen k M + S.card) + 1)
    obtain ⟨d, hd, hc⟩ := fr_bound p hπ hS T (fun f hf => hTs hf)
    have h1 : p ^ d ≤ p ^ (2 * gen k M + S.card) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    omega
  haveI : Finite (fr_L p F) := hfin.to_subtype
  haveI : Module.Finite (ZMod p) (fr_L p F) := Module.Finite.of_finite
  set m := Module.finrank (ZMod p) (fr_L p F)
  let b := Module.finBasis (ZMod p) (fr_L p F)
  obtain ⟨d, hd, hc⟩ := fr_bound p hπ hS hfin.toFinset (fun f hf => hfin.mem_toFinset.1 hf)
  have hcard : hfin.toFinset.card = p ^ m := by
    rw [← Nat.card_eq_card_finite_toFinset hfin]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := fr_L p F)
    rw [Nat.card_zmod] at h1
    exact h1
  have hmd : m ≤ d := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (hcard ▸ hc)
  obtain ⟨x, hx⟩ := fr_dual p b
  have hgens : PuncturedLineInertia.Gens p x := by
    intro χ hχ hχx
    let f : fr_L p F := ⟨fun y => Multiplicative.toAdd (χ y), fun a c => by
      show Multiplicative.toAdd (χ (a * c)) = Multiplicative.toAdd (χ a) + Multiplicative.toAdd (χ c)
      rw [map_mul, toAdd_mul],
      (hχ.comp Multiplicative.toAdd : IsLocallyConstant (Multiplicative.toAdd ∘ χ))⟩
    have hc0 : ∀ i, b.repr f i = 0 := fun i => by
      have h1 := congrArg (fun g : fr_L p F => (g : F → ZMod p) (x i)) (b.sum_repr f)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      rw [h1]
      show Multiplicative.toAdd (χ (x i)) = 0
      rw [hχx i, toAdd_one]
    have hf0 : f = 0 := by
      rw [← b.sum_repr f]
      exact Finset.sum_eq_zero fun i _ => by rw [hc0, zero_smul]
    refine MonoidHom.ext fun y => ?_
    have h1 := congrFun (congrArg Subtype.val hf0) y
    exact toAdd_eq_zero.1 h1
  have hdual : ∀ i : Fin m, ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      ∀ j : Fin m, χ (x j) = Multiplicative.ofAdd (if j = i then 1 else 0) := fun i =>
    ⟨MonoidHom.mk' (fun y => Multiplicative.ofAdd ((b i : F → ZMod p) y))
        (fun a c => by rw [(b i).2.1, ofAdd_add]),
      (show IsLocallyConstant (Multiplicative.ofAdd ∘ (b i : F → ZMod p)) from (b i).2.2.comp _),
      fun j => by
        show Multiplicative.ofAdd ((b i : F → ZMod p) (x j)) = _
        rw [hx]⟩
  exact ⟨m, fun i => ⟨x i, Subgroup.mem_top _⟩, hI.free F m x hproj hgens hdual, by omega⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup

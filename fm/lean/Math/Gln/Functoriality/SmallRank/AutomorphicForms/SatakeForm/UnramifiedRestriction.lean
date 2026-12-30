import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace UnramifiedParameterRestriction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
theorem unramified_restrict_and_satake_eq_map_pow {x y : Pt} {s : CharactersWithLocalConditions.G} (o : Ov x y s) {φ : Par x} (u : Unr φ) : ∃ f : ℕ,
    Ideal.absNorm y.v.asIdeal = Ideal.absNorm x.v.asIdeal ^ f ∧
    Unr (resP x y s φ) ∧ SymmetricPowerDeduction.Loc.sat (resP x y s φ) = (SymmetricPowerDeduction.Loc.sat φ).map (· ^ f) := by
  obtain ⟨a, f, -, b, c, -⟩ := weil.sub o.mid y o.mid_le
  have cj := fun g => weil.conj x s g o.mem
  have hy := (weil.phi y).2.2.2
  have hm := (weil.phi o.mid).2.2.2
  refine ⟨f, ?_, ?_⟩
  · rw [← hy, b, hm]; rfl
  refine unr_op u _ (fun _ => pow_ne_zero _) fun t g hg => ?_
  have hgm : g ∈ WW x.k (s • x.P) := by
    have : g ∈ o.mid.W := (a ▸ hg).1
    rw [← o.eq]; exact this
  have hg' : s⁻¹ * g * s ∈ x.W := ((cj g).1).1 hgm
  refine (Z_res weil o φ t g).trans ?_
  have d : deg x.k x.P (s⁻¹ * g * s) = f * deg y.k y.P g := by
    rw [← (cj g).2, ← o.eq]; exact c g hg
  rw [restrictConjCharacter_of_mem hg, Z_unr u t hg', d]
  simp only [← zpow_natCast, ← _root_.zpow_mul, mul_neg]
theorem over_w {F K : Fld} [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K) (hi : Inc F K) (w : Pl K) :
    AutomorphicRepresentationsGL.PlaceLiesOver₆ h (w.under (𝓞 F)) w := by
  have e : RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) = algebraMap (𝓞 F) (𝓞 K) := by
    ext a
    exact (hi (a : F)).symm
  rw [AutomorphicRepresentationsGL.PlaceLiesOver₆, e]; rfl
theorem main {F K : Fld} [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K) (hi : Inc F K) (w : Pl K)
    (φ : WeilDeligneTheory.Par (ptV F (w.under (𝓞 F)))) (u : SymmetricPowerDeduction.Loc.Unr φ) :
    SymmetricPowerDeduction.Loc.Unr (resP (ptV F (w.under (𝓞 F))) (ptV K w) (WeilDeligneTheory.mv (ptV F (w.under (𝓞 F))) (ptV K w)) φ) ∧
    SymmetricPowerDeduction.Loc.sat (resP (ptV F (w.under (𝓞 F))) (ptV K w) (WeilDeligneTheory.mv (ptV F (w.under (𝓞 F))) (ptV K w)) φ) =
      (SymmetricPowerDeduction.Loc.sat φ).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨f, e, a, b⟩ := unramified_restrict_and_satake_eq_map_pow (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (over_w h hi w)) u
  refine ⟨a, ?_⟩
  have ev : (ptV F (w.under (𝓞 F))).v = w.under (𝓞 F) := rfl
  have ew : (ptV K w).v = w := rfl
  rw [ev, ew] at e
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have e2 := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) (w.under (𝓞 F)).asIdeal w.asIdeal
  have q1 : 1 < Ideal.absNorm (w.under (𝓞 F)).asIdeal := by
    have := (weil.phi (ptV F (w.under (𝓞 F)))).2.2
    exact lt_of_lt_of_eq this.1 this.2
  have ff : f = w.asIdeal.inertiaDeg (𝓞 F) := Nat.pow_right_injective q1 (e.symm.trans e2.symm)
  rw [← ff]; exact b
end UnramifiedParameterRestriction
end RamanujanSelberg
end
end
section
open NumberField
namespace RamanujanSelberg
theorem unramifiedParameterRestriction_holds : UnramifiedParameterRestriction₂ := fun _ _ _ _ _ h hi w => ⟨UnramifiedParameterRestriction.over_w h hi w, UnramifiedParameterRestriction.main h hi w⟩
end RamanujanSelberg
end

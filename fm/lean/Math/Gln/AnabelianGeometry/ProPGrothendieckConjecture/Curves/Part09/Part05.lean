import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_algEquiv_apply_algebraMap_eq {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (σ : RingAut F) (h : ∀ a, v (σ a) = v a) :
    ∃ g : Qb p ≃ₐ[ℚ_[p]] Qb p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c) := by
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  have n : ∀ c : ℚ_[p], v (algebraMap _ F c) = ‖c‖ := fun c => (vc _).trans (norm_algebraMap' _ c)
  have f : ∀ c : ℚ_[p], σ (algebraMap _ F c) = algebraMap _ F c := fun c => sub_eq_zero.1 (v.eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => by
    obtain ⟨q, hq⟩ := Padic.rat_dense p c (half_pos e)
    have a : σ (algebraMap _ F (q : ℚ_[p])) = algebraMap _ F (q : ℚ_[p]) := by rw [map_ratCast, map_ratCast]
    have b := v.sub_le_add (σ (algebraMap _ F (c - q))) (algebraMap _ F (c - q))
    rw [h, n, map_sub (algebraMap ℚ_[p] F), map_sub σ, a, sub_sub_sub_cancel_right] at b
    linarith) (v.nonneg _)))
  exact ⟨(AlgEquiv.ofRingEquiv (f := σ) f).restrictNormal (Qb p), fun c => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) f) (Qb p) c).symm⟩
theorem kummerRootsExist_holds : KummerRootsExist₂ := by
  intro p _ Y T v D x fu _ vc _ _ ζ O _ _ a3 m
  have z (n) := (a3 n).1.pow_eq_one
  refine ⟨fun e ce => exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_, fun N σ ⟨_, c, h⟩ => ?_⟩
  · convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
    exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
  · obtain ⟨g, hg⟩ := exists_algEquiv_apply_algebraMap_eq vc σ h
    obtain ⟨l, l', cl, cl', o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
    have k := (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ⟨RingHom.id _⟩ T fu a3 (σ := g.toRingEquiv) (τ := σ) (κ := 1) ⟨hg, fun d a => DFunLike.congr_fun (c d).eq a, by simp⟩) l l' cl cl'
    have k' : ((cyclotomicCharacter (Qb p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [o, mul_one] at k
      exact k.symm.trans o
    have s := cyclotomicCharacter.spec p (n := m) g.toRingEquiv (ζ m) (z m)
    rw [k', map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (z m), pow_one] at s
    rw [hg]
    exact congrArg _ s
end ProPGrothendieck.CurveTowers.O

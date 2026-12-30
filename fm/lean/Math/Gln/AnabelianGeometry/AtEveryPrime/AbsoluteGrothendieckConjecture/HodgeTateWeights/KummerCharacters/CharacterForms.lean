import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.CharacterForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (T : R.Pre0AtEveryPrime A)

theorem form_of_kummerCharacter_atEveryPrime (hE : T.E = ⊤) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (a : Qb p) (rr : ℕ → T.KK)
    (hr0 : rr 0 = T.x - algebraMap (Qb p) T.KK a) (hr : ∀ k, rr (k + 1) ^ p = rr k) (l : X.F → ℤ_[p])
    (hl : IsHom p ⊤ l)
    (hκ : ∀ v k, PadicInt.toZModPow k (l v) = rootChainKummerExponent (p := p) (towerRootOfUnityAtEveryPrime T) rr (geometricRingHomAtEveryPrime T hE v) k) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) ![1]
      ![(T.x - algebraMap (Qb p) T.KK a)⁻¹] := by
  haveI : FiniteDimensional (RatFunc (Qb p)) (T.M V) := (R.r_Gal_atEveryPrime p X A T V hV).1
  have hl' : IsHom p V l := ⟨hl.1.mono fun _ _ => Subgroup.mem_top _,
    fun x _ y _ => hl.2 x (Subgroup.mem_top _) y (Subgroup.mem_top _)⟩
  let f0 : T.M V := algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X - algebraMap (Qb p) (T.M V) a
  have hf0 : (f0 : T.KK) = T.x - algebraMap (Qb p) T.KK a := rfl
  have h0 : rr 0 ≠ 0 := hr0 ▸ tower_x_sub_algebraMap_ne_zero_atEveryPrime T a
  have hfix : geometricRingHomAtEveryPrime T hE 1 (rr 0) = rr 0 ∧ ∀ v, geometricRingHomAtEveryPrime T hE v (rr 0) = rr 0 := ⟨by
    rw [hr0, map_sub, geometricRingHom_x_atEveryPrime, geometricRingHom_alg_atEveryPrime], fun v => by rw [hr0, map_sub, geometricRingHom_x_atEveryPrime, geometricRingHom_alg_atEveryPrime]⟩
  have hf : ∀ i, f0 ≠ 0 ∧ rr i ^ (p ^ i) = (f0 : T.KK) ∧ ∀ d ∈ T.D ⊓ V,
      T.a d (rr i) = algebraMap (Qb p) T.KK (algClosureRootOfUnity p i) ^ (PadicInt.toZModPow i (l d)).val * rr i := fun i =>
    ⟨fun h => tower_x_sub_algebraMap_ne_zero_atEveryPrime T a (by rw [← hf0, h]; rfl), by rw [hf0, ← hr0]; exact root_chain_pow_pow_eq_zeroth rr hr i,
      fun d _ => by
        rw [action_eq_geometricRingHom_atEveryPrime, hκ]
        exact rootChainKummerExponent_spec (towerRootOfUnityAtEveryPrime T) rr (towerRootOfUnity_prim_atEveryPrime T) hr h0 _ (hfix.2 d) i⟩
  intro n G io q L x0 F hL D hs hx hxL hD hEv
  obtain ⟨hG, ht⟩ := R.LogarithmicForms.gHom_and_tendsto_logDeriv_at_point₂_atEveryPrime (W71.etaExistsUnique_holds₂ p) (W71.etaBoundByIndex_holds p) AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ (R.r_Pnt_atEveryPrime p) T V l hl'
    (fun _ => f0) rr hf n G io q L x0 F hL D hs hx hxL hD hEv
  refine ⟨hG, fun k => ?_⟩
  have e1 := tendsto_const_nhds_iff.1 (ht k)
  have e2 : dx (Qb p) (T.M V) f0 = 1 := by
    simp only [f0, map_sub, R.LogarithmicForms.dx_algebraMap_X, Derivation.map_algebraMap, sub_zero]
  rw [e2] at e1
  simp only [GaussField₂.frm, Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul]
  rw [← e1, IntermediateField.coe_div, hf0]
  simp

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters

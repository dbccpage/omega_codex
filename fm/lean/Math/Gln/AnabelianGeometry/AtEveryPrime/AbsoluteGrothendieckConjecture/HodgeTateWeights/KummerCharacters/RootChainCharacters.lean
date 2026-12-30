import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.RootChainCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FieldAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (T : R.Pre0AtEveryPrime A)

theorem exists_open_subgroup_fixing_element_atEveryPrime (hE : T.E = ⊤) (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ n ∈ N, geometricRingHomAtEveryPrime T hE n z = z := by
  obtain ⟨N, U, hN, -, h⟩ := T.cont z
  refine ⟨N, hN, fun n hn => ?_⟩
  simp only [geometricRingHomAtEveryPrime, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact h _ hn (by simp [SemidirectProduct.right_inl, U.one_mem])

theorem exists_kummer_character_toZModPow_eq_kummerExponent_atEveryPrime (hE : T.E = ⊤) {ι : Type} (rr : ι → ℕ → T.KK) (h0 : ∀ j, rr j 0 ≠ 0)
    (hr : ∀ j k, rr j (k + 1) ^ p = rr j k) (hfix : ∀ v j, geometricRingHomAtEveryPrime T hE v (rr j 0) = rr j 0) :
    ∃ κ : X.F → ι → ℤ_[p], (∀ v j k, PadicInt.toZModPow k (κ v j) =
      rootChainKummerExponent (p := p) (towerRootOfUnityAtEveryPrime T) (rr j) (geometricRingHomAtEveryPrime T hE v) k) ∧ ∀ j, IsHom p ⊤ fun v => κ v j := by
  have hε := towerRootOfUnity_prim_atEveryPrime T
  obtain ⟨L, hL⟩ := AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.exists_padicInt_of_compatible_toZModPow p
    (fun k (q : X.F × ι) => rootChainKummerExponent (p := p) (towerRootOfUnityAtEveryPrime T) (rr q.2) (geometricRingHomAtEveryPrime T hE q.1) k)
    (fun k q => rootChainKummerExponent_cast (towerRootOfUnityAtEveryPrime T) (rr q.2) hε (towerRootOfUnity_succ_atEveryPrime T) (hr q.2) (h0 q.2) _ (hfix q.1 q.2) k)
  refine ⟨fun v j => L (v, j), fun v j k => hL k (v, j), fun j => ⟨?_, fun v _ w _ => ?_⟩⟩
  · refine Continuous.continuousOn (AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.continuous_of_isLocallyConstant_toZModPow p _ fun k => ?_)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    obtain ⟨N, hN, hn⟩ := exists_open_subgroup_fixing_element_atEveryPrime T hE (rr j k)
    have ho : IsOpen {y : X.F | v⁻¹ * y ∈ N} := hN.preimage (continuous_const.mul continuous_id)
    filter_upwards [ho.mem_nhds (by simp [N.one_mem])] with y hy
    have hy' : y = v * (v⁻¹ * y) := by group
    simp only [hL]
    rw [hy', geometricRingHom_mul_atEveryPrime, rootChainKummerExponent_comp (towerRootOfUnityAtEveryPrime T) (rr j) hε (hr j) (h0 j) _ _ (hfix v j) (hfix _ j) k
      (geometricRingHom_alg_atEveryPrime T hE v _), rootChainKummerExponent_fix (towerRootOfUnityAtEveryPrime T) (rr j) hε (hr j) (h0 j) _ k (hn _ hy), add_zero]
  · refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    simp only [map_add, hL]
    rw [geometricRingHom_mul_atEveryPrime]
    exact rootChainKummerExponent_comp (towerRootOfUnityAtEveryPrime T) (rr j) hε (hr j) (h0 j) _ _ (hfix v j) (hfix w j) k (geometricRingHom_alg_atEveryPrime T hE v _)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters

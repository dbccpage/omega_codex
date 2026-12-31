import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.RamifiedPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ExtendedTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Faithfulness


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include H hT hV hMx

omit hV hMx in
theorem enlargedAction_pow_stabilises_place_atEveryPrime {e : curveStabiliserAtEveryPrime H T hT} {O : Place (Qb p) T.KK} (hO : ∀ z, z ∈ O.1 ↔ enlargedActionAtEveryPrime H T hT e z ∈ O.1)
    (n : ℕ) : ∀ z, z ∈ O.1 ↔ enlargedActionAtEveryPrime H T hT (e ^ n) z ∈ O.1 := by
  induction n with
  | zero => intro z; rw [pow_zero, map_one]; rfl
  | succ n ih =>
    intro z
    rw [pow_succ, map_mul]
    exact (hO z).trans (ih _)

theorem exists_pow_ne_one_mv_place_atEveryPrime {e : curveStabiliserAtEveryPrime H T hT} (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) {O : Place (Qb p) T.KK}
    (hO : ∀ z, z ∈ O.1 ↔ enlargedActionAtEveryPrime H T hT e z ∈ O.1) (h1 : (e : ArithSemidirectProduct₂AtEveryPrime A).left ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (e : ArithSemidirectProduct₂AtEveryPrime A).left ^ n ≠ 1 ∧ T.MapsPlaceTo₃ ((e : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) O O := by
  have hf' : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left := e3_eq_inl_atEveryPrime he
  obtain ⟨n, hn, hdn⟩ := exists_pow_mem_D_of_mem_curveStabiliser_atEveryPrime H T hT hV hMx (d := (e : ArithSemidirectProduct₂AtEveryPrime A).left) (by rw [← hf']; exact e.2)
  have hE : SemidirectProduct.inl ((e : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) ∈ T.E := hdn
  have hfn : (⟨_, le_curveStabiliser_atEveryPrime H T hT hE⟩ : curveStabiliserAtEveryPrime H T hT) = e ^ n := Subtype.ext (by
    show SemidirectProduct.inl ((e : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) = (e : ArithSemidirectProduct₂AtEveryPrime A) ^ n
    rw [map_pow, ← hf'])
  refine ⟨n, hn, fun k => h1 (eq_one_of_pow_eq_one_surface_atEveryPrime H.gi X hn k), hdn, fun z => ?_⟩
  rw [Pre0AtEveryPrime.a, dif_pos hE, ← enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ z]
  show _ ↔ enlargedActionAtEveryPrime H T hT ⟨_, le_curveStabiliser_atEveryPrime H T hT hE⟩ z ∈ O.1
  rw [hfn]
  exact enlargedAction_pow_stabilises_place_atEveryPrime H T hT hO n z

theorem enlarged_place_stabiliser_mem_cusp_atEveryPrime (O : Place (Qb p) T.KK) : ∃ (c : Fin X.n) (t : X.F), ∀ e : curveStabiliserAtEveryPrime H T hT,
    (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ enlargedActionAtEveryPrime H T hT e z ∈ O.1) →
      (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, h0⟩ := exists_cusp_mem_cyc_conj_of_mv_self_atEveryPrime (T := T) O
  refine ⟨c, t, fun e he hO => ?_⟩
  by_cases h1 : (e : ArithSemidirectProduct₂AtEveryPrime A).left = 1
  · rw [h1]; exact one_mem _
  obtain ⟨n, -, hu1, hu⟩ := exists_pow_ne_one_mv_place_atEveryPrime H T hT hV hMx he hO h1
  set d := (e : ArithSemidirectProduct₂AtEveryPrime A).left
  have hc := h0 _ hu
  have hc2 : d ^ n ∈ Cyc ((d * t) * X.x c * (d * t)⁻¹) := by
    have := e3_cyc_conj_atEveryPrime d hc
    rwa [show d * d ^ n * d⁻¹ = d ^ n by group,
      show d * (t * X.x c * t⁻¹) * d⁻¹ = (d * t) * X.x c * (d * t)⁻¹ by group] at this
  obtain ⟨-, k⟩ := (H.cuspCondition₂ X A ⊤ isOpen_univ).1 c c t (d * t) _ hu1 hc hc2
  have := e3_cyc_conj_atEveryPrime t k
  rwa [show t * (t⁻¹ * (d * t)) * t⁻¹ = d by group] at this

theorem enlarged_finitely_many_ramified_places_atEveryPrime : ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : curveStabiliserAtEveryPrime H T hT),
    (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ enlargedActionAtEveryPrime H T hT e z ∈ O.1) →
      ∃ O0 ∈ S, ∃ d : curveStabiliserAtEveryPrime H T hT, (d : ArithSemidirectProduct₂AtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ enlargedActionAtEveryPrime H T hT d z ∈ O.1 := by
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S, fun O e he he1 hO => ?_⟩
  have h1 : (e : ArithSemidirectProduct₂AtEveryPrime A).left ≠ 1 := fun k => he1 (Subtype.ext (by
    rw [e3_eq_inl_atEveryPrime he, k, map_one]; rfl))
  obtain ⟨n, -, hu1, hu⟩ := exists_pow_ne_one_mv_place_atEveryPrime H T hT hV hMx he hO h1
  have hE : SemidirectProduct.inl ((e : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) ∈ T.E := hu.1
  obtain ⟨O0, h0, d0, hd0, hd⟩ := hS O ⟨_, hE⟩ rfl
    (fun k => hu1 (e3_inl_inj_atEveryPrime (by have := congrArg Subtype.val k; simpa using this)))
    (fun z => by have := hu.2 z; rwa [Pre0AtEveryPrime.a, dif_pos hE] at this)
  exact ⟨O0, h0, ⟨d0, le_curveStabiliser_atEveryPrime H T hT d0.2⟩, hd0, fun z => by rw [enlargedAction_eq_act_atEveryPrime]; exact hd z⟩

end

end

end AbsoluteGrothendieck.W82.En

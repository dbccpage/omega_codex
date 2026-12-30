import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.LargeDenominatorHeight
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.Negligible
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet NumberField DigitHeight Size
open WittVector (ofPadicInt)

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittVanishing.PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] (D : PolynomialSystem F ι)

abbrev Coordinate : Type := Fin (D.s + 2) × ι

abbrev depth : D.Coordinate → ℕ := fun _ ↦ D.n

def graph (b : Bool) (c : D.Coordinate) : MvPolynomial ι (𝓞 F) :=
  X c.2 + if b ∧ c.1 ≠ 0 then D.relation c.2 else 0

def graphPoint (v : PadicPoint (𝓞 F)) (b : Bool) (z : ι → ℤ_[v.p]) : D.Coordinate → ℤ_[v.p] :=
  fun c ↦ eval₂ v.toPadicInt z (D.graph b c)

def activeCoords (i : ℕ) : Set D.Coordinate := {c | c.1 ≤ i + 1}

omit [NumberField F] in
theorem activeCoords_subset {i : ℕ} : D.activeCoords i ⊆ D.activeCoords (i + 1) :=
  fun _ ↦ Nat.le_succ_of_le

def weight (c : D.Coordinate) : ℝ := D.denomExponent c.2

def activePoleWeight (i : ℕ) : D.Coordinate → NNReal :=
  (D.activeCoords i).indicator (D.denomExponent ·.2 / D.k)

omit [NumberField F] in
theorem activePoleWeight_u (i : ℕ) : D.activePoleWeight i (0, D.u) = D.c / D.k :=
  Set.indicator_of_mem (by simp [activeCoords]) _

abbrev formDegree : ℕ := D.n * D.k * (2 * D.k ^ 2)

omit [NumberField F] in
theorem mul_le_formDegree : 2 * (D.n * D.k) ≤ D.formDegree := by
  grw [Nat.le_self_pow three_ne_zero D.k]
  lia

abbrev exponentRatio : ℕ := 32 * D.formDegree + 3

variable [Fintype ι]

omit [NumberField F] in
theorem card_wittIndex : Fintype.card (WittIndex D.depth) = (D.s + 2) * Fintype.card ι * D.n := by
  simp

open Classical in
def activeBlocks (i : ℕ) : Finset (WittIndex D.depth) := {β | β.1 ∈ D.activeCoords i}

omit [NumberField F] in
@[simp] theorem mem_activeBlocks {i β} : β ∈ D.activeBlocks i ↔ β.1 ∈ D.activeCoords i := by
    simp [activeBlocks]

omit [NumberField F] [Fintype ι] in
theorem weight_mem_Icc (c) : D.weight c ∈ Set.Icc (1 : ℝ) D.k :=
  (D.denomExponent_mem c.2).imp Nat.one_le_cast.2 Nat.cast_le.2

structure ScaledSolution (R : Subring (𝓞 F)) extends JetScales R D.n D.depth where
  e : ℕ
  card_le : Fintype.card ι ≤ D.k
  exponent_eq : Q = D.k * e
  le_errorRatio : 2 ^ 31 * Fintype.card (WittIndex D.depth) *
    D.exponentRatio ^ (D.s + 2) ≤ errorRatio
  x : ι → F
  offset : 𝓞 F
  ne_zero : offset ≠ 0
  coprime : IsCoprime (u : 𝓞 F) offset
  isSolution : D.IsSolution R (u ^ e) (J / Q) offset x

variable {D} {R : Subring (𝓞 F)} (S : ScaledSolution D R)

namespace ScaledSolution

include S in
theorem two_mul_le_formDegree : 2 * D.k ≤ D.formDegree := by
  grw [← D.mul_le_formDegree, ← Nat.le_mul_of_pos_left D.k S.depth_pos]

theorem mul_degree_le_errorRatio : 6 * (D.n * D.k) ≤ S.errorRatio := by
  grw [← S.le_errorRatio, ← (@Fintype.card_pos _ _ S.nonempty_wittIndex).nat_succ_le,
    ← Nat.le_self_pow (by omega) D.exponentRatio]
  lia [D.mul_le_formDegree]

theorem three_mul_k_lt_Q : 3 * D.k < S.Q := by
  nlinarith [S.mul_degree_le_errorRatio, S.errorRatio_le, D.k_pos, S.depth_pos]

abbrev t : ℕ := S.u ^ S.e

theorem mul_eq_Q_mul_div (c : ℕ) : (S.e * c : ℕ) = S.Q * (c / D.k : NNReal) := by
  have k_pos : 0 < D.k := D.k_pos
  simp [S.exponent_eq, field]

abbrev numerator : 𝓞 F := (S.t ^ D.c : ℕ) + S.offset

theorem hasDominantDenominator : HasDominantDenominator S.offset (S.t ^ D.c) := by
  have t_pos : 0 < S.t := pow_pos S.u_ne_zero.pos _
  refine ⟨by simpa using S.coprime.symm.pow_right.pow_right, by positivity, ?_⟩
  grw [Subring.house_le_of_mem_logHouseBall S.isSolution.mem_ball, Real.exp_one_gt_two,
    ← Real.exp_add,
    add_sub_cancel, ← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow S.t]

theorem graph_mem (b c) :
    D.graph b c ∈ smallPolysOver (D.k + 1) (R.logHouseBall (S.J / S.Q)) ι :=
  add_mem_smallPolyValues_succ
    (smallPolysOver_mono D.k_pos subset_rfl (X_mem_smallPolysOver _))
    (ite_mem.2 ⟨fun _ ↦ S.isSolution.relation_mem _, fun _ ↦ zero_mem_smallPolyValues⟩)

include S in
theorem degree_le (b c) : (D.graph b c).totalDegree ≤ D.k := by
  refine (totalDegree_add ..).trans (max_le ((totalDegree_X _).trans_le D.k_pos) ?_)
  split_ifs
  · exact totalDegree_le_of_mem_smallPolysOver (S.isSolution.relation_mem _)
  · exact zero_le

def specialization (k : FiltrationCone.Stage F) : ι → ℤ_[k.2.p] :=
  Classical.epsilon fun z ↦ ∀ f, aeval S.x f = 0 → eval₂ k.2.toPadicInt z f = 0

abbrev solutionPoint (k : FiltrationCone.Stage F) : D.Coordinate → ℤ_[k.2.p] :=
  S.specialization k ∘ Prod.snd

end ScaledSolution

structure SpecializedSolution where
  stage : FiltrationCone.Stage F
  Q_le_prime : S.Q ≤ stage.2.p
  specializes : ∀ f, aeval S.x f = 0 → eval₂ stage.2.toPadicInt (S.specialization stage) f = 0
  isUnit : IsUnit (stage.2.toPadicInt (S.offset * S.numerator))

open FiltrationCone in
theorem ScaledSolution.eventually_exists_specializedSolution :
    ∀ᶠ k in stageUltrafilter F, ∃ Y : SpecializedSolution S, Y.stage = k := by
  have numerator_ne : S.numerator ≠ 0 := by
    simpa [add_comm] using S.hasDominantDenominator.add_mul_ne_zero 0
  filter_upwards [eventually_le_prime fun _ ↦ S.Q,
    eventually_isUnit_stageUltrafilter (Nat.cast_ne_zero.2 S.u_ne_zero),
    eventually_isUnit_stageUltrafilter (mul_ne_zero S.ne_zero numerator_ne)]
    with k large u_unit isUnit
  have integral (l) : ∃ y d : 𝓞 F, IsUnit (k.2.toPadicInt d) ∧ (y : F) = d * S.x l := by
    obtain ⟨y, -, y_eq⟩ := S.isSolution.numerator l
    exact ⟨y, S.t ^ D.denomExponent l, by simpa using (u_unit.pow S.e).pow _, by simp [← y_eq]⟩
  exact ⟨⟨k, mod_cast large, Classical.epsilon_spec (k.2.exists_specialisation S.x integral),
    isUnit⟩, rfl⟩

namespace SpecializedSolution

variable {S} (Y : SpecializedSolution S)

abbrev specialization := S.specialization Y.stage

abbrev prime : PadicPoint (𝓞 F) := Y.stage.2

abbrev ConstantField : Type := AlgebraicClosure (ZMod Y.prime.p)

theorem toPadicInt_eq {c l} {y : 𝓞 F} (eq : S.t ^ c * S.x l = y) :
    Y.prime.toPadicInt y = S.t ^ c * Y.specialization l := by
  have relation := Y.specializes (C y - C (S.t ^ c : 𝓞 F) * X l) (by simp [← eq])
  rw [eval₂_sub, sub_eq_zero] at relation
  simpa using relation

theorem hasPoleOrderLE (l) :
    S.HasPoleOrderLE (S.specialization · l) (S.Q * (D.denomExponent l / D.k)) := by
  obtain ⟨y, mem, eq⟩ := S.isSolution.numerator l
  set c := D.denomExponent l
  have size_le : c * Real.log S.t + 1 ≤ ((S.e * c : ℕ) + 1) * S.J := by
    push_cast [Real.log_pow, S.log_eq]
    linarith [(S.scales.le_monomial : 1 ≤ S.J)]
  exact ⟨S.e * c, (S.mul_eq_Q_mul_div c).le, y,
    R.logHouseBall_mono size_le mem, S.eventually_exists_specializedSolution.mono fun _ ⟨Y, at_k⟩ ↦
      at_k ▸ by simpa [pow_mul] using (Y.toPadicInt_eq eq).symm⟩

variable (b : Bool)

abbrev solutionPoint : D.Coordinate → ℤ_[Y.prime.p] := S.solutionPoint Y.stage

theorem graphPoint_base : D.graphPoint _ b Y.specialization = Y.solutionPoint := by
  ext c
  simp [graphPoint, graph, apply_ite, Y.specializes _ (S.isSolution.aeval_relation _)]

theorem hasPoleOrderLE_graphPoint {y : ι → ℕ} (lt : ∀ l, y l < S.Q) (c) :
    S.HasPoleOrderLE (fun k ↦ D.graphPoint k.2 b (y ·) c) 0 := by
  let z (l : ι) : 𝓞 F := y l
  let ε := S.J / S.Q
  have Q_pos : (0 : ℝ) < S.Q := mod_cast (lt D.u).pos
  have Q_le : S.Q ≤ ε := (le_div_iff₀ Q_pos).2 S.scales.le_monomial
  have nonneg : 0 ≤ ε := S.Q.cast_nonneg.trans Q_le
  have z_mem (l) : z l ∈ R.logHouseBall ε := ⟨natCast_mem .., by
    grw [logHouse_natCast, Real.log_le_self (by positivity), lt l, Q_le]⟩
  have polyValue : eval z (D.graph b c) ∈ smallPolyValues (D.k + 1) (R.logHouseBall ε) :=
    smallPolyValues_mono le_rfl (Set.union_subset subset_rfl (Set.range_subset_iff.2 z_mem))
      (eval_mem_smallPolyValues (S.graph_mem b c) z)
  have k_lt : ((D.k + 1 : ℕ) + 1 : ℝ) ≤ S.Q :=
    mod_cast by lia [S.three_mul_k_lt_Q, D.k_pos]
  have size_le := calc (D.k + 1 : ℕ) * (ε + 1)
    _ ≤ S.Q * ε := by nlinarith
    _ = S.J := mul_div_cancel₀ _ Q_pos.ne'
  have value_mem : eval z (D.graph b c) ∈ R.logHouseBall S.J :=
    R.logHouseBall_mono size_le (Subring.logHouseBall_logHouseBall_subset nonneg polyValue)
  exact ⟨0, by simp, eval z (D.graph b c), by simpa using value_mem,
    by simp [z, graphPoint, eval₂_comp, Function.comp_def]⟩

theorem toPadicInt_numerator :
    Y.prime.toPadicInt S.numerator = S.t ^ D.c * Y.specialization D.u :=
  Y.toPadicInt_eq (by simpa using S.isSolution.mul_u)

theorem isUnit_specialization :
    IsUnit (Y.specialization D.u) ∧ IsUnit (Y.specialization D.u - 1) := by
  have M_eq : Y.prime.toPadicInt S.offset = S.t ^ D.c * (Y.specialization D.u - 1) := by
    simpa [mul_sub, eq_sub_iff_add_eq'] using Y.toPadicInt_numerator
  have units := Y.isUnit
  rw [map_mul, M_eq, Y.toPadicInt_numerator, IsUnit.mul_iff] at units
  exact units.symm.imp isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

theorem hasPolesAndNumerator (i : ℕ) :
    S.HasPolesAndNumerator S.solutionPoint (D.activeBlocks i)
      (D.activePoleWeight i) (0, D.u) where
  hasPoleOrderLE β mem := by
    rw [activePoleWeight, Set.indicator_of_mem (D.mem_activeBlocks.1 mem)]
    exact hasPoleOrderLE β.1.2
  τ_le := Set.indicator_le fun c _ ↦ div_le_one_of_le₀ (D.weight_mem_Icc c).2 zero_le
  first_mem := by simp [activeCoords]
  exists_numerator := by
    have e_pos : 0 < S.e := Nat.pos_of_mul_pos_left (S.three_mul_k_lt_Q.pos.trans_eq S.exponent_eq)
    have pole_eq : (S.e * D.c : ℕ) = S.Q * D.activePoleWeight i (0, D.u) := by
      rw [activePoleWeight_u, S.mul_eq_Q_mul_div]
    refine ⟨S.e * D.c, mul_pos e_pos D.c_pos, pole_eq, S.offset, ?_,
      S.eventually_exists_specializedSolution.mono ?_⟩
    · simpa only [pow_mul] using S.hasDominantDenominator
    · rintro _ ⟨Y, rfl⟩
      simpa [pow_mul] using Y.toPadicInt_numerator.symm

variable {i : ℕ} {γ γ' : ℝ}

local notation "𝕜" => ConstantField Y

abbrev poleLE (γ : ℝ) : JetSubmodule D.depth Y.prime.p :=
  normalizedWeightLE Y.prime.p 𝕜 _ D.weight γ

local notation "𝒪" => poleLE Y
local notation "q" => (PadicPoint.p (prime Y) : ℝ) ^ (n D - 1)

@[gcongr]
theorem poleLE_mono (le : γ ≤ γ') : 𝒪 γ ≤ 𝒪 γ' := weightLE_mono le

abbrev genericCoord : D.Coordinate → WittVector Y.prime.p (JetRing 𝕜 D.depth) :=
  genericWittPoint Y.prime.p 𝕜 D.depth

theorem isIsobaricBelow_genericCoord (c) :
    (Y.genericCoord c).IsIsobaricBelow 𝒪 D.n (D.weight c / q) :=
  isIsobaricBelow_genericWittPoint fun j ↦ X_mem_weightLE (σ := WittIndex D.depth) ⟨c, j⟩

abbrev evalFirstCopy (f : MvPolynomial ι (𝓞 F)) : WittVector Y.prime.p (JetRing 𝕜 D.depth) :=
  eval₂ (baseChange _ Y.prime.toWittVector) (fun l ↦ Y.genericCoord (0, l)) f

abbrev uBar : JetRing 𝕜 D.depth := firstCoordPow D.n (Y.genericCoord (0, D.u))

abbrev dBar : JetRing 𝕜 D.depth := firstCoordPow D.n (Y.evalFirstCopy D.den)

theorem padicEval_firstCoordPow_ne_zero {f : MvPolynomial ι (𝓞 F)}
    (unit : IsUnit (eval₂ Y.prime.toPadicInt Y.specialization f)) :
    padicEval 𝕜 _ Y.solutionPoint (firstCoordPow D.n (Y.evalFirstCopy f)) ≠ 0 := by
  let ψ := WittVector.constantCoeff.comp (ofPadicInt Y.prime.p 𝕜)
  have coeff_eq : padicEval 𝕜 _ Y.solutionPoint (WittVector.constantCoeff (Y.evalFirstCopy f)) =
      ψ (eval₂ Y.prime.toPadicInt Y.specialization f) := by
    rw [← AlgHom.coe_toRingHom, eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
    congr 1
    ·
      ext
      simp [ψ, PadicPoint.toWittVector]
    ·
      ext
      simp [ψ, genericWittPoint, padicEval, S.depth_pos]
  exact (map_pow ..).trans_ne (pow_ne_zero _ (coeff_eq.trans_ne (unit.map ψ).ne_zero))

theorem padicEval_dBar_ne_zero : padicEval 𝕜 _ Y.solutionPoint Y.dBar ≠ 0 :=
  Y.padicEval_firstCoordPow_ne_zero <| by
    simpa [Y.specializes _ (S.isSolution.aeval_relation _)] using Y.isUnit_specialization.2

theorem uBar_mem_orderGEAt : Y.uBar ∈ orderGEAt _ 0 {S.firstWittCoord (0, D.u)} 1 := by
  set v := S.firstWittCoord (0, D.u)
  have order : (Y.genericCoord v.1).coeff v.2 ∈ orderGEAt _ 0 {v}
      (normalizedWeight Y.prime.p v) := by
    simpa [coeff_genericWittPoint, mem_vanishingOrderGE, ← Pi.zero_def] using
      X_mem_weightGE (w := Set.indicator {v} (normalizedWeight Y.prime.p)) v
  exact pow_prime_pow_mem_of_mem_coordWeight v.2.2 order

theorem isIsobaricBelow_genericCoord_of_le (c) (le : D.k ≤ γ) :
    (Y.genericCoord c).IsIsobaricBelow 𝒪 D.n (γ / q) :=
  (Y.isIsobaricBelow_genericCoord c).mono (fun _ _ ↦ Y.poleLE_mono)
    (by grw [(D.weight_mem_Icc c).2, le])

theorem isIsobaricBelow_genericCoord_sq (c) : (Y.genericCoord c).IsIsobaricBelow 𝒪 D.n
    ((D.k ^ 2 : ℕ) / q) :=
  Y.isIsobaricBelow_genericCoord_of_le c (mod_cast Nat.le_self_pow two_ne_zero _)

theorem isIsobaricBelow_evalFirstCopy {f} (hf : f.totalDegree ≤ D.k) :
    (Y.evalFirstCopy f).IsIsobaricBelow 𝒪 D.n ((D.k ^ 2 : ℕ) / q) := by
  rw [sq, Nat.cast_mul, mul_div_assoc, ← nsmul_eq_mul]
  exact isIsobaricBelow_eval₂_of_totalDegree_le (fun _ _ ↦ Y.poleLE_mono) _ (by positivity)
    (fun l ↦ Y.isIsobaricBelow_genericCoord_of_le (0, l) le_rfl) hf

theorem isIsobaricBelow_den : (Y.evalFirstCopy D.den).IsIsobaricBelow 𝒪 D.n
    ((D.k ^ 2 : ℕ) / q) :=
  Y.isIsobaricBelow_evalFirstCopy <| (totalDegree_sub ..).trans <| max_le
    ((totalDegree_sub_C_le ..).trans ((totalDegree_X _).trans_le D.k_pos))
    (totalDegree_le_of_mem_smallPolysOver (S.isSolution.relation_mem _))

theorem uBar_mem_poleLE : Y.uBar ∈ 𝒪 D.c :=
  pow_prime_pow_mem_of_mem_coordWeight S.depth_pos
    (Y.isIsobaricBelow_genericCoord (0, D.u) 0 S.depth_pos)

abbrev wittGraph : D.Coordinate → MvPolynomial ι (WittVector Y.prime.p 𝕜) :=
  map Y.prime.toWittVector ∘ D.graph b

theorem ofPadicInt_graphPoint (z) :
    ofPadicInt _ 𝕜 ∘ D.graphPoint Y.prime b z =
      fun c ↦ (Y.wittGraph b c).eval (ofPadicInt _ 𝕜 ∘ z) :=
  funext fun c ↦ (eval₂_comp_left _ _ z (D.graph b c)).trans (eval_map ..).symm

abbrev activeWeight (i : ℕ) : D.Coordinate → ℝ :=
  baseWeight Y.prime.p D.depth ((D.activeCoords i).indicator 1)

theorem activeWeight_nonneg : 0 ≤ Y.activeWeight i :=
  baseWeight_nonneg (Set.indicator_nonneg (by simp))

def orderAlongGraph (i : ℕ) (r : ℝ) : JetSubmodule D.depth Y.prime.p :=
  ⨅ z : ι → WittVector Y.prime.p 𝕜, vanishingOrderGE (fun c ↦ (Y.wittGraph b c).eval z)
    (coordWeight Y.prime.p _ (Y.activeWeight i)) r

instance : SetLike.GradedMonoid (Y.orderAlongGraph b i) where
  one_mem := (Submodule.mem_iInf _).2 fun _ ↦ SetLike.one_mem_graded _
  mul_mem _ _ _ _ hP hQ := (Submodule.mem_iInf _).2 fun z ↦
    SetLike.mul_mem_graded ((Submodule.mem_iInf _).1 hP z) ((Submodule.mem_iInf _).1 hQ z)

theorem mem_orderAlongGraph_zero {b P} : P ∈ Y.orderAlongGraph b i 0 :=
  (Submodule.mem_iInf _).2 fun _ ↦ mem_vanishingOrderGE_zero fun v ↦
    nsmul_nonneg (Y.activeWeight_nonneg v.1) _

theorem pullback_mem_orderAlongGraph {e : ι → D.Coordinate} (active : ∀ l, e l ∈ D.activeCoords i)
    (copy : ∀ l, Y.wittGraph b (e l) = X l) {Q : JetRing 𝕜 fun _ ↦ D.n} {r}
    (hQ : Q ∈ weightGE 𝕜 (coordWeight Y.prime.p _ (Sum.elim 0 (Y.activeWeight i))) r) :
    let y := rename e ∘ Y.wittGraph b
    pullback _ _ (Sum.elim y (X - y)) Q ∈ Y.orderAlongGraph b i r := by
  refine (Submodule.mem_iInf _).2 fun z ↦ ?_
  set Ξ := Y.wittGraph b
  set t := Y.activeWeight i
  let expand := aeval (R := WittVector Y.prime.p 𝕜) fun c ↦ C ((Ξ c).eval z) + X c
  have error_eq (c) : expand (X c - rename e (Ξ c)) =
      X c - (aeval (fun l ↦ C (z l) + X (e l)) (Ξ c) - C ((Ξ c).eval z)) := by
    simp [expand, bind₁_rename, Function.comp_def, copy, sub_sub_eq_add_sub, add_comm]
  have le_copy (c l) : t c ≤ t (e l) := by
    by_cases c ∈ D.activeCoords i <;> simp [t, baseWeight, *]
  have close (c l) : C (z l) + X (e l) - C (z l) ∈ weightGE _ t (t c) := by
    simpa using weightGE_anti (le_copy c l) (X_mem_weightGE _)
  have error_mem (c) : expand (X c - rename e (Ξ c)) - C 0 ∈ weightGE _ t (t c) := by
    rw [error_eq, C_0, sub_zero]
    exact sub_mem (X_mem_weightGE c)
      (aeval_sub_C_eval_mem_weightGE Y.activeWeight_nonneg (close c) (Ξ c))
  refine pullback_mem_vanishingOrderGE (a := 0) ?_ (by simpa [vanishingOrderGE])
  rintro (c | c)
  · exact mem_weightGE_zero Y.activeWeight_nonneg _
  · exact error_mem c

abbrev graphError (l : ι) := Y.genericCoord (1, l) - Y.evalFirstCopy (D.graph b (1, l))

theorem evalFirstCopy_relation (l) :
    Y.evalFirstCopy (D.relation l) = Y.graphError false l - Y.graphError true l := by
  simp [graph]

theorem pow_mem_orderAlongGraph_inf (l) {j : ℕ} (hj : j < D.n) :
    (Y.graphError b l).coeff j ^ Y.prime.p ^ (D.n - 1 - j) ∈
      Y.orderAlongGraph b 0 1 ⊓ 𝒪 (D.k ^ 2 : ℕ) := by
  let e (l : ι) : D.Coordinate := (0, l)
  have error_eq : Y.graphError b l =
      valueAt (genericWittPoint _ 𝕜 _) (X (1, l) - rename e (Y.wittGraph b (1, l))) := by
    simp only [eval₂_sub, eval₂_X, eval₂_rename, Function.comp_apply,
      MvPolynomial.eval₂_map]
    rfl
  have order : (Y.graphError b l).coeff j ∈ Y.orderAlongGraph b 0 (Y.prime.p ^ j • (1 / q)) := by
    simpa [error_eq, pullback, coordWeight, baseWeight, activeCoords] using
      Y.pullback_mem_orderAlongGraph b (i := 0) (e := e) (by simp [e, activeCoords])
        (by simp [e, graph]) (X_mem_weightGE ⟨.inr (1, l), j, hj⟩)
  have pole : (Y.graphError b l).IsIsobaricBelow 𝒪 D.n
      ((D.k ^ 2 : ℕ) / q) :=
    (Y.isIsobaricBelow_genericCoord_sq _).sub (Y.isIsobaricBelow_evalFirstCopy (S.degree_le ..))
  exact ⟨pow_prime_pow_mem_of_mem_coordWeight hj order,
    pow_prime_pow_mem_of_mem_coordWeight hj (pole j hj)⟩

theorem mem_sup_orderAlongGraph (hi : i < D.s) (r : ℝ) {P} (hP : P ∈ 𝒪 γ) :
    P ∈ normalizedWeightLE Y.prime.p 𝕜 _ ((D.activeCoords i).indicator 1) r ⊓ 𝒪 γ ⊔
      Y.orderAlongGraph false (i + 1) r ⊓ 𝒪 γ := by
  let e (l) : D.Coordinate := (⟨i + 2, by omega⟩, l)
  let y := rename e ∘ Y.wittGraph false
  let Φ := Sum.elim y (X - y)
  let ω := baseWeight Y.prime.p D.depth D.weight
  have y_mem (w : D.Coordinate → ℝ) (c) : y c ∈ weightLE _ w (w (e c.2)) := by
    simpa [y, graph] using X_mem_weightLE _
  have Φ_pole : ∀ c, Φ c ∈ weightLE _ ω (Sum.elim ω ω c) :=
    Sum.rec (y_mem ω) fun c ↦ sub_mem (X_mem_weightLE c) (y_mem ω c)
  let χ := Y.activeWeight i
  let t := Y.activeWeight (i + 1)
  have y_degree (c) : y c ∈ weightLE _ χ 0 := by
    simpa [χ, e, baseWeight, activeCoords] using y_mem χ c
  have χ_le (c) : χ c ≤ t c := by
    simp only [χ, t, baseWeight]
    grw [D.activeCoords_subset]
    simp
  have Φ_degree : ∀ c, Φ c ∈ weightLE _ χ (Sum.elim 0 t c) := Sum.rec y_degree fun c ↦
    sub_mem (weightLE_mono (χ_le c) (X_mem_weightLE c))
      (weightLE_mono (Y.activeWeight_nonneg c) (y_degree c))
  let Q := pullback (p := Y.prime.p) (S := 𝕜) (fun _ ↦ D.n) _ (fun c ↦ X (Sum.inl c) + X (.inr c)) P
  have X_mem := X_mem_weightLE (R := WittVector Y.prime.p 𝕜) (w := Sum.elim ω ω)
  have Q_mem : Q ∈ weightLE 𝕜 (coordWeight Y.prime.p _ (Sum.elim ω ω)) γ :=
    pullback_mem_weightLE (fun c ↦ add_mem (X_mem (.inl c)) (X_mem (.inr c))) hP
  have P_eq : P = pullback _ _ Φ Q := by simp [Q, Φ, pullback_pullback, pullback_X_left]
  rw [P_eq, Q.as_sum, map_sum]
  refine sum_mem fun a ha ↦ ?_
  have pole : pullback _ _ Φ (monomial a (Q.coeff a)) ∈ 𝒪 γ := pullback_mem_weightLE Φ_pole
    (weightLE_mono (mem_weightLE.1 Q_mem a ha) (monomial_mem_weightLE ..))
  obtain low | high := le_total (a.weight (coordWeight Y.prime.p _ (Sum.elim 0 t))) r
  · exact Submodule.mem_sup_left
      ⟨pullback_mem_weightLE Φ_degree (weightLE_mono low (monomial_mem_weightLE ..)), pole⟩
  · exact Submodule.mem_sup_right ⟨Y.pullback_mem_orderAlongGraph _ (by simp [e, activeCoords])
      (by simp [e, graph]) (weightGE_anti high (monomial_mem_weightGE ..)), pole⟩

end SpecializedSolution

end WittVanishing.PolynomialSystem

import Gln.ForMathlib.Polynomial.Homogeneous.FormRing
import Gln.ForMathlib.Valuation.AbsoluteValue.ValuativeCriteria
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.SpecializedSolution
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet Valuation Filter NumberField Ideal
open AddMonoidAlgebra (single single_pow single_mul_single)
open scoped NNReal Pointwise

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittVanishing.PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] {D : PolynomialSystem F ι}

variable (D) in
abbrev generatorDegree : ℕ := 15 * D.formDegree + D.g * D.c

namespace SpecializedSolution

variable [Fintype ι] {R : Subring (𝓞 F)} {S : ScaledSolution D R}
  (Y : SpecializedSolution S) {i γ : ℕ}

local notation "𝕜" => ConstantField Y
local notation "𝒪" => poleLE Y
local notation "q" => (PadicPoint.p (prime Y) : ℝ) ^ (n D - 1)
local notation "β" => formDegree D

abbrev formRing := Subalgebra.rees fun γ : ℕ ↦ 𝒪 γ

instance : IsNoetherianRing Y.formRing :=
  isNoetherianRing_rees_weightLE (Nat.pos_of_neZero (Y.prime.p ^ (D.n - 1))) fun ⟨c, j⟩ ↦
    ⟨Y.prime.p ^ j.1 * D.denomExponent c.2,
      by simp [WittJet.coordWeight, baseWeight, weight, mul_div_assoc]⟩

variable (γ) in
def form {P} (hP : P ∈ 𝒪 γ) : Y.formRing := ⟨single γ P, Subalgebra.single_mem_rees hP⟩

theorem form_mem_forms {P} (hP : P ∈ 𝒪 γ) : Y.form γ hP ∈ Y.formRing.forms γ := ⟨P, rfl⟩

abbrev graphIdeal (b : Bool) (i : ℕ) : ℝ → Ideal Y.formRing :=
  Subalgebra.coeffIdeal (Y.orderAlongGraph b i) 0
    fun _ _ _ ↦ Y.mem_orderAlongGraph_zero

def evalAtSolution : AddMonoidAlgebra (JetRing 𝕜 D.depth) ℕ →ₐ[𝕜] 𝕜 :=
  AddMonoidAlgebra.liftNCAlgHom (padicEval 𝕜 D.depth Y.solutionPoint) 1 fun _ _ ↦ .all ..

@[simp] theorem evalAtSolution_single (P) :
    Y.evalAtSolution (single γ P) = padicEval 𝕜 D.depth Y.solutionPoint P := by
  simp [evalAtSolution]

theorem one_mem_poleLE : 1 ∈ 𝒪 γ := Y.poleLE_mono γ.cast_nonneg (SetLike.one_mem_graded _)

theorem dBar_mem_poleLE : Y.dBar ∈ 𝒪 (D.k ^ 2 : ℕ) :=
  pow_prime_pow_mem_of_mem_coordWeight S.depth_pos (Y.isIsobaricBelow_den 0 S.depth_pos)

abbrev infinityForm : Y.formRing := Y.form 1 Y.one_mem_poleLE

abbrev uBarForm : Y.formRing := Y.form D.c Y.uBar_mem_poleLE

abbrev denForm : Y.formRing :=
  Y.form (2 * D.k ^ 2) (Y.poleLE_mono (by norm_cast; omega) Y.dBar_mem_poleLE)

local notation "τ" => infinityForm Y
local notation "υ" => uBarForm Y ^ g D
local notation "δ" => denForm Y ^ (n D * k D)

theorem denForm_pow_mem_forms : δ ∈ Y.formRing.forms β :=
  SetLike.pow_mem_graded _ (Y.form_mem_forms _)

abbrev pointIdeal := Ideal.comap Y.evalAtSolution ⊥

abbrev JetLocalization : Type := Localization.AtPrime Y.pointIdeal

instance : CharP Y.JetLocalization Y.prime.p :=
  charP_of_injective_algebraMap (algebraMap 𝕜 _).injective _

def toLocalization : JetRing 𝕜 D.depth →ₐ[𝕜] Y.JetLocalization :=
  (IsScalarTower.toAlgHom ..).comp (AddMonoidAlgebra.singleZeroAlgHom (M := ℕ))

local notation "φ" => algebraMap (formRing Y) (JetLocalization Y)

theorem algebraMap_form {P} (hP : P ∈ 𝒪 γ) : φ (Y.form γ hP) = φ τ ^ γ * Y.toLocalization P := by
  have eq : single γ P = single 1 1 ^ γ * single 0 P := by
    simp [single_pow, single_mul_single]
  simpa only [map_mul, map_pow] using! congrArg (algebraMap _ Y.JetLocalization) eq

theorem isUnit_algebraMap {f} (ne : Y.evalAtSolution f ≠ 0) :
    IsUnit (algebraMap _ Y.JetLocalization f) :=
  IsLocalization.map_units (M := Y.pointIdeal.primeCompl) _ ⟨f, ne⟩

theorem isUnit_denForm : IsUnit (φ Y.denForm) :=
  Y.isUnit_algebraMap (f := Y.denForm) (by simpa [form] using Y.padicEval_dBar_ne_zero)

theorem isUnit_infinityForm : IsUnit (φ τ) := Y.isUnit_algebraMap (f := τ) (by simp [form])

abbrev wittToLocalization := WittVector.map (p := Y.prime.p) Y.toLocalization.toRingHom

local notation "φ𝒲" => wittToLocalization Y

def universalPoint : ι ⊕ Unit → WittVector Y.prime.p Y.JetLocalization
  | .inl l => φ𝒲 (Y.genericCoord (0, l))
  | .inr _ => Ring.inverse (φ𝒲 (Y.evalFirstCopy D.den))

theorem mul_universalPoint : φ𝒲 (Y.evalFirstCopy D.den) * Y.universalPoint (.inr ()) = 1 :=
  have unit : IsUnit (Y.toLocalization ((Y.evalFirstCopy D.den).coeff 0)) :=
    Y.isUnit_algebraMap (f := single 0 _)
      (by simpa [firstCoordPow_apply, NeZero.ne] using Y.padicEval_dBar_ne_zero)
  Ring.mul_inverse_cancel _ (WittVector.mkUnit unit.unit_spec.symm).isUnit

theorem firstCoordPow_map (x) :
    firstCoordPow D.n (φ𝒲 x) = Y.toLocalization (firstCoordPow D.n x) := by
  simp [firstCoordPow_apply]

theorem eval₂_universalPoint (f) :
    eval₂ (baseChange _ Y.prime.toWittVector) (Y.universalPoint ∘ .inl) f =
      φ𝒲 (Y.evalFirstCopy f) := by
  refine .trans ?_ (eval₂_comp_left ..).symm
  congr 1

theorem exists_form_eq_denForm_pow_mul {G} (hG : G ∈ valuesDegreeLE 𝕜 D.n γ Y.universalPoint) :
    ∃ f ∈ Y.formRing.forms (D.n * γ * (2 * D.k ^ 2)), φ f = φ (Y.denForm ^ (D.n * γ)) * G := by
  let 𝒜 (γ) := (𝒪 γ).map Y.toLocalization.toLinearMap
  have : SetLike.GradedMonoid 𝒜 := (gradedMonoid_weightLE _).map _
  have mono : Monotone 𝒜 := fun _ _ le ↦ Submodule.map_mono (Y.poleLE_mono le)
  let a := (D.k ^ 2 : ℕ) / q
  have map_mem {y : WittVector Y.prime.p _} (hy : y.IsIsobaricBelow 𝒪 D.n a) :
      (φ𝒲 y).IsIsobaricBelow 𝒜 D.n a := fun j hj ↦ ⟨_, hy j hj, rfl⟩
  let d := φ𝒲 (Y.evalFirstCopy D.den)
  have hd : d.IsIsobaricBelow 𝒜 D.n a := map_mem Y.isIsobaricBelow_den
  have point_mem : ∀ o, (d * Y.universalPoint o).IsIsobaricBelow 𝒜 D.n (a + a)
    | .inl l => hd.mul (map_mem (Y.isIsobaricBelow_genericCoord_sq (0, l)))
    | .inr _ => Y.mul_universalPoint ▸ .mono mono .one (by positivity)
  set w := γ * Y.prime.p ^ (D.n - 1)
  have cleared : (d.coeff 0 ^ D.n) ^ w * G ∈ 𝒜 (w * (D.n * (a + a))) :=
    pow_mul_mem_of_mem_valuesWeightLE S.depth_pos
      (hd.mono mono (le_add_of_nonneg_left (by positivity))) point_mem hG
  have power_eq : Y.toLocalization Y.dBar ^ (D.n * γ) = (d.coeff 0 ^ D.n) ^ w := by
    rw [← firstCoordPow_map, firstCoordPow_apply, ← pow_mul, ← pow_mul, mul_rotate']
  have pole_eq : w * (D.n * (a + a)) = (D.n * γ * (2 * D.k ^ 2) : ℕ) := by
    have p_pos : 0 < Y.prime.p := NeZero.pos _
    simp [w, a, field, one_add_one_eq_two]
  obtain ⟨P, hP, eq : Y.toLocalization P = _⟩ := pole_eq ▸ cleared
  refine ⟨Y.form _ hP, Y.form_mem_forms hP, ?_⟩
  rw [map_pow, algebraMap_form _ hP, algebraMap_form (P := Y.dBar), eq, ← power_eq]
  ring

def clearedIdeal : ℕ → Ideal Y.formRing :=
  Nat.rec (⨆ b, Y.graphIdeal b 0 1) fun _ V ↦ span {f ∈ Y.formRing.forms β |
    δ ^ 2 * υ * f ∈ (V ⊔ span {δ ^ 3 * τ}).integralClosure}

local notation "𝔳" => clearedIdeal Y

theorem monotone_mem_clearedIdeal {f} (hf : f ∈ Y.formRing.forms β) : Monotone (f ∈ 𝔳 ·) :=
  monotone_nat_of_le_succ fun _ mem ↦
    subset_span ⟨hf, le_integralClosure (mem_sup_left (mul_mem_left _ _ mem))⟩

theorem form_mem_clearedIdeal {b P} (hP : P ∈ 𝒪 β) (order : P ∈ Y.orderAlongGraph b 0 1) :
    Y.form β hP ∈ 𝔳 i :=
  Y.monotone_mem_clearedIdeal (Y.form_mem_forms _) i.zero_le <|
    Submodule.mem_iSup_of_mem b (Subalgebra.mem_coeffIdeal rfl (by simpa))

theorem infinityForm_pow_le_sup : span {τ} ^ (3 * β) ≤ span {υ} ⊔ span {δ} ⊔ 𝔳 i := by
  let ε (b) := firstCoordPow D.n (Y.graphError b D.u)
  have error_eq : ε false - ε true = Y.uBar - Y.dBar - 1 := by
    rw [← RingHom.map_sub, ← RingHom.map_sub, ← evalFirstCopy_relation]
    simp [evalFirstCopy, sub_sub]
  set e := 2 * D.k ^ 2 with e_eq
  have c_le : D.c ≤ e := by nlinarith [D.c_lt]
  have e_le : e ≤ β := by nlinarith [mul_pos S.depth_pos D.k_pos]
  let y := τ ^ (e - D.c) * Y.uBarForm + -Y.denForm
  have error (b) : ε b ∈ Y.orderAlongGraph b 0 1 ⊓ 𝒪 (D.k ^ 2 : ℕ) :=
    Y.pow_mem_orderAlongGraph_inf b D.u S.depth_pos
  have error_mem (b) := Y.form_mem_clearedIdeal (i := i)
    (Y.poleLE_mono (Nat.cast_le.2 (by omega)) (error b).2) (error b).1
  have mem : τ ^ β * (y - τ ^ e) ∈ 𝔳 i := by
    convert mul_mem_right (τ ^ e) _ (sub_mem (error_mem false) (error_mem true)) using 1
    simp [y, ← sub_eq_add_neg, Subtype.ext_iff, form, single_pow, single_mul_single, c_le, ← e_eq,
      ← AddMonoidAlgebra.single_sub, error_eq]
  let l := 2 * (D.n * D.k)
  have power : y ^ l ∈ span {υ} ⊔ span {δ} := add_pow_mem_of_pow_mem_of_le _
    (mem_sup_left (mem_span_singleton'.2 ⟨_, (mul_pow ..).symm⟩))
    (mem_sup_right (mem_span_singleton'.2 ⟨_, (neg_pow ..).symm⟩))
    (by lia [D.g_le, Nat.le_mul_of_pos_left D.k S.depth_pos])
  obtain ⟨z, eq⟩ := sub_dvd_pow_sub_pow y (τ ^ e) l
  have power_eq : τ ^ (3 * β) = τ ^ β * y ^ l - τ ^ β * (y - τ ^ e) * z := by
    rw [mul_assoc, ← eq]
    ring
  rw [span_singleton_pow, span_singleton_le_iff_mem, power_eq]
  exact Submodule.sub_mem_sup (mul_mem_left _ _ power) (mul_mem_right _ _ mem)

abbrev clearingFactor : Y.formRing := τ ^ (4 * (3 * β)) * (δ ^ 2 * υ)

theorem clearingFactor_mul_mem_forms {f} (hf : f ∈ Y.formRing.forms β) :
    Y.clearingFactor * f ∈ Y.formRing.forms D.generatorDegree := by
  have power {γ : ℕ} {P} (hP : P ∈ 𝒪 γ) (e : ℕ) := SetLike.pow_mem_graded e (Y.form_mem_forms hP)
  convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (power _ _) (SetLike.mul_mem_graded
    (SetLike.pow_mem_graded 2 Y.denForm_pow_mem_forms) (power _ _))) hf using 2
  simp only [smul_eq_mul]
  ring

local notation "𝔴[" i "]" => 𝔳 i ⊔ span {δ ^ 3 * τ}

theorem span_mul_clearedIdeal_le : span {δ ^ 2 * υ} * 𝔳 (i + 1) ≤ 𝔴[i].integralClosure := by
  rw [show 𝔳 (i + 1) = span _ from rfl, span_mul_span, Set.singleton_mul, span_le]
  exact Set.image_subset_iff.2 fun _ ↦ And.right

def reductionNumber : ℕ := (Finset.range D.s).sup fun i ↦ 𝔴[i].reductionNumber 𝔴[i].integralClosure

theorem exists_order_and_mem_ball {v : Valuation Y.JetLocalization ℝ≥0} [v.IsTrivialOn 𝕜]
    (integral : ∀ f, v (φ f) ≤ 1) {a} (unit : IsUnit (φ a)) :
    ∃ r ≥ 0, v (φ a) = Real.exp (-r * q) ∧
      ∀ {γ : ℕ} {f G}, φ f = φ a ^ γ * G → G ∈ v.ball 𝕜 (r * γ * q) := by
  have pos : (0 : ℝ) < v (φ a) := (unit.map v).ne_zero.pos
  have nonneg : 0 ≤ -Real.log (v (φ a)) := neg_nonneg.2 (Real.log_nonpos pos.le (integral a))
  let r := -Real.log (v (φ a)) / q
  have order : v (φ a) = Real.exp (-r * q) := by simp [r, neg_div, NeZero.ne, Real.exp_log pos]
  refine ⟨r, by positivity, order, fun {γ f G} eq ↦ ?_⟩
  have mem : φ a ^ γ * G ∈ v.ball 𝕜 0 := by simpa [mem_ball, ← eq] using integral f
  convert mem_ball_sub_log_of_mul_mem ((unit.pow γ).map v).ne_zero mem using 2
  simp [order, field]

theorem apply_mul_le_of_clearsPoles (w : BoundedValuation 𝕜 D.n Y.universalPoint)
    (integral : ∀ f, w.v (φ f) ≤ 1) {G}
    (clears : (D.atlas.chartFamily ()).ClearsPoles D.k Y.prime.toWittVector w G) :
    w.v (φ υ * G) ≤ w.v (φ τ) := by
  obtain ⟨t, t_nonneg, τ_eq, mem_ball⟩ := Y.exists_order_and_mem_ball integral Y.isUnit_infinityForm
  have coord_le (l) : w.v.WittSizeLE 𝕜 D.n (t * D.denomExponent l) (Y.universalPoint (.inl l)) :=
    wittSizeLE_iff_coeff_pow_mem_ball.2 fun j hj ↦ by
      have pole :=
        pow_prime_pow_mem_of_mem_coordWeight hj (Y.isIsobaricBelow_genericCoord (0, l) j hj)
      simpa only [map_pow] using! mem_ball (Y.algebraMap_form pole)
  let u := Y.toLocalization Y.uBar
  have bound : u ^ D.g * G ∈ w.v.ball 𝕜 (t * (D.g * D.c - 1) * q) := by
    simpa [u, universalPoint, ← firstCoordPow_map] using
      clears (f := ()) t t_nonneg (s := 0) le_rfl (by simpa using coord_le)
  have product_eq : φ υ * G = φ τ ^ (D.c * D.g) * (u ^ D.g * G) := by
    rw [map_pow, algebraMap_form _ Y.uBar_mem_poleLE]
    ring
  calc (w.v (φ υ * G) : ℝ) ≤ Real.exp ((D.c * D.g : ℕ) * (-t * q) + t * (D.g * D.c - 1) * q) :=
        product_eq ▸ mul_mem_ball (pow_mem_ball τ_eq.le _) bound
    _ = w.v (φ τ) := by
        push_cast [τ_eq]
        ring_nf

def tube (i : ℕ) : Set (BoundedValuation 𝕜 D.n Y.universalPoint) :=
  {g | ∀ f ∈ 𝔳 i, ∀ G, φ f = φ δ * G → G ∈ g.decayGE D.k}

theorem wittSizeLE_relation (c i g) (hg : g ∈ Y.tube i) : g.v.WittSizeLE 𝕜 D.n (-(D.k * g.h))
    (eval₂ (baseChange _ Y.prime.toWittVector) Y.universalPoint (rename .inl (D.relation c))) := by
  have error_le (b) : g.v.WittSizeLE 𝕜 D.n (-(D.k * g.h)) (φ𝒲 (Y.graphError b c)) := by
    refine wittSizeLE_iff_coeff_pow_mem_ball.2 fun j hj ↦ ?_
    obtain ⟨order, pole⟩ := Y.pow_mem_orderAlongGraph_inf b c hj
    set P := (Y.graphError b c).coeff j ^ Y.prime.p ^ (D.n - 1 - j)
    have product : P * Y.dBar ^ (D.n * D.k) ∈ 𝒪 β := by
      refine Y.poleLE_mono ?_ (mul_mem_weightLE pole (SetLike.pow_mem_graded _ Y.dBar_mem_poleLE))
      rw [nsmul_eq_mul]
      exact mod_cast by nlinarith [mul_pos S.depth_pos D.k_pos]
    have mem : Y.form β product ∈ 𝔳 i := Y.form_mem_clearedIdeal _ <| by
      simpa using SetLike.mul_mem_graded order Y.mem_orderAlongGraph_zero
    have eq : φ (Y.form β product) = φ δ * Y.toLocalization P := by
      rw [algebraMap_form, map_pow φ, algebraMap_form (P := Y.dBar), map_mul, map_pow _ Y.dBar]
      ring
    have decay : Y.toLocalization P ∈ g.decayGE D.k := hg _ mem _ eq
    simpa only [P, map_pow] using! decay
  rw [eval₂_rename, eval₂_universalPoint, evalFirstCopy_relation, RingHom.map_sub]
  exact (error_le false).sub (error_le true)

theorem mem_clearedIdeal_succ {f G} (hf : f ∈ Y.formRing.forms β) (eq : φ f = φ δ * G)
    (clears : ∀ g ∈ Y.tube i, (D.atlas.chartFamily ()).ClearsPoles D.k Y.prime.toWittVector g G) :
    f ∈ 𝔳 (i + 1) := by
  refine subset_span
    ⟨hf, mem_integralClosure_of_forall_valuation Y.JetLocalization fun v integral ↦ ?_⟩
  have : v.IsTrivialOn 𝕜 := .of_le_one v fun c ↦ integral (algebraMap _ _ c)
  obtain ⟨r, r_nonneg, order, mem_ball⟩ := Y.exists_order_and_mem_ball integral Y.isUnit_denForm
  let h := r * D.n
  have point_le (o) : v.WittSizeLE 𝕜 D.n h (Y.universalPoint o) := by
    refine wittSizeLE_iff_coeff_pow_mem_ball.2 fun j hj ↦ ?_
    obtain ⟨f, -, eq⟩ := Y.exists_form_eq_denForm_pow_mul
      (coeff_pow_mem_valuesDegreeLE (isIsobaricBelow_valuesWeightLE _ _ _ o) hj)
    exact mem_ball (by simpa using eq)
  have δ_eq : v (φ δ) = Real.exp (-(D.k * h) * q) := by
    push_cast [map_pow, order, ← Real.exp_nat_mul, h]
    ring_nf
  let g : BoundedValuation 𝕜 D.n Y.universalPoint := ⟨v, h, by positivity, point_le⟩
  by_cases hg : g ∈ Y.tube i
  ·
    have le : v (φ υ * G) ≤ v (φ τ) := Y.apply_mul_le_of_clearsPoles g integral (clears g hg)
    use δ ^ 3 * τ, mem_sup_right (mem_span_singleton_self _)
    calc v (φ (δ ^ 2 * υ * f)) = v (φ (δ ^ 3)) * v (φ υ * G) := by
          simp only [map_mul, map_pow, eq]
          ring
      _ ≤ _ := by grw [le, map_mul, map_mul]
  ·
    obtain ⟨a, ha, G', a_eq, notMem⟩ : ∃ a ∈ 𝔳 i, ∃ G', φ a = φ δ * G' ∧ G' ∉ g.decayGE D.k := by
      simpa [tube] using hg
    have large : v (φ δ) < v G' := δ_eq.trans_lt (not_le.1 notMem)
    use a, mem_sup_left ha
    calc v (φ (δ ^ 2 * υ * f)) = v (φ δ) * v (φ δ) * v (φ (υ * f)) := by simp [sq, mul_assoc]
      _ ≤ v (φ a) := by grw [integral (υ * f), mul_one, a_eq, map_mul, ← large]

theorem hasVanishingChain_of_eval_eq_zero
    (zero : ∀ f ∈ Y.formRing.forms β, f ∈ 𝔳 D.s → Y.evalAtSolution f = 0) {N : ℕ}
    (hN : N < Y.prime.p) : D.HasVanishingChain N := by
  have unit (f : Y.pointIdeal.primeCompl) : IsUnit (Y.evalAtSolution f) :=
    Ne.isUnit f.2
  let π : Y.JetLocalization →ₐ[𝕜] 𝕜 := IsLocalization.liftAlgHom unit
  have π_eq (f) : π (φ f) = Y.evalAtSolution f := IsLocalization.lift_eq unit f.1
  have cleared (i G) (hG : G ∈ valuesDegreeLE 𝕜 D.n D.k Y.universalPoint) (clears : ∀ g ∈ Y.tube i,
      (D.atlas.chartFamily ()).ClearsPoles D.k Y.prime.toWittVector g G) :
      (∀ g ∈ Y.tube (i + 1), G ∈ g.decayGE D.k) ∧ (i < D.s → π G = 0) := by
    obtain ⟨f, hf, eq : φ f = φ δ * G⟩ := Y.exists_form_eq_denForm_pow_mul hG
    have mem : f ∈ 𝔳 (i + 1) := Y.mem_clearedIdeal_succ hf eq clears
    refine ⟨fun g hg ↦ hg f mem G eq, fun lt ↦ ?_⟩
    have vanish : π (φ δ * G) = 0 := by
      rw [← eq, π_eq, zero f hf (Y.monotone_mem_clearedIdeal hf lt mem)]
    simpa [(Y.isUnit_denForm.map π).ne_zero] using vanish
  have isPoint : D.atlas.IsPoint (baseChange _ Y.prime.toWittVector) Y.universalPoint := fun _ ↦
    (congrArg (· * _) (Y.eval₂_universalPoint _)).trans Y.mul_universalPoint
  let 𝒯 : D.atlas.VanishingChain D.n D.s D.k :=
    { p := Y.prime.p
      S := Y.JetLocalization
      σ := Y.prime.toWittVector
      x := Y.universalPoint
      isPoint
      T := Y.tube
      π
      cleared _ := cleared }
  exact ⟨𝒯, hN, Y.wittSizeLE_relation⟩

end SpecializedSolution

end WittVanishing.PolynomialSystem

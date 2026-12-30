import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.GaussGodementJacquetOperator

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (intAt muAt IsLocal pol placeNormNegPow ft zl yl truncatedLocalMatrixCharacter)
open GeneralLinearForms.Arcs.MatrixEulerProduct (localZetaIntegrand₂)
open RamanujanBound.Change (IsStep localAdditiveCharacter₂ SelfDual)
namespace Gauss
variable {r : ℕ} {v : Pl ℚ} {τ : Class r} {ι : Type}

theorem convolutionAt_apply (κ : AdicGeneralLinear v r → ℂ) (f : Fn r) (g : G ℚ r) : convolutionAt v κ f g = ∫ x, κ x * f (g * finitePlaceEmbedding v x) ∂muAt r v := Arcs.LocalHaarMeasure.int _

theorem cont_at {f : Fn r} (hf : Bc f) (g : G ℚ r) : Continuous fun x : AdicGeneralLinear v r => f (g * finitePlaceEmbedding v x) :=
  hf.cont.comp (continuous_const.mul RamanujanBound.Cusp.continuous_matrixAt)

theorem int_mul {κ : AdicGeneralLinear v r → ℂ} (hκ : Integrable κ (muAt r v)) {f : Fn r} (hf : Bc f) (g : G ℚ r) : Integrable (fun x => κ x * f (g * finitePlaceEmbedding v x)) (muAt r v) :=
  let ⟨_, hC⟩ := hf.bdd
  hκ.mul_bdd (cont_at hf g).aestronglyMeasurable (.of_forall fun _ => hC _)

theorem int_step {κ : AdicGeneralLinear v r → ℂ} (h : Step κ) : Integrable κ (muAt r v) := Arcs.CuspClassStability.step_integrable ⟨h.1, h.2⟩

theorem step_sum (s : Finset ι) (c : ι → ℂ) {κ : ι → AdicGeneralLinear v r → ℂ} (h : ∀ i, Step (κ i)) : Step fun x => ∑ i ∈ s, c i * κ i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨((h i).1.comp (c i * ·)).add ih.1, (h i).2.mul_left.add ih.2⟩

theorem convolutionAt_sum_kernel (s : Finset ι) (c : ι → ℂ) {κ : ι → AdicGeneralLinear v r → ℂ} (h : ∀ i, Step (κ i)) {f : Fn r} (hf : Bc f) :
    convolutionAt v (fun x => ∑ i ∈ s, c i * κ i x) f = ∑ i ∈ s, c i • convolutionAt v (κ i) f := by
  funext g
  simp only [convolutionAt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (int_mul (int_step (h i)) hf g).const_mul _

theorem convolutionAt_sum_smul (s : Finset ι) (c : ι → ℂ) {κ : AdicGeneralLinear v r → ℂ} (h : Step κ) {f : ι → Fn r} (hf : ∀ i, Bc (f i)) :
    convolutionAt v κ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • convolutionAt v κ (f i) := by
  funext g
  simp only [convolutionAt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (κ _), ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (int_mul (int_step h) (hf i) g).const_mul _

theorem convolutionAt_mul_jFin (κ : AdicGeneralLinear v r → ℂ) (f : Fn r) (g : G ℚ r) (y : AdicGeneralLinear v r) : convolutionAt v κ f (g * finitePlaceEmbedding v y) = convolutionAt v (fun x => κ (y⁻¹ * x)) f g := by
  rw [convolutionAt_apply, convolutionAt_apply, ← integral_mul_left_eq_self (fun x => κ (y⁻¹ * x) * f (g * finitePlaceEmbedding v x)) y]
  simp only [inv_mul_cancel_left, map_mul, mul_assoc]

theorem has_sum (A : CuspidalClassProperties τ) (s : Finset ι) (c : ι → ℂ) {f : ι → Fn r} (h : ∀ i, τ.Has (f i)) : τ.Has (∑ i ∈ s, c i • f i) :=
  let ⟨V, hV⟩ := A.sub
  (hV _).1 (V.sum_mem fun i _ => V.smul_mem _ ((hV _).2 (h i)))

theorem emb (H : HilbertSpaceProperties r) (A : CuspidalClassProperties τ) : ∃ e : Fn r → Lp ℂ 2 (slabMeasure r), (∀ f, τ.Has f → nrm f = ‖e f‖) ∧
    ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ) (f : ι → Fn r), (∀ i, τ.Has (f i)) → e (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • e (f i) := by
  obtain ⟨e, he⟩ := H.emb
  refine ⟨e, fun f h => (he 0 _ _ h.toFa h.toFa).2.2.2, fun ι s c f h => ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    have z := (has_sum A ∅ c h).toFa
    simpa using (he 1 _ _ z z).2.1
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (he _ _ _ (h i).toFa (has_sum A s c h).toFa).2.1, ih]

variable (v τ) in
def IsHeckeOperator₃ (T : Fn r → Fn r) : Prop := ∃ κ : AdicGeneralLinear v r → ℂ, Step κ ∧ ∀ φ, τ.Has φ → T φ = convolutionAt v κ φ

theorem IsHeckeOperator₃.has (A : CuspidalClassProperties τ) {T} (h : IsHeckeOperator₃ v τ T) {φ} (hφ : τ.Has φ) : τ.Has (T φ) :=
  let ⟨κ, s, e⟩ := h
  e φ hφ ▸ (A.keep φ hφ).2.2.2 v κ s

theorem IsHeckeOperator₃.sum (s : Finset ι) (c : ι → ℂ) {T : ι → Fn r → Fn r} (h : ∀ i, IsHeckeOperator₃ v τ (T i)) : IsHeckeOperator₃ v τ fun φ => ∑ i ∈ s, c i • T i φ := by
  choose κ st e using h
  exact ⟨_, step_sum s c st, fun φ hφ => by simp only [convolutionAt_sum_kernel s c st hφ.toBc, e _ φ hφ]⟩

theorem IsHeckeOperator₃.comp (L : St_local) (A : CuspidalClassProperties τ) {T T'} (h : IsHeckeOperator₃ v τ T) (h' : IsHeckeOperator₃ v τ T') : IsHeckeOperator₃ v τ fun φ => T (T' φ) := by
  obtain ⟨κ, s, e⟩ := h
  have k := @h'.has _ _ _ A
  obtain ⟨κ', s', e'⟩ := h'
  obtain ⟨m, hm⟩ := (L.step v r κ' s').1
  obtain ⟨μ, -, hμ⟩ := (L.step v r κ s).2 m
  have st (y : AdicGeneralLinear v r) : Step fun x => κ' (y⁻¹ * x) := ⟨s'.1.comp_continuous (continuous_const_mul _), s'.2.comp_homeomorph (.mulLeft y⁻¹)⟩
  refine ⟨_, step_sum μ.support μ st, fun φ hφ => ?_⟩
  simp only
  rw [e _ (k hφ), e' φ hφ, convolutionAt_sum_kernel _ _ st hφ.toBc]
  funext g
  have := hμ (fun x => convolutionAt v κ' φ (g * finitePlaceEmbedding v x)) (fun x hx y => by simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]; exact hm φ x hx _) 1
  simp only [one_mul, act, Finsupp.sum] at this
  refine this.trans ?_
  simp only [convolutionAt_mul_jFin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable (v τ) in
def IsHeckeOperatorPolynomial (Q : ℂ → Fn r → Fn r) : Prop := ∃ (N : ℕ) (T : ℕ → Fn r → Fn r), (∀ j, IsHeckeOperator₃ v τ (T j)) ∧ ∀ φ X, τ.Has φ → Q X φ = ∑ j ∈ Finset.range N, X ^ j • T j φ

theorem IsHeckeOperatorPolynomial.of {Q} (s : Finset ι) (d : ι → ℕ) (c : ι → ℂ) {T : ι → Fn r → Fn r} (h : ∀ i, IsHeckeOperator₃ v τ (T i))
    (e : ∀ φ X, τ.Has φ → Q X φ = ∑ i ∈ s, (X ^ d i * c i) • T i φ) : IsHeckeOperatorPolynomial v τ Q := by
  refine ⟨s.sup d + 1, fun j φ => ∑ i ∈ s with d i = j, c i • T i φ, fun j => .sum _ c h, fun φ X hφ => ?_⟩
  rw [e φ X hφ, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s.sup d + 1)) (g := d) fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, mul_smul]

theorem IsHeckeOperatorPolynomial.has (A : CuspidalClassProperties τ) {Q} (h : IsHeckeOperatorPolynomial v τ Q) (X) {φ} (hφ : τ.Has φ) : τ.Has (Q X φ) :=
  let ⟨_, _, k, e⟩ := h
  e φ X hφ ▸ has_sum A _ _ fun j => (k j).has A hφ

theorem IsHeckeOperatorPolynomial.sum (s : Finset ι) (c : ι → ℂ) {Q : ι → ℂ → Fn r → Fn r} (h : ∀ i, IsHeckeOperatorPolynomial v τ (Q i)) : IsHeckeOperatorPolynomial v τ fun X φ => ∑ i ∈ s, c i • Q i X φ := by
  choose N T k e using h
  refine .of (s.sigma fun i => Finset.range (N i)) (·.2) (c ·.1) (fun p => k p.1 p.2) fun φ X hφ => ?_
  simp only [Finset.sum_sigma, e _ φ X hφ, Finset.smul_sum, smul_smul, mul_comm]

theorem IsHeckeOperatorPolynomial.comp (L : St_local) (A : CuspidalClassProperties τ) {Q Q'} (h : IsHeckeOperatorPolynomial v τ Q) (h' : IsHeckeOperatorPolynomial v τ Q') : IsHeckeOperatorPolynomial v τ fun X φ => Q X (Q' X φ) := by
  obtain ⟨N, T, k, e⟩ := h
  have p := h'.has A
  obtain ⟨N', T', k', e'⟩ := h'
  refine .of (Finset.range N ×ˢ Finset.range N') (fun p => p.1 + p.2) 1 (fun p => (k p.1).comp L A (k' p.2)) fun φ X hφ => ?_
  rw [e _ X (p X hφ), Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨κ, s, l⟩ := k i
  have w j := (k' j).has A hφ
  rw [l _ (p X hφ), e' φ X hφ, convolutionAt_sum_smul _ _ s fun j => (w j).toBc]
  simp only [l _ (w _), Finset.smul_sum, smul_smul, pow_add, Pi.one_apply, mul_one]

variable {β : Multiset ℂ} {γ : ℂ → ℂ} {c : ℕ → ℂ} {b b' y : Fin r → v.adicCompletion ℚ} {i : ℕ} {s z : ℂ} {φ : Fn r}

def wv (b y : Fin r → v.adicCompletion ℚ) (x : AdicGeneralLinear v r) : ℂ := localAdditiveCharacter₂ 1 v (b ᵥ* x.val ⬝ᵥ y)
def R (c : ℕ → ℂ) (i : ℕ) (b y : Fin r → v.adicCompletion ℚ) (z : ℂ) : Fn r → Fn r := convolutionAt v fun x => kv v c i x * wv b y x * absPow₂ z x
def Z (a : ℂ) (b y : Fin r → v.adicCompletion ℚ) (z : ℂ) : Fn r → Fn r := convolutionAt v (localZetaIntegrand₂ (truncatedLocalMatrixCharacter v (rk b y)) a z)
def Y (β : Multiset ℂ) (a : ℂ) (b y : Fin r → v.adicCompletion ℚ) (X : ℂ) : Fn r → Fn r := yl β (truncatedLocalMatrixCharacter v (rk b y)) (a * X)

theorem localKernel_localMatrixCharacter_eq (a : ℂ) (x : AdicGeneralLinear v r) : localZetaIntegrand₂ (truncatedLocalMatrixCharacter v (rk b y)) a z x = if IsIntegralAt₂ x then a ^ (ordDet x).toNat * absPow₂ z x * wv b y x else 0 := by
  rw [localZetaIntegrand₂, localMatrixCharacter_rk_eq_ite, Grand.Jacquet.power_eq, Grand.Jacquet.detNorm_matrixAt, ite_mul, ite_mul, zero_mul, zero_mul]
  exact if_congr Iff.rfl (by rw [mul_assoc, mul_comm]; rfl) rfl

theorem isIntegralAt_mul {x y : AdicGeneralLinear v r} (hx : IsIntegralAt₂ x) (hy : IsIntegralAt₂ y) : IsIntegralAt₂ (x * y) := fun i j =>
  (norm_le_pi_norm (x.val i ᵥ* y.val) j).trans ((vecMul_le _ hy).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 (hx i)))

theorem mem_maximalCompact_iff_norm_det {x : AdicGeneralLinear v r} : x ∈ KO v r ↔ IsIntegralAt₂ x ∧ ‖x.val.det‖ = 1 := Arcs.LocalHaarMeasure.mem_K

theorem localKernel_one_eq (g : AdicGeneralLinear v r) : kv v c 1 g = if IsIntegralAt₂ g then c 0 ^ (ordDet g).toNat else 0 := by
  have m : MeasurableSet (KO v r : Set (AdicGeneralLinear v r)) := Arcs.FinitePlaceFourierBounds.meas_K
  have o : (muAt r v).real (KO v r) = 1 := congrArg ENNReal.toReal Arcs.LocalHaarMeasure.one
  rw [kv, Arcs.LocalHaarMeasure.int, ← integral_mul_left_eq_self _ g, ← one_smul ℝ (if IsIntegralAt₂ g then c 0 ^ (ordDet g).toNat else 0), ← o, ← integral_indicator_const _ m]
  congr 1
  funext x
  simp only [kv, _root_.mul_inv_rev, inv_mul_cancel_right, inv_mem_iff]
  by_cases h : x ∈ KO v r
  · rw [Set.indicator_of_mem h, ite_eq_left h, mul_one]
    refine if_congr ⟨fun H => by simpa using isIntegralAt_mul H (mem_maximalCompact_iff_norm_det.1 (inv_mem h)).1, fun H => isIntegralAt_mul H (mem_maximalCompact_iff_norm_det.1 h).1⟩ ?_ rfl
    rw [show ordDet (g * x) = ordDet g from Arcs.MatrixEulerProduct.ord_congr (Arcs.LocalHaarMeasure.det_ne _) (by
      rw [Units.val_mul, det_mul, norm_mul, (mem_maximalCompact_iff_norm_det.1 h).2, mul_one])]
  · rw [Set.indicator_of_notMem h, ite_eq_right h, mul_zero, ite_self]

theorem R_one : R c 1 b y z = Z (c 0) b y z := by
  rw [R, Z]
  congr 1
  funext x
  rw [localKernel_one_eq, localKernel_localMatrixCharacter_eq]
  split_ifs <;> ring

theorem R_succ (K : KvApi r v c i) (hc : ∀ l, ‖c l‖ = 1) (hz : r + 1 ≤ z.re) (hφ : Bc φ) (g : G ℚ r) : R c (i + 1) b y z φ g =
    ∫ x, if IsIntegralAt₂ x then c i ^ (ordDet x).toNat * absPow₂ z x * R c i (b ᵥ* x.val) y z φ (g * finitePlaceEmbedding v x) else 0 ∂muAt r v := by
  obtain ⟨C, hC⟩ := hφ.bdd
  have cw : Continuous (wv b y) := RamanujanBound.Change.continuous_localAdditiveCharacter₂.comp ((continuous_const.matrix_vecMul Units.continuous_val).dotProduct continuous_const)
  have := (K.int (fun l => (hc l).le) z hz).2 (fun x => wv b y x * φ (g * finitePlaceEmbedding v x)) (cw.mul (cont_at hφ g))
    ⟨C, fun x => by rw [norm_mul, wv, RamanujanBound.Change.waveAt_apply, RamanujanBound.Change.norm_additiveCharacter₄, one_mul]; exact hC _⟩
  rw [← Arcs.LocalHaarMeasure.int]
  simp only [R, convolutionAt, wv, vecMul_vecMul, Units.val_mul, map_mul, mul_assoc, mul_left_comm (localAdditiveCharacter₂ 1 v _)] at this ⊢
  exact this

theorem wv_congr_of_norm_sub_mul_le_one (sd : SelfDual (localAdditiveCharacter₂ (1 : ℚ) v)) (h : ‖b - b'‖ * ‖y‖ ≤ 1) {x : AdicGeneralLinear v r} (hx : IsIntegralAt₂ x) : wv b y x = wv b' y x := by
  have := (sd _).2 ((dot_le ((b - b') ᵥ* x.val) y).trans ((mul_le_mul_of_nonneg_right (vecMul_le _ hx) (norm_nonneg _)).trans h)) 1 (by simp)
  rw [wv, wv, ← one_mul (localAdditiveCharacter₂ 1 v (b' ᵥ* _ ⬝ᵥ _)), ← this, ← AddChar.map_add_eq_mul, one_mul, sub_vecMul, sub_dotProduct, sub_add_cancel]

theorem R_congr (sd : SelfDual (localAdditiveCharacter₂ (1 : ℚ) v)) (K : KvApi r v c i) (h : ‖b - b'‖ * ‖y‖ ≤ 1) : R c i b y z = R c i b' y z := by
  rw [R, R]
  congr 1
  funext x
  by_cases e : kv v c i x = 0
  · simp [e]
  · rw [wv_congr_of_norm_sub_mul_le_one sd h (K.supp x e)]

theorem re_le (hr : 1 ≤ r) (hs : r + 1 ≤ s.re) : r + 1 ≤ (s + (r - 1) / 2).re := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  simp; linarith

theorem Z_eq (hr : 1 ≤ r) (A : CuspidalClassProperties τ) (L : IsLocal v τ.al β γ) {a : ℂ} (ha : ‖a‖ = 1) (hφ : τ.Has φ) (hs : r + 1 ≤ s.re) :
    pol β (a * placeNormNegPow v s) • Z a b y (s + (r - 1) / 2) φ = Y β a b y (placeNormNegPow v s) φ := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have e := (Arcs.MatrixEulerProduct.local_step (s := s) hr L (Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter (rk b y)) ((A.arcs φ).1.1 hφ) ha.le
    (.inr fun x hx => by by_contra h; exact hx (ite_eq_right h)) (by linarith)).2
  rw [show Z a b y (s + (r - 1) / 2) φ = _ from (funext fun g => convolutionAt_apply _ _ g).trans e, smul_inv_smul₀ (Arcs.MatrixEulerProduct.pol_ne L.roots.2 ha.le (by linarith))]
  rfl

theorem isHeckeOperatorPolynomial_of_isLocal (hr : 1 ≤ r) (A : CuspidalClassProperties τ) (L : IsLocal v τ.al β γ) (a : ℂ) : IsHeckeOperatorPolynomial v τ (Y β a b y) := by
  obtain ⟨S, κ, st, e⟩ := exists_yl_eq_polynomial_sum hr L (rk b y)
  refine .of S Int.toNat (fun e => a ^ e.toNat) (T := fun e => convolutionAt v (κ e)) (fun e => ⟨κ e, ⟨(st e).1, (st e).2⟩, fun _ _ => rfl⟩) fun φ X hφ => funext fun g => ?_
  rw [Y, e φ _ g ((A.arcs φ).1.1 hφ)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow, mul_comm (a ^ _)]
  rfl

variable (v τ β) in
def Far (T : ℝ) (X : ℂ) (D : ℝ) : Prop := 0 ≤ D ∧ ∀ (a : ℂ) (b y : Fin r → v.adicCompletion ℚ) φ, ‖a‖ = 1 → ‖b‖ ≤ 1 → ‖y‖ ≤ T → τ.Has φ → nrm (Y β a b y X φ) ≤ D * nrm φ

theorem far (hr : 1 ≤ r) (sd : SelfDual (localAdditiveCharacter₂ (1 : ℚ) v)) (H : HilbertSpaceProperties r) (A : CuspidalClassProperties τ) (L : IsLocal v τ.al β γ) {T u : ℝ} (hT : 1 ≤ T) (hu : r + 2 ≤ u) {X X' : ℂ}
    (hX : ‖X‖ = q v ^ u) (hX' : ‖X'‖ = q v ^ u) : Far v τ β T X (Real.exp (3 * r) * ‖γ X'‖ * (2 ^ r * T ^ (u + 1 - (r + 1) / 2))) := by
  refine ⟨by positivity, fun a b y φ ha hb hy hφ => ?_⟩
  have r0 : (0 : ℝ) ≤ r := by positivity
  have n : ‖a * X‖ = (GaussianFoundations.Ideles.pnorm v : ℝ) ^ u := by rw [norm_mul, ha, one_mul]; exact hX
  have st := Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter (v := v) (rk b y)
  have i := ((integrable_detKernel_fourier hr st (by linarith) (far_norm n)).comp_inv).const_mul (γ (a * X))
  have := (H.op _ _ _ (H.opAt v _ i)).nrm_le φ hφ.toFa
  have e : Y β a b y X φ = convolutionAt v (fun x => γ (a * X) * dk (ft (truncatedLocalMatrixCharacter v (rk b y))) (GaussianFoundations.Ideles.pnorm v * (a * X))⁻¹ x⁻¹) φ := by
    rw [Y, L.equation _ φ _ st ((A.arcs φ).1.1 hφ) (far_le (by linarith) n), localZeta_neg_one_eq]
    funext g
    simp only [convolutionAt_apply, Pi.smul_apply, smul_eq_mul, Arcs.LocalHaarMeasure.int, mul_assoc, integral_const_mul]
    rfl
  rw [e]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  simp only [norm_mul (γ _), integral_const_mul]
  rw [integral_inv_eq_self fun x => ‖dk _ _ x‖]
  exact mul_le_mul (g_le L (by linarith) n hX') (mass_le sd hT hb hy (by linarith) (far_norm n)) (integral_nonneg fun _ => norm_nonneg _) (by positivity)

theorem chain (hr : 1 ≤ r) (Lo : St_local) (H : HilbertSpaceProperties r) (A : CuspidalClassProperties τ) (K : ∀ i, KvApi r v c i) (L : IsLocal v τ.al β γ) (hc : ∀ l, ‖c l‖ = 1)
    {t : v.adicCompletion ℚ} (ht : 1 ≤ ‖t‖) (hy : ‖y‖ ≤ ‖t‖) (i : ℕ) : ∀ b, ‖b‖ ≤ 1 → ∃ Q, IsHeckeOperatorPolynomial v τ Q ∧ ∀ φ, τ.Has φ →
      (∀ s : ℂ, r + 1 ≤ s.re → (∏ l ∈ Finset.range (i + 1), pol β (c l * placeNormNegPow v s)) • R c (i + 1) b y (s + (r - 1) / 2) φ = Q (placeNormNegPow v s) φ) ∧
      ∀ X D, Far v τ β ‖t‖ X D → nrm (Q X φ) ≤ D ^ (i + 1) * √(‖t‖ ^ r) ^ i * nrm φ := by
  have tp : 0 < ‖t‖ := by linarith
  induction i with
  | zero =>
    refine fun b hb => ⟨_, isHeckeOperatorPolynomial_of_isLocal (b := b) (y := y) hr A L (c 0), fun φ hφ => ⟨fun s hs => ?_, fun X D h => ?_⟩⟩
    · rw [zero_add, Finset.prod_range_one, R_one, Z_eq hr A L (hc 0) hφ hs]
    · simpa using h.2 _ b y φ (hc 0) hb hy hφ
  | succ i ih =>
    obtain ⟨Γ, _, p, w, le, sep, inv, orth⟩ := fourier r (localAdditiveCharacter₂ (1 : ℚ) v) (fun _ => RamanujanBound.Change.norm_additiveCharacter₄ _) (Lo.self v) (norm_pos_iff.1 tp)
    choose Q pk hQ using fun a => ih (p a) (le a)
    have pk' (a) := IsHeckeOperatorPolynomial.sum Finset.univ (w a) pk
    intro b hb
    have pk'' (a) := (isHeckeOperatorPolynomial_of_isLocal (b := b) (y := t • p a) hr A L (c (i + 1))).comp Lo A (pk' a)
    refine ⟨_, .sum Finset.univ 1 pk'', fun φ hφ => ⟨fun s hs => ?_, fun X D h => ?_⟩⟩
    · have hΦ (a) := (pk' a).has A (placeNormNegPow v s) hφ
      simp only [Pi.one_apply, one_smul, ← Z_eq hr A L (hc _) (hΦ _) hs]
      rw [← Finset.smul_sum, Finset.prod_range_succ, mul_comm, mul_smul]
      congr 1
      funext g
      have hz := re_le hr hs
      rw [Pi.smul_apply, smul_eq_mul, R_succ (K _) hc hz hφ.toBc, ← integral_const_mul, Finset.sum_apply]
      simp only [Z, convolutionAt_apply]
      rw [← integral_finsetSum _ fun a _ => int_mul (Arcs.MatrixEulerProduct.integrable_kloc (Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter _) (hc _).le (by linarith)) (hΦ a).toBc g]
      congr 1
      funext x
      simp only [localKernel_localMatrixCharacter_eq]
      split_ifs with hx
      · obtain ⟨b₀, h1, h2⟩ := inv _ ((vecMul_le b hx).trans hb)
        have := congrFun ((hQ b₀ φ hφ).1 s hs) (g * finitePlaceEmbedding v x)
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [R_congr (Lo.self v) (K _) ((mul_le_mul h1 hy (norm_nonneg _) (inv_pos.2 tp).le).trans_eq (inv_mul_cancel₀ tp.ne')), mul_left_comm, this]
        simp only [mul_assoc (_ * absPow₂ _ x), ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc, wv]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, h2]
        simp
      · simp
    · obtain ⟨e, e1, e2⟩ := emb H A
      have hΦ (a) := (pk' a).has A X hφ
      have hY (a) := (pk'' a).has A X hφ
      have n0 : 0 ≤ nrm φ := Real.sqrt_nonneg _
      have D0 := h.1
      have ps := parseval w orth (fun a => e (Q a X φ)) (by positivity) fun a => (e1 _ ((pk a).has A X hφ)).symm.trans_le ((hQ a φ hφ).2 X D h)
      have cd := card_reps ht le sep
      rw [e1 _ (has_sum A _ _ hY), e2 _ _ _ _ hY]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ a, D * ‖∑ b, w a b • e (Q b X φ)‖ := Finset.sum_le_sum fun a _ => by
            rw [Pi.one_apply, one_smul, ← e1 _ (hY a), ← e2 _ _ _ _ fun b => (pk b).has A X hφ, ← e1 _ (hΦ a)]
            exact h.2 _ _ _ _ (hc _) hb (by rw [norm_smul]; exact mul_le_of_le_one_right tp.le (le a)) (hΦ a)
        _ ≤ D * (√(‖t‖ ^ r) * (D ^ (i + 1) * √(‖t‖ ^ r) ^ i * nrm φ)) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (ps.trans (by gcongr)) D0
        _ = _ := by ring

theorem lastRow_eq_val_last₅ {F : Type} [CommRing F] (x : GL (Fin (r + 1)) F) : lastRow₄ x = x.val (Fin.last r) := by
  unfold lastRow₄ lastEntry
  exact (Finset.sum_eq_single (Fin.last r) (fun a _ h => ite_eq_right fun e => h (Fin.ext (by simpa using e))) (by simp)).trans (ite_eq_left (by simp))

theorem norm_residueCard_pow {A : ℕ} (hs : s.re = 1 / 2 - A) : ‖placeNormNegPow v s‖ = q v ^ ((A : ℝ) - 1 / 2) := by
  rw [Arcs.MatrixEulerProduct.norm_placeNormNegPow_eq_rpow, hs, neg_sub]; rfl

end Gauss
open Gauss

theorem s_tamagawaFormula (Lo : St_local) (Cl : St_class) (Kv : GodementJacquetKernelStatement) : TamagawaIdentity := by
  intro r hr v τ β γ c φ s L hc hφ sp hs
  have A := (Cl r hr).1 τ
  obtain ⟨S, m, h, -⟩ := (Lo.lvl r φ hφ.cont).1 hφ.lvl
  have sat := ((A.arcs φ).2 (S.erase v) hφ fun w hw => by
    by_cases e : w = v
    exacts [e ▸ sp, h w fun d => hw (Finset.mem_erase.2 ⟨e, d⟩)]).satake v (by simp)
  have w1 (x : AdicGeneralLinear v r) : wv 0 0 x = 1 := by simp [wv]
  have u (a : ℂ) (ha : ‖a‖ = 1) : pol β (a * placeNormNegPow v s) • Z (v := v) a 0 0 (s + (r - 1) / 2) φ = φ := by
    rw [Z_eq hr A L ha hφ hs, Y, show rk (0 : Fin r → v.adicCompletion ℚ) 0 = 0 by ext i j : 2; simp [rk]]
    exact L.unit φ _ _ ((A.arcs φ).1.1 hφ) sat
  have k (i : ℕ) : (∏ l ∈ Finset.range (i + 1), pol β (c l * placeNormNegPow v s)) • R (v := v) c (i + 1) 0 0 (s + (r - 1) / 2) φ = φ := by
    induction i with
    | zero => rw [zero_add, Finset.prod_range_one, R_one, u _ (hc 0)]
    | succ i ih =>
      rw [Finset.prod_range_succ, mul_comm, mul_smul]
      refine Eq.trans (congrArg (pol β (c (i + 1) * placeNormNegPow v s) • ·) (funext fun g => ?_)) (u _ (hc (i + 1)))
      rw [Pi.smul_apply, smul_eq_mul, R_succ (Kv r hr v c _) hc (re_le hr hs) hφ.toBc, ← integral_const_mul, Z, convolutionAt_apply]
      congr 1
      funext x
      rw [localKernel_localMatrixCharacter_eq]
      split_ifs
      · rw [zero_vecMul, w1, mul_one, mul_left_comm]
        exact congrArg _ (congrFun ih _)
      · simp
  simpa only [R, w1, mul_one] using k r

theorem s_gauss (Lo : St_local) (Hi : HilbertPeterssonConvolutionStatement) (Cl : St_class) (Kv : GodementJacquetKernelStatement) : St_gauss := by
  intro r hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine ⟨(Real.exp (3 * (n + 1 : ℕ)) * 2 ^ (n + 1)) ^ (n + 1 + 1), fun v τ β γ c y e L hc hy => ?_⟩
  have A := (Cl _ hr).1 τ
  have K := Kv _ hr v c
  obtain ⟨t, ht⟩ : ∃ t : v.adicCompletion ℚ, ‖t‖ = q v ^ e := exists_norm v e
  have t1 : 1 ≤ ‖t‖ := ht ▸ one_le_pow₀ (GaussianFoundations.Ideles.one_lt_pnorm' v).le
  let b : Fin (n + 1) → v.adicCompletion ℚ := Pi.single (Fin.last n) 1
  have eb (x : AdicGeneralLinear v (n + 1)) : b ᵥ* x.val = x.val (Fin.last n) := single_one_vecMul _ _
  have ew (x : AdicGeneralLinear v (n + 1)) : psi (RankinSelbergDefinitions.ev v (lastRow₄ x ⬝ᵥ y)) = wv b y x := by
    rw [Arcs.LocalZetaIntegralTheory.psi_eq, Arcs.FinitePlaceFourierBounds.psi_eq, wv, eb, lastRow_eq_val_last₅]
  obtain ⟨Q, ⟨N, T, hT, eQ⟩, hQ⟩ := Gauss.chain hr Lo (Hi _ hr) A K L hc t1 (ht ▸ hy) (n + 1) b (by simp [b, Pi.norm_single])
  choose κ st eκ using hT
  refine ⟨N, κ, st, fun φ hφ => ?_⟩
  simp only [ew, ← eκ _ φ hφ, ← eQ φ _ hφ]
  refine ⟨fun j hj k hk g => sub_eq_zero.1 (coef_zero (a := fun j => T j φ (g * finitePlaceEmbedding v k) - T j φ g) (infinite_qpow_image_halfPlane v ((n + 1 : ℕ) + 1)) ?_ j hj), (hQ φ hφ).1,
    fun a ha s s' hs hs' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    have e1 (g) := congrFun (((hQ φ hφ).1 s hs).trans (eQ φ _ hφ)) g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    simp only [mul_sub, Finset.sum_sub_distrib, ← e1]
    rw [sub_eq_zero]
    congr 1
    have nb : ‖b ᵥ* k.val - b‖ * ‖y‖ ≤ 1 := by
      have qp : 0 < q v ^ e := by linarith
      refine (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans ((le_div_iff₀ qp).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_))
      have := (le_div_iff₀ qp).2 (hk.2 (Fin.last n) l (by simp))
      rw [eb]
      simpa [b, one_apply, Pi.single_apply, eq_comm] using this
    conv_lhs => rw [← R_congr (Lo.self v) (K _) nb]
    rw [R, R, convolutionAt_mul_jFin]
    refine congrArg (convolutionAt v · φ g) (funext fun x => ?_)
    rw [((K _).inv _ (inv_mem hk.1)).2 x |>.1, wv, wv, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left, absPow₂, absPow₂, Units.val_mul, det_mul, norm_mul,
      (mem_maximalCompact_iff_norm_det.1 (inv_mem hk.1)).2, one_mul]
  · have a1 : ((n + 1 : ℕ) : ℝ) + 3 ≤ a := by exact_mod_cast ha
    refine ((hQ φ hφ).2 _ _ (far hr (Lo.self v) (Hi _ hr) A L t1 (by linarith) (norm_residueCard_pow hs) (norm_residueCard_pow (hs'.trans hs)))).trans_eq ?_
    have tp : 0 < ‖t‖ := by linarith
    rw [← ht, Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖t‖, ← Real.rpow_mul tp.le, ← Real.rpow_mul_natCast tp.le, mul_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast tp.le, show ((n + 1 : ℕ) + 1) * (a : ℝ) - (n + 1 : ℕ) / 2 =
        (a - 1 / 2 + 1 - ((n + 1 : ℕ) + 1) / 2) * (n + 1 + 1 : ℕ) + (n + 1 : ℕ) * (1 / 2) * (n + 1 : ℕ) by push_cast; ring, Real.rpow_add tp]
    ring

theorem s_low (Lo : St_local) (Cl : St_class) : St_low := by
  intro r hr v m a ha
  obtain ⟨uc, uo, ⟨U, hU⟩, -⟩ := Lo.grp v r m (princ v r m) (by simp)
  have a1 : (r : ℝ) + 3 ≤ a := by exact_mod_cast ha
  obtain ⟨c, c0, h⟩ := low hr uc uo (fun _ h => h.1) (hU ▸ U.one_mem) (u := a - 1 / 2) (by linarith)
  refine ⟨c, c0, fun τ β γ s L ⟨φ, h0, hφ, fx⟩ hs => h _ β γ _ φ L ((((Cl r hr).1 τ).arcs φ).1.1 hφ) h0 fx (norm_residueCard_pow hs)⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity

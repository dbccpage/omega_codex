module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Charts
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Cech.SerreVanishing
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Projective TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem aeval_mul_of_isHomogeneous {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def chartRatio (y : ι → K) (c a : ι) : chart B y c := ⟨y a / y c, div_mem_chart y a c⟩

theorem coe_aeval_chartRatio {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (chartRatio (B := B) y c) G : chart B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := chartRatio (B := B) y c) (chart B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← aeval_mul_of_isHomogeneous hG]
  congr 2
  funext a
  simp [chartRatio, div_eq_inv_mul]

def coneChartMap (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (chart B y c) :=
  aeval fun a => LaurentPolynomial.C (chartRatio y c a) * LaurentPolynomial.T 1

theorem coneChartMap_of_isHomogeneous {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    coneChartMap y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (chartRatio (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (chartRatio (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (chart B y c) (LaurentPolynomial (chart B y c))
        (chartRatio y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [coneChartMap, h, aeval_mul_of_isHomogeneous hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (chart B y c) (LaurentPolynomial (chart B y c)) (chartRatio y c a)) =
      algebraMap (chart B y c) (LaurentPolynomial (chart B y c)) ∘ chartRatio y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem coneChartMap_eq_zero {y : ι → K} (hg : IsGradedFamily B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : coneChartMap y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [coneChartMap_of_isHomogeneous c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (chartRatio (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [coe_aeval_chartRatio c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem eval₂_coneMap {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (chart B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (coneChartMap y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (chart B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (coneChartMap y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [coneChartMap, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coneChartMap,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [chartRatio, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def coneQuotientMap {y : ι → K} (hg : IsGradedFamily B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (chart B y c) :=
  Ideal.Quotient.liftₐ _ (coneChartMap y c) fun _ hG => coneChartMap_eq_zero hg c hG

theorem coneQuotientMap_mk {y : ι → K} (hg : IsGradedFamily B y) (c : ι) (G : MvPolynomial ι B) :
    coneQuotientMap hg c (Ideal.Quotient.mk _ G) = coneChartMap y c G := rfl

theorem coneQuotientMap_injective {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsGradedFamily B y) (c : ι) :
    Function.Injective (coneQuotientMap hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [coneQuotientMap_mk] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← eval₂_coneMap hy c, ha, map_zero]

theorem isLocalization_coneQuotientMap {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsGradedFamily B y) (c : ι) :
    letI := (coneQuotientMap hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (chart B y c)) := by
  let := (coneQuotientMap hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (chart B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change coneChartMap y c (X c) = _
    have h1 : chartRatio (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [coneChartMap, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := exists_mul_pow_mem_piece hy t.2
      obtain ⟨G, hG, hGt⟩ := mem_piece_iff.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = coneChartMap y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, coneChartMap_of_isHomogeneous c hG]
      have ht : aeval (chartRatio (B := B) y c) G = t := by
        apply Subtype.ext
        rw [coe_aeval_chartRatio c hG, hGt, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [coneQuotientMap_injective hy hg c hab]

theorem flat_away_of_smooth_chart {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsGradedFamily B y) (c : ι)
    (hs : Algebra.Smooth B (chart B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (coneQuotientMap hg c).toRingHom.toAlgebra
  have := isLocalization_coneQuotientMap hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (chart B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((coneQuotientMap hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (chart B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (chart B y c))).restrictScalars B).toLinearEquiv


theorem exists_forall_vanish (h : Cech.SerreVanishing) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsGradedFamily B y) (hs : ∀ c, Algebra.Smooth B (chart B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      Cech.Vanish (Cech.quotientVariable (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (Cech.quotientDegree (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => flat_away_of_smooth_chart hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev valueRange (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem piece_le_valueRange (y : ι → K) (m : ℕ) : piece B y m ≤ valueRange (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := mem_piece_iff.1 hs
  exact ⟨G, rfl⟩

theorem aeval_mem_smul_piece {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • piece B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (mem_piece_iff.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem exists_coeff_mem_of_mem_smul {y : ι → K} (I : Ideal B) {v : K}
    (hv : v ∈ I • valueRange (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on hv (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', hH', rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (hH' d), map_add _ _ _⟩

theorem mem_smul_piece_of_isHomogeneous {y : ι → K} (hg : IsGradedFamily B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (hv : aeval y G ∈ I • valueRange (B := B) y) :
    aeval y G ∈ I • piece B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := exists_coeff_mem_of_mem_smul I hv
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine aeval_mem_smul_piece I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem mul_mem_smul_piece {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ piece B y n)
    (hw : w ∈ I • piece B y m) : s * w ∈ I • piece B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (mul_mem_piece hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem div_mem_smul_chart {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • piece B y n) (c : ι) :
    w / y c ^ n ∈ I • (chart B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (div_pow_mem_chart hu c)
  · rw [add_div]
    exact add_mem hx hz

section ClassTensor

variable (y : ι → K) (I : Ideal B)

def classTensor : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem classTensor_apply (G : MvPolynomial ι B) :
    classTensor y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem quotientVariable_classTensor (c : ι) (G : MvPolynomial ι B) :
    Cech.quotientVariable _ _ c (classTensor y I G) = classTensor y I (X c * G) := by
  simp [Cech.quotientVariable, classTensor_apply]

theorem pow_quotientVariable_classTensor (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (Cech.quotientVariable _ _ c ^ k) (classTensor y I G) = classTensor y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, quotientVariable_classTensor, ih, pow_succ, mul_assoc]

theorem list_prod_quotientVariable_classTensor (l : List ι) (G : MvPolynomial ι B) :
    (l.map (Cech.quotientVariable _ _)).prod (classTensor y I G) = classTensor y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, quotientVariable_classTensor,
      List.map_cons, List.prod_cons, mul_assoc]

theorem opProd_classTensor [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    Cech.opProd (Cech.quotientVariable _ _) J (classTensor y I G) =
      classTensor y I ((∏ j ∈ J, X j) * G) := by
  have hJ : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [Cech.opProd, list_prod_quotientVariable_classTensor, hJ]

theorem opProd_pow_classTensor [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (Cech.opProd (Cech.quotientVariable _ _) J ^ k) (classTensor y I G) =
      classTensor y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, opProd_classTensor, ih, pow_succ, mul_assoc]

theorem classTensor_eq_zero_iff (G : MvPolynomial ι B) :
    classTensor y I G = 0 ↔ aeval y G ∈ I • valueRange (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (classTensor y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, classTensor_apply, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = valueRange (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem classTensor_mem_quotientDegree {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    classTensor y I G ∈ Cech.quotientDegree _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem exists_classTensor_of_mem_quotientDegree {m : ℕ} {z : _}
    (hz : z ∈ Cech.quotientDegree (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ classTensor y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, hGx⟩ := hx
    obtain ⟨G', hG', hGz⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, hGx, hGz, map_add]⟩

end ClassTensor

theorem chartInjective_of_vanish [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : IsGradedFamily B y) (I : Ideal B) {m : ℕ}
    (h : Cech.Vanish (Cech.quotientVariable (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (Cech.quotientDegree (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : ChartInjective B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := mem_piece_iff.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => classTensor y I G)
    (fun J _ => by simpa using classTensor_mem_quotientDegree y I hG) fun J hJ => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJ
      obtain ⟨N, hN⟩ := exists_mul_pow_mem_smul_piece hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [Cech.koszul, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [opProd_pow_classTensor, classTensor_eq_zero_iff, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (piece_le_valueRange y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [Cech.koszul, Finset.sum_empty] at h0
  rw [opProd_pow_classTensor, Finset.prod_empty, one_pow, one_mul, classTensor_eq_zero_iff] at h0
  exact mem_smul_piece_of_isHomogeneous hg I hG h0

theorem exists_pow_mul_sub_mem_smul {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (hcompat : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (chart B y c ⊔ chart B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • valueRange (B := B) y := by
  obtain ⟨N₁, h₁⟩ := exists_pow_mul_mem_smul_chart hy I (hcompat a a')
  obtain ⟨N₂, h₂⟩ := exists_mul_pow_mem_smul_piece hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (mul_mem_smul_piece I (pow_mem_piece y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (piece_le_valueRange y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem koszul_pair [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = classTensor y I (G a)) {a a' : ι} (hlt : a < a') :
    Cech.koszul (Cech.quotientVariable _ _) N z {a, a'} = classTensor y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [Cech.koszul, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, pow_quotientVariable_classTensor,
    pow_quotientVariable_classTensor, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem chartSurjective_of_vanish [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : IsGradedFamily B y) (I : Ideal B) {m : ℕ}
    (h : Cech.Vanish (Cech.quotientVariable (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (Cech.quotientDegree (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : ChartSurjective B y I m := by
  classical
  intro t ht hcompat
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ piece B y (m + N) := by
    choose N hN using fun c => exists_mul_pow_mem_piece hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG hGy using fun c => mem_piece_iff.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then classTensor y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = classTensor y I (G a) := fun a => by simp [z]
  have hpair : ∀ a a', a < a' → ∃ N', (Cech.opProd (Cech.quotientVariable _ _) {a, a'} ^ N')
      (Cech.koszul (Cech.quotientVariable _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := exists_pow_mul_sub_mem_smul (N := N) hy I hcompat a a'
    refine ⟨N', ?_⟩
    rw [koszul_pair I hz hlt, opProd_pow_classTensor, classTensor_eq_zero_iff]
    simpa [Finset.prod_pair hlt.ne, hGy] using hN'
  obtain ⟨N', b', hb'deg, hb'⟩ := h N z (fun J hJ => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hJ
      rw [hz, one_mul]
      exact classTensor_mem_quotientDegree y I (hG a)) fun J hJ => by
    obtain ⟨a, a', hne, rfl⟩ := Finset.card_eq_two.1 hJ
    rcases hne.lt_or_gt with hlt | hlt
    · exact hpair a a' hlt
    · rw [Finset.pair_comm]
      exact hpair a' a hlt
  obtain ⟨G₀, hG₀, hG₀b⟩ := exists_classTensor_of_mem_quotientDegree y I
    (by simpa using hb'deg ∅ (by simp))
  refine ⟨aeval y G₀, mem_piece_iff.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, opProd_pow_classTensor, Cech.koszul, Finset.sum_singleton, Finset.erase_singleton, ← hG₀b,
    pow_quotientVariable_classTensor] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, classTensor_eq_zero_iff] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (div_mem_smul_chart I (mem_smul_piece_of_isHomogeneous hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, hGy]
  have := hy c
  field_simp
  ring

end AbcNumberFields.ThetaHeights

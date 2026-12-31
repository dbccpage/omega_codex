import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Eisenstein
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Translates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity

namespace Kobayashi.Eisenstein
open PowerSeries
open scoped Polynomial
variable {𝕜 : Type} [NormedField 𝕜]

variable (𝕜) in
def convergent : Subalgebra 𝕜 𝕜⟦X⟧ where
  carrier := {a | ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n => ‖coeff n a‖ * r ^ n}
  algebraMap_mem' c r _ := (summable_nat_add_iff 1).1 (by simp)
  add_mem' {a b} ha hb r hr := by
    have := hr.1
    refine ((ha r hr).add (hb r hr)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    grw [map_add, norm_add_le, add_mul]
  mul_mem' {a b} ha hb r hr := by
    have := hr.1
    refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (ha r hr).norm (hb r hr).norm).of_norm.of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    grw [coeff_mul, norm_sum_le, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, norm_mul, pow_add, mul_mul_mul_comm]

theorem convergesOnDisc_of_mem_adjoin {ι : Qbar →+* 𝕜} {a : Qbar} {Z : Set Qbar⟦X⟧}
    (h : ∀ n, ∀ z ∈ Z, ‖ι (coeff n (rescale a z))‖ ≤ 1) {w} (hw : w ∈ Algebra.adjoin Qbar Z) :
    ConvergesOnDisc (map ι (rescale a w)) := by
  suffices h : map ι (rescale a w) ∈ convergent 𝕜 from fun r hr => (h r hr).tendsto_atTop_zero
  induction hw using Algebra.adjoin_induction with
  | mem z hz =>
    exact fun r ⟨h₀, h₁⟩ => (summable_geometric_of_lt_one h₀.le h₁).of_nonneg_of_le (fun n => by positivity)
      fun n => mul_le_of_le_one_left (by positivity) (h n z hz)
  | algebraMap c => simpa [rescale_C] using (convergent 𝕜).algebraMap_mem (ι c)
  | add v w _ _ hv hw => simpa using add_mem hv hw
  | mul v w _ _ hv hw => simpa using mul_mem hv hw

theorem exists_mul_single_eq (y : LaurentSeries Qbar) : ∃ (p : Qbar⟦X⟧) (n : ℕ),
    y * HahnSeries.single (n : ℤ) (1 : Qbar) = (p : LaurentSeries Qbar) := by
  obtain ⟨⟨p, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (X : Qbar⟦X⟧)) y
  exact ⟨p, n, by simpa using h⟩

theorem exists_rescale (ι : Qbar →+* 𝕜) {a : Qbar} (ha : a ≠ 0) : ∃ L : LaurentSeries Qbar →+* LaurentSeries 𝕜,
    (∀ p : Qbar⟦X⟧, L p = (map ι (rescale a p) : 𝕜⟦X⟧)) ∧
      (∀ n : ℕ, L (HahnSeries.single (n : ℤ) 1) = HahnSeries.single (n : ℤ) (ι a ^ n)) ∧
      ∀ y, (L y).coeff 0 = ι (y.coeff 0) := by
  have inj : Function.Injective ((HahnSeries.ofPowerSeries ℤ 𝕜).comp ((map ι).comp (rescale a))) := by
    rw [RingHom.coe_comp, RingHom.coe_comp]
    exact HahnSeries.ofPowerSeries_injective.comp ((map_injective ι ι.injective).comp (rescale_injective ha))
  obtain ⟨L, hL⟩ : ∃ L : LaurentSeries Qbar →+* LaurentSeries 𝕜, ∀ p : Qbar⟦X⟧, L p = (map ι (rescale a p) : 𝕜⟦X⟧) :=
    ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap (K := LaurentSeries Qbar) inj⟩
  have hX (n : ℕ) : L (HahnSeries.single (n : ℤ) 1) = HahnSeries.single (n : ℤ) (ι a ^ n) := by
    rw [← HahnSeries.ofPowerSeries_X_pow, hL]
    simp
  refine ⟨L, hL, hX, fun y => ?_⟩
  obtain ⟨p, n, h⟩ := exists_mul_single_eq y
  have h₁ := congrArg (fun y => (L y).coeff n) h
  have h₂ := congrArg (fun y : LaurentSeries Qbar => y.coeff n) h
  simp only [map_mul, hL, hX, HahnSeries.coeff_mul_single, sub_self, LaurentSeries.coeff_coe_powerSeries, mul_one] at h₁ h₂
  simpa [← h₂, mul_comm _ (ι a ^ n), ha] using h₁

section discs
variable {F : Type} [Field F] [Algebra Qbar F] [IsFunctionField Qbar F] (φ : Arc F (.id Qbar)) {t : F}
  (ht : Transcendental Qbar t) (hφ : φ.1 t = HahnSeries.single 1 1)
include ht hφ

theorem isAlgebraic_of_eq {f : F} {y : Qbar⟦X⟧} (h : φ.1 f = y) : IsAlgebraic Qbar[X] y := by
  have := IsFunctionField.finiteDimensional_adjoin ht
  obtain ⟨P, h0, hP⟩ := (IntermediateField.isAlgebraic_adjoin_iff (F := Qbar) (s := {t})).1
    (Algebra.IsAlgebraic.isAlgebraic f)
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (Polynomial.algEquivOfTranscendental Qbar t ht).toRingHom
    (AlgEquiv.surjective _) P
  refine ⟨P, by rintro rfl; simp at h0, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
  rw [map_zero, ← φ.1.map_zero, ← hP, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Polynomial.hom_eval₂, Polynomial.hom_eval₂, h]
  congr 1
  exact Polynomial.ringHom_ext (by simp [algebraMap_apply', φ.2]) (by simp [algebraMap_apply', hφ])

theorem exists_generators : ∃ Z : Finset Qbar⟦X⟧, IsRecursive Z ∧ ∀ f, ∃ a ∈ Algebra.adjoin Qbar (Z : Set Qbar⟦X⟧),
    ∃ b ∈ Algebra.adjoin Qbar (Z : Set Qbar⟦X⟧), b ≠ 0 ∧ φ.1 f * (b : Qbar⟦X⟧) = (a : Qbar⟦X⟧) := by
  have := ((isFunctionField_iff Qbar F).1 ‹_›).1
  obtain ⟨s, hs⟩ := IntermediateField.fg_top Qbar F
  choose y n h using fun f => exists_mul_single_eq (φ.1 f)
  obtain ⟨Z, hZ, hX, hy⟩ := exists_isRecursive fun f : s =>
    isAlgebraic_of_eq φ ht hφ (f := f * t ^ n f) (y := y f) (by simp [← h, hφ])
  refine ⟨Z, hZ, fun f => ?_⟩
  have hf : f ∈ IntermediateField.adjoin Qbar (s : Set F) := hs ▸ trivial
  induction hf using IntermediateField.adjoin_induction with
  | mem f hf => exact ⟨_, hy ⟨f, hf⟩, X ^ n f, pow_mem (Algebra.subset_adjoin hX) _, by simp [X_ne_zero], by simp [← h]⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp [φ.2]⟩
  | add f f' _ _ h h' =>
    obtain ⟨a, ha, b, hb, h0, h⟩ := h
    obtain ⟨a', ha', b', hb', h0', h'⟩ := h'
    exact ⟨_, add_mem (mul_mem ha hb') (mul_mem ha' hb), _, mul_mem hb hb', mul_ne_zero h0 h0',
      by simp only [map_add, map_mul, ← h, ← h']; ring⟩
  | mul f f' _ _ h h' =>
    obtain ⟨a, ha, b, hb, h0, h⟩ := h
    obtain ⟨a', ha', b', hb', h0', h'⟩ := h'
    exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero h0 h0', by simp only [map_mul, ← h, ← h']; ring⟩
  | inv f _ h =>
    rcases eq_or_ne f 0 with rfl | hf
    · rwa [inv_zero]
    obtain ⟨a, ha, b, hb, h0, h⟩ := h
    refine ⟨b, hb, a, ha, ?_, by simp [← h, hf]⟩
    rintro rfl
    exact h0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa [hf] using h))

omit ht hφ in
def HasDisc (ι : Qbar →+* 𝕜) (a : Qbar) : Prop := ∃ ψ : Arc F ι, ψ.IsDisc ∧
  ∀ m u x, (differential ι m u x ψ).coeff 0 = ι (a ^ m * (differential _ m u x φ).coeff 0)

theorem exists_hasDisc : (∃ a ≠ 0, ∀ ι : Qbar →+* ℂ, HasDisc φ ι a) ∧
    ∃ a ≠ 0, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), HasDisc φ ι a := by
  obtain ⟨Z, hZ, hF⟩ := exists_generators φ ht hφ
  have H {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) {a : Qbar} (ha : a ≠ 0)
      (h : ∀ n, ∀ z ∈ Z, ‖ι (coeff n (rescale a z))‖ ≤ 1) : HasDisc φ ι a := by
    obtain ⟨L, hL, hX, h0⟩ := exists_rescale ι ha
    refine ⟨⟨L.comp φ.1, fun c => by simpa [φ.2, rescale_C] using hL (C c)⟩, fun f => ?_, fun m u x => ?_⟩
    · obtain ⟨p, hp, q, hq, h0, e⟩ := hF f
      exact ⟨_, _, convergesOnDisc_of_mem_adjoin h hp, convergesOnDisc_of_mem_adjoin h hq,
        (map_ne_zero_iff _ (map_injective ι ι.injective)).2 ((map_ne_zero_iff _ (rescale_injective ha)).2 h0),
        by rw [← hL, ← hL, ← e, map_mul]; rfl⟩
    · rw [differential_eq ι m ht, differential_eq (.id Qbar) m ht]
      generalize u * _ = u'
      specialize hX 1
      rw [Nat.cast_one] at hX
      simp [differential, hφ, hX, h0, mul_comm]
  constructor
  · obtain ⟨a, ha, h⟩ := hZ.exists_norm_le
    exact ⟨a, ha, fun ι => H ι ha (h ι)⟩
  · obtain ⟨a, ha, h⟩ := hZ.exists_isIntegral
    exact ⟨a, ha, fun ℓ _ ι => H ι ha fun n z hz =>
      (Valuation.integer.integers (NormedField.valuation (K := ℂ_[ℓ]))).mem_of_integral
        ((h n z hz).map_of_comp_eq (Int.castRingHom _) ι (RingHom.ext_int _ _))⟩

end discs

variable {g : ℕ}

def boundedFunctions (C : Curve g) : Subalgebra Qbar (C.Frame → Qbar) where
  carrier := {f | ∃ (c : ℝ) (S : Finset ℕ), (∀ (ι : Qbar →+* ℂ) q, q.InUnitBall ι → ‖ι (f q)‖ ≤ c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]) q, q.InUnitBall ι → ‖ι (f q)‖ ≤ c ∧ (ℓ ∉ S → ‖ι (f q)‖ ≤ 1)}
  algebraMap_mem' a := let ⟨c, S, h, h'⟩ := exists_bound_at_places a; ⟨c, S, fun ι _ _ => h ι, fun ℓ _ ι _ _ => h' ℓ ι⟩
  add_mem' := by
    rintro f f' ⟨c, S, h, H⟩ ⟨c', S', h', H'⟩
    refine ⟨c + c', S ∪ S', ?_⟩
    simp only [Pi.add_apply, map_add, Finset.notMem_union]
    exact ⟨fun ι q hq => norm_add_le_of_le (h ι q hq) (h' ι q hq), fun ℓ _ ι q hq =>
      ⟨norm_add_le_of_le (H ℓ ι q hq).1 (H' ℓ ι q hq).1, fun hℓ =>
        (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((H ℓ ι q hq).2 hℓ.1) ((H' ℓ ι q hq).2 hℓ.2))⟩⟩
  mul_mem' := by
    rintro f f' ⟨c, S, h, H⟩ ⟨c', S', h', H'⟩
    refine ⟨c * c', S ∪ S', ?_⟩
    simp only [Pi.mul_apply, map_mul, Finset.notMem_union]
    exact ⟨fun ι q hq => norm_mul_le_of_le (h ι q hq) (h' ι q hq), fun ℓ _ ι q hq =>
      ⟨norm_mul_le_of_le (H ℓ ι q hq).1 (H' ℓ ι q hq).1, fun hℓ =>
        (norm_mul_le_of_le ((H ℓ ι q hq).2 hℓ.1) ((H' ℓ ι q hq).2 hℓ.2)).trans_eq (mul_one 1)⟩⟩

theorem value_mem_boundedFunctions {C : Curve g} (φ : Arc C.F (.id Qbar)) {t : C.F} (ht : Transcendental Qbar t)
    (hφ : φ.1 t = HahnSeries.single 1 1) (i) :
    (fun q : C.Frame => (differential _ 2 (q.u i) q.x φ).coeff 0) ∈ boundedFunctions C := by
  have H {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜} {a : Qbar} (ha : a ≠ 0) (h : HasDisc φ ι a) {q : C.Frame}
      (hq : q.InUnitBall ι) : ‖ι ((differential _ 2 (q.u i) q.x φ).coeff 0)‖ ≤ ‖ι (1 / a ^ 2)‖ := by
    obtain ⟨ψ, hψ, h⟩ := h
    rw [map_div₀, norm_div, le_div_iff₀' (by simp [ha])]
    simpa [h] using hq ψ hψ i
  obtain ⟨⟨a, ha, h⟩, b, hb, h'⟩ := exists_hasDisc φ ht hφ
  obtain ⟨c, -, hc, -⟩ := exists_bound_at_places (1 / a ^ 2)
  obtain ⟨c', S, -, hS⟩ := exists_bound_at_places (1 / b ^ 2)
  exact ⟨max c c', S, fun ι q hq => (H ha (h ι) hq).trans (le_max_of_le_left (hc ι)), fun ℓ _ ι q hq =>
    ⟨(H hb (h' ℓ ι) hq).trans (le_max_of_le_right (hS ℓ ι).1), fun hℓ => (H hb (h' ℓ ι) hq).trans ((hS ℓ ι).2 hℓ)⟩⟩

theorem entry_mem_boundedFunctions (hg : 2 ≤ g) {C : Curve g} (q : C.Frame) {M : C.Frame → Fin (3 * g - 3) → Qbar} {i}
    (hM : ∀ q' : C.Frame, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, M q' j • differential _ 2 (q.u j) q.x) (j) :
    (M · j) ∈ boundedFunctions C := by
  choose t ht using fun v : Place Qbar C.F => v.exists_ord_eq_one
  have tr (v : Place Qbar C.F) := v.transcendental_of_ord_ne_zero (f := t v) (ht v ▸ one_ne_zero)
  have (v : Place Qbar C.F) : ∃ φ : Arc C.F (.id Qbar), φ.1 (t v) = HahnSeries.single 1 1 ∧ ∀ f, (φ.1 f).order = v.ord f :=
    let ⟨φ, hφ, h⟩ := v.exists_expansion (ht v); ⟨⟨φ, hφ⟩, h⟩
  choose φ hφ ho using this
  have ind : LinearIndependent Qbar fun j v => (differential _ 2 (q.u j) q.x (φ v)).coeff 0 := by
    refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 q.linearIndependent c ?_
    by_contra h0
    obtain ⟨v, hv⟩ := ((Place.finite_ord_ne_zero Qbar (∑ j, c j • q.u j)).union
      (canonicalDivisor Qbar q.x).support.finite_toSet).exists_notMem
    replace hc : (differential _ 2 (∑ j, c j • q.u j) q.x (φ v)).coeff 0 = 0 := by
      simpa [differential_sum_smul] using congrFun hc v
    generalize ∑ j, c j • q.u j = u at h0 hv hc
    replace hv : v.ord u = 0 ∧ v.ord (Rigidity.derivative Qbar (t v) q.x) = 0 := by
      simpa [canonicalDivisor_apply q.x (ht v)] using hv
    have hd := pow_ne_zero 2 ((derivative_ne_zero_iff (tr v)).2 (q.transcendental hg))
    refine (map_ne_zero (φ v).1).2 (mul_ne_zero h0 hd) (HahnSeries.coeff_order_eq_zero.1 ?_)
    rw [differential_eq _ 2 (tr v), differential, hφ] at hc
    rw [ho, v.ord_mul h0 hd]
    simpa [hv] using hc
  have : ⊤ ≤ (boundedFunctions C).toSubmodule.comap (Fintype.linearCombination Qbar fun j => (M · j)) := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 ind, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    change _ ∈ boundedFunctions C
    convert value_mem_boundedFunctions (φ v) (tr v) (hφ v) i using 1
    ext q'
    rw [hM q']
    simp [Fintype.linearCombination_apply, flip, mul_comm]
  simpa using @this (Pi.single j 1) trivial

end Kobayashi.Eisenstein

open Kobayashi.Eisenstein in
theorem isBounded_evaluation {g : ℕ} (hg : 2 ≤ g) {P : ProfiniteGrp.{0}} (k : ℕ) (X : MarkedCurve g P) (q : X.Frame) :
    (evaluation k X q).IsBounded := by
  choose M _ hM using q.exists_matrix
  have H {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) {c : ℝ} (hc : 0 < c)
      (h : ∀ q', q'.InUnitBall ι → ‖ι ((M q').det ^ k)‖ ≤ c) : (evaluation k X q).NormLE ι c := fun f => by
    refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup _ X))
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun q' hq' => ?_
    rw [show evaluation k X q f = _ from hasWeight_of_mem_cuspForms f.2 X q q' _ (hM q'), map_mul, enorm_mul,
      ← ofReal_norm]
    gcongr
    exact h q' hq'
  obtain ⟨c, S, h, hS⟩ : (fun q' => (M q').det) ^ k ∈ boundedFunctions X.toCurve := by
    let N : Matrix _ _ (boundedFunctions X.toCurve) := .of fun i j => ⟨_, entry_mem_boundedFunctions hg q (hM · i) j⟩
    refine pow_mem ?_ k
    convert N.det.2 with q'
    exact (((Pi.evalAlgHom Qbar _ q').comp (Subalgebra.val _)).map_det N).symm
  exact isBounded_iff.2 ⟨max c 1, S, fun ι => H ι (by positivity) fun q' hq' => le_max_of_le_left (h ι q' hq'),
    fun ℓ _ ι => ⟨H ι (by positivity) fun q' hq' => le_max_of_le_left (hS ℓ ι q' hq').1,
      fun hℓ => H ι one_pos fun q' hq' => (hS ℓ ι q' hq').2 hℓ⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli

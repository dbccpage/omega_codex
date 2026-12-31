import Gln.AnabelianGeometry.TeichmullerForms.Prym.ConstantExtension
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity IntermediateField WithZero Prym.ConstantExtension
open scoped TensorProduct

variable {k K F E : Type} [Field k] [Field K] [Field F] [Field E] [Algebra k F] [Algebra K E]

structure IsConstantExtension (σ : k →+* K) (ε : F →+* E) : Prop where
  map_const : ∀ c, ε (algebraMap k F c) = algebraMap K E (σ c)
  adjoin_eq : adjoin K (Set.range ε) = ⊤

variable {σ : k →+* K} {ε : F →+* E}

namespace IsConstantExtension

theorem of_surjective (hσ : ∀ c, ε (algebraMap k F c) = algebraMap K E (σ c)) (hε : Function.Surjective ε) :
    IsConstantExtension σ ε := ⟨hσ, top_unique fun f _ => subset_adjoin _ _ (hε f)⟩

theorem mem_subfield (h : IsConstantExtension σ ε) (L : Subfield E) (hK : ∀ c, algebraMap K E c ∈ L)
    (hF : ∀ f, ε f ∈ L) (f : E) : f ∈ L :=
  adjoin_le_subfield K _ (Set.range_subset_iff.2 hK) (Set.range_subset_iff.2 hF) (h.adjoin_eq.ge mem_top)

theorem exists_under (h : IsConstantExtension σ ε) {w : Place K E} {x : F} (hx : ε x ∉ w.ring) :
    ∃ v : Place k F, ∀ f, ε f ∈ w.ring ↔ f ∈ v.ring :=
  ⟨⟨w.ring.comap ε, fun e => hx (e.ge (ValuationSubring.mem_top x)),
    fun c => by simpa [h.map_const] using w.algebraMap_mem (σ c)⟩, fun _ => .rfl⟩

theorem exists_transcendental [IsFunctionField K E] (h : IsConstantExtension σ ε) : ∃ x, Transcendental K (ε x) :=
  let _ := ε.toAlgebra
  Prym.ConstantExtension.exists_transcendental (B := F) h.adjoin_eq

variable [IsAlgClosed k] [IsFunctionField k F]

private theorem exists_valuation_product [Algebra k K] [Algebra k E] [Algebra F E] [IsScalarTower k K E]
    [IsScalarTower k F E] (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Place k F) (y : F ⊗[k] K) :
    ∃ f : F, (f = 0 → y = 0) ∧ ∀ (w : Valuation E Γ) [w.IsTrivialOn K],
      v.valuation.IsEquiv (w.comap (algebraMap F E)) → w (product k K F E y) = w (algebraMap F E f) := by
  let c := Module.Basis.ofVectorSpace k K
  obtain ⟨f, rfl⟩ := TensorProduct.eq_repr_basis_right c y
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨0, by simp⟩
  obtain ⟨j, hj, max⟩ := f.support.exists_max_image (fun i => v.valuation (f i)) (by simpa)
  have h₀ : f j ≠ 0 := by simpa using hj
  choose! a ha using fun i hi => (v.existsUnique_value (f := f i / f j) <| v.valuation_le_one_iff.1 <|
    (map_div₀ ..).trans_le (div_le_one_of_le₀ (max i hi) zero_le)).exists
  refine ⟨f j, (absurd · h₀), fun w _ hw => ?_⟩
  have unit : w (algebraMap K E (∑ i ∈ f.support, a i • c i)) = 1 := Valuation.IsTrivialOn.eq_one _ fun h => by
    simpa [linearIndependent_iff'.1 c.linearIndependent _ a h j hj, h₀] using ha j hj
  have small : w (∑ i ∈ f.support, algebraMap F E (f i / f j - algebraMap k F (a i)) * algebraMap K E (c i)) < 1 :=
    w.map_sum_lt one_ne_zero fun i hi => by
      rw [map_mul, Valuation.IsTrivialOn.eq_one _ (c.ne_zero i), mul_one]
      exact hw.lt_one_iff_lt_one.1 (ha i hi)
  rw [← mul_one (w (algebraMap F E _)), ← (w.map_add_eq_of_lt_left (small.trans_eq unit.symm)).trans unit, ← map_mul,
    map_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finsupp.sum, map_sum]
  refine congrArg w (Finset.sum_congr rfl fun i _ => ?_)
  have := (map_ne_zero (algebraMap F E)).2 h₀
  simp only [product_tmul, Algebra.smul_def, map_mul, map_sub, map_div₀, ← IsScalarTower.algebraMap_apply]
  field_simp
  ring

variable [IsFunctionField K E] (h : IsConstantExtension σ ε)
include h

theorem exists_valuation_eq (v : Place k F) (f : E) : ∃ f₀, ∀ w : Place K E,
    (∀ a, ε a ∈ w.ring ↔ a ∈ v.ring) → w.valuation f = w.valuation (ε f₀) := by
  algebraize [σ, ε, (algebraMap K E).comp σ]
  have : IsScalarTower k F E := .of_algebraMap_eq fun c => (h.map_const c).symm
  obtain ⟨y, z, rfl⟩ := exists_eq_div k (B := F) h.adjoin_eq f
  choose a _ ha using exists_valuation_product (K := K) (E := E) ℤᵐ⁰ v
  refine ⟨a y / a z, fun w hw => ?_⟩
  have e : v.valuation.IsEquiv (w.valuation.comap ε) := Valuation.isEquiv_iff_val_le_one.2 <| by
    simp [Place.valuation_le_one_iff, hw]
  simp only [map_div₀, ha _ _ e, RingHom.algebraMap_toAlgebra]

theorem place_unique {v : Place k F} {w w' : Place K E} (hw : ∀ a, ε a ∈ w.ring ↔ a ∈ v.ring)
    (hw' : ∀ a, ε a ∈ w'.ring ↔ a ∈ v.ring) : w = w' := by
  ext f
  obtain ⟨a, ha⟩ := h.exists_valuation_eq v f
  rw [← w.valuation_le_one_iff, ← w'.valuation_le_one_iff, ha w hw, ha w' hw', w.valuation_le_one_iff,
    w'.valuation_le_one_iff, hw, hw']

theorem ord_eq {v : Place k F} {w : Place K E} (hw : ∀ a, ε a ∈ w.ring ↔ a ∈ v.ring) (f : F) :
    w.ord (ε f) = v.ord f := by
  have e : v.valuation.IsEquiv (w.valuation.comap ε) := Valuation.isEquiv_iff_val_le_one.2 <| by
    simp [Place.valuation_le_one_iff, hw]
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have key (f) : w.ord (ε f) = v.ord f * w.ord (ε t) := by
    obtain rfl | h₀ := eq_or_ne f 0
    · simp [Place.ord_zero]
    have : w.valuation (ε f) = w.valuation (ε (t ^ v.ord f)) := e.eq_iff.1 <| by
      rw [v.valuation_eq_exp h₀, v.valuation_eq_exp (zpow_ne_zero _ (v.ne_zero_of_ord_ne_zero (by simp [ht]))),
        v.ord_zpow, ht, mul_one]
    rw [Place.ord, this, ← Place.ord, map_zpow₀, w.ord_zpow]
  obtain ⟨u, hu⟩ := w.exists_ord_eq_one
  obtain ⟨a, ha⟩ := h.exists_valuation_eq v u
  rw [Place.ord, ha w hw, ← Place.ord, key] at hu
  rw [key, Int.eq_one_of_mul_eq_one_left (w.ord_nonneg_iff.2 ((hw t).2 (v.ord_nonneg_iff.1 (by simp [ht])))) hu, mul_one]

variable [IsAlgClosed K]

theorem exists_lift {L : Type} [Field L] (ψ : F →+* L) (τ : K →+* L) (hψ : ∀ c, ψ (algebraMap k F c) = τ (σ c))
    {x : F} (hx : ψ x ∉ Set.range τ) : ∃ φ : E →+* L, (∀ c, φ (algebraMap K E c) = τ c) ∧ ∀ f, φ (ε f) = ψ f := by
  algebraize [σ, ε, (algebraMap K E).comp σ, ψ, τ, τ.comp σ]
  have : IsScalarTower k F E := .of_algebraMap_eq fun c => (h.map_const c).symm
  have : IsScalarTower k F L := .of_algebraMap_eq fun c => (hψ c).symm
  have injective : Function.Injective (product k K F L) := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨w, hw⟩ := Place.exists_notMem (k := K) (transcendental_iff_notMem_range.2 hx)
    let v : Place k F := ⟨w.ring.comap ψ, fun e => hw (e.ge (ValuationSubring.mem_top x)),
      fun c => show ψ _ ∈ w.ring from hψ c ▸ w.algebraMap_mem (σ c)⟩
    have : w.ring.valuation.IsTrivialOn K := .of_le_one _ fun c => w.ring.valuation_le_one ⟨_, w.algebraMap_mem c⟩
    obtain ⟨f, h₀, hf⟩ := exists_valuation_product (E := L) w.ring.ValueGroup v y
    have := hf w.ring.valuation <| Valuation.isEquiv_iff_val_le_one.2 <|
      v.valuation_le_one_iff.trans (w.ring.valuation_le_one_iff _).symm
    exact h₀ (by simpa [hy] using this.symm)
  let _ := (product k K F E).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (F ⊗[k] K) E).2 (product_injective k h.exists_transcendental.choose_spec)
  have := IsFractionRing.of_field (F ⊗[k] K) E (exists_eq_div k h.adjoin_eq)
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* L, ∀ y, φ (product k K F E y) = product k K F L y :=
    ⟨_, IsFractionRing.lift_algebraMap (g := (product k K F L).toRingHom) injective⟩
  exact ⟨φ, fun c => by simpa [RingHom.algebraMap_toAlgebra] using hφ (1 ⊗ₜ c),
    fun f => by simpa [RingHom.algebraMap_toAlgebra] using hφ (f ⊗ₜ 1)⟩

variable [CharZero k] [CharZero K]

omit [IsAlgClosed k] [IsAlgClosed K] [IsFunctionField K E] [CharZero K] in
theorem derivation_apply (D : Derivation K E E) {x : F} (hx : Transcendental k x) (f : F) :
    D (ε f) = ε (derivative k x f) * D (ε x) :=
  derivation_map ε D (by simp [add_comm, mul_comm]) (by simp [h.map_const]) hx f

omit [IsAlgClosed k] [IsAlgClosed K] in
theorem transcendental {x : F} (hx : Transcendental k x) : Transcendental K (ε x) := fun hε => by
  obtain ⟨y, hy⟩ := h.exists_transcendental
  simpa [derivative_self hy, derivation_eq_zero_of_isAlgebraic _ hε] using h.derivation_apply (derivative K (ε y)) hx y

omit [IsAlgClosed k] [IsAlgClosed K] in
theorem derivative_eq {x : F} (hx : Transcendental k x) (f : F) : derivative K (ε x) (ε f) = ε (derivative k x f) := by
  rw [h.derivation_apply _ hx, derivative_self (h.transcendental hx), mul_one]

omit [IsAlgClosed K] in
theorem exists_over (v : Place k F) : ∃ w : Place K E, ∀ a, ε a ∈ w.ring ↔ a ∈ v.ring := by
  obtain ⟨x, hx, pole⟩ := exists_mem_sections_valuation_eq (D := .single v (2 * genus k F + 1))
    (by rw [Finsupp.degree_single]; omega) v
  obtain ⟨w, hw⟩ := Place.exists_notMem <| h.transcendental <| v.transcendental_of_ord_ne_zero (f := x) <| by
    rw [Place.ord, pole, log_exp, Finsupp.single_eq_same]
    omega
  obtain ⟨v', hv'⟩ := h.exists_under hw
  obtain rfl : v = v' := by_contra fun ne => hw <| (hv' x).2 <| v'.valuation_le_one_iff.1 <| by simpa [ne] using hx v'
  exact ⟨w, hv'⟩

omit [IsAlgClosed k] in
theorem canonicalDivisor_eq_zero {w : Place K E} (hw : ∀ f, ε f ∈ w.ring) {x : F} (hx : Transcendental k x) :
    canonicalDivisor K (ε x) w = 0 := by
  obtain ⟨t, ht⟩ := w.exists_ord_eq_one
  have h₁ : derivative K (ε x) t ∈ w.ring := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 (h.adjoin_eq.ge (mem_top (x := t)))
    have h₀ : b ≠ 0 := by rintro rfl; simp [w.ord_zero] at ht
    refine w.derivation_mem_of_mapsTo (A := Algebra.adjoin K (Set.range ε))
      (Algebra.adjoin_le (S := ⟨w.ring.toSubsemiring, w.algebraMap_mem⟩) (Set.range_subset_iff.2 hw))
      (fun f hf => ?_) ht hb h₀ (by simpa [h₀])
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact Algebra.subset_adjoin (hf.elim fun f hf => ⟨_, hf ▸ (h.derivative_eq hx f).symm⟩)
    | algebraMap c => simp
    | add f f' _ _ hf hf' => simpa using add_mem hf hf'
    | mul f f' mem mem' hf hf' => simpa using add_mem (mul_mem mem hf') (mul_mem mem' hf)
  have h₂ := w.derivative_mem ht (hw x)
  rw [eq_inv_of_mul_eq_one_left ((derivative_mul_derivative (h.transcendental hx) t t).trans
    (derivative_self (w.transcendental_of_ord_ne_zero (by simp [ht]))))] at h₁
  simp only [← w.ord_nonneg_iff, w.ord_inv, canonicalDivisor_apply _ ht] at h₁ h₂ ⊢
  omega

theorem genus_eq : genus K E = genus k F := by
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  choose ι hι using h.exists_over
  have : canonicalDivisor K (ε x) = (canonicalDivisor k x).mapDomain ι := by
    ext w
    by_cases hw : w ∈ Set.range ι
    · obtain ⟨v, rfl⟩ := hw
      obtain ⟨t, ht⟩ := v.exists_ord_eq_one
      rw [Finsupp.mapDomain_apply_of_injective (fun v v' e => by ext f; rw [← hι, e, hι]), canonicalDivisor_apply _ ht,
        canonicalDivisor_apply _ ((h.ord_eq (hι v) t).trans ht),
        h.derivative_eq (v.transcendental_of_ord_ne_zero (by simp [ht])), h.ord_eq (hι v)]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
      exact h.canonicalDivisor_eq_zero
        (fun f => by_contra fun hf => hw ((h.exists_under hf).imp fun v => h.place_unique (hι v))) hx
  have := congrArg Finsupp.degree this
  rw [Finsupp.degree_mapDomain, degree_canonicalDivisor hx, degree_canonicalDivisor (h.transcendental hx)] at this
  omega

omit [IsAlgClosed K] in
theorem exists_placeEquiv (hε : Function.Surjective ε) :
    ∃ e : Place k F ≃ Place K E, ∀ v f, (e v).ord (ε f) = v.ord f := by
  choose ι hι using h.exists_over
  refine ⟨.ofBijective ι ⟨fun v v' e => by ext f; rw [← hι, e, hι], fun w => ?_⟩, fun v => h.ord_eq (hι v)⟩
  obtain ⟨f, hf⟩ := hε.exists.1 (SetLike.exists_not_mem_of_ne_top w.ring w.ne_top rfl)
  exact (h.exists_under hf).imp fun v => h.place_unique (hι v)

end IsConstantExtension
end MainClauses.AnabelianReciprocity.Forms.Moduli

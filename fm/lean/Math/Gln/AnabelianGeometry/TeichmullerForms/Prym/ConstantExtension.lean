import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.ConstantExtension
open Rigidity IntermediateField TensorProduct
open IsScalarTower (toAlgHom algebraMap_apply)

variable (K : Type*) {L B F : Type*} [Field K] [Field L] [Field B] [Field F] [Algebra K L] [Algebra K B]
  [Algebra K F] [Algebra L F] [Algebra B F] [IsScalarTower K L F] [IsScalarTower K B F]

theorem ringHom_ext (h : adjoin L (Set.range (algebraMap B F)) = ⊤) {E : Type*} [Field E] {φ ψ : F →+* E}
    (hL : ∀ c, φ (algebraMap L F c) = ψ (algebraMap L F c))
    (hB : ∀ b, φ (algebraMap B F b) = ψ (algebraMap B F b)) : φ = ψ :=
  RingHom.eq_of_eqOn_of_field_closure_eq_top (congrArg toSubfield h) <| by
    rintro _ (⟨c, rfl⟩ | ⟨b, rfl⟩)
    exacts [hL c, hB b]

variable (L B F) in
def product : B ⊗[K] L →ₐ[B] F := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B F) (toAlgHom K L F)

@[simp] theorem product_tmul (b : B) (c : L) :
    product K L B F (b ⊗ₜ c) = algebraMap B F b * algebraMap L F c := rfl

theorem exists_eq_div (h : adjoin L (Set.range (algebraMap B F)) = ⊤) (f : F) :
    ∃ y z, f = product K L B F y / product K L B F z := by
  have le : Algebra.adjoin L (Set.range (algebraMap B F)) ≤
      ⟨(product K L B F).range.toSubsemiring, fun c => ⟨1 ⊗ₜ c, by simp⟩⟩ :=
    Algebra.adjoin_le (product K L B F).range.range_subset
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_adjoin_iff_div.1 (h.ge (mem_top (x := f)))
  obtain ⟨⟨y, rfl⟩, z, rfl⟩ := And.intro (le hy) (le hz)
  exact ⟨y, z, rfl⟩

variable [IsFunctionField K B] [IsFunctionField L F]

theorem exists_place_under {w : Place L F} {x : B} (hx : algebraMap B F x ∉ w.ring) :
    ∃ v : Place K B, v.valuation.IsEquiv (w.valuation.comap (algebraMap B F)) := by
  refine ⟨⟨w.ring.comap (algebraMap B F), fun h => hx (h.ge (ValuationSubring.mem_top x)), fun c => ?_⟩,
    Valuation.isEquiv_iff_val_le_one.2 <| (Place.valuation_le_one_iff _).trans w.valuation_le_one_iff.symm⟩
  simpa [← algebraMap_apply] using w.algebraMap_mem (algebraMap K L c)

theorem dvd_ord_algebraMap {n : ℤ} {b : B} (hb : ∀ v : Place K B, n ∣ v.ord b) (w : Place L F) :
    n ∣ w.ord (algebraMap B F b) := by
  by_cases! h : ∀ x, algebraMap B F x ∈ w.ring
  · simp only [← w.ord_nonneg_iff] at h
    simp [le_antisymm (by simpa using h b⁻¹) (h b)]
  obtain rfl | h₀ := eq_or_ne b 0
  · simp [w.ord_zero]
  obtain ⟨v, hv⟩ := exists_place_under K h.choose_spec
  obtain ⟨t, ht⟩ := v.valuation_surjective (.exp (-1))
  have : w.valuation (algebraMap B F b) = w.valuation (algebraMap B F (t ^ v.ord b)) := hv.eq_iff.1 <| by
    rw [map_zpow₀, ht, v.valuation_eq_exp h₀, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]
  rw [Place.ord, this, ← Place.ord, map_zpow₀, w.ord_zpow]
  exact (hb v).mul_right _

variable [IsAlgClosed K]

theorem linearIndependent {x : B} (hx : Transcendental L (algebraMap B F x)) {ι : Type*} {c : ι → L}
    (hc : LinearIndependent K c) : LinearIndependent B fun i => algebraMap L F (c i) := by
  obtain ⟨w, hw⟩ := Place.exists_notMem hx
  obtain ⟨v, hv⟩ := exists_place_under K hw
  refine linearIndependent_iff'.2 fun s f hf i hi => by_contra fun h₀ => ?_
  obtain ⟨j, hj, max⟩ := s.exists_max_image (fun i => v.valuation (f i)) ⟨i, hi⟩
  replace h₀ : f j ≠ 0 := fun h => h₀ (by simpa [h] using max i hi)
  choose! a ha using fun i hi => (v.existsUnique_value (f := f i / f j) <| v.valuation_le_one_iff.1 <|
    (map_div₀ ..).trans_le (div_le_one_of_le₀ (max i hi) zero_le)).exists
  have small : w.valuation (∑ i ∈ s, (f i / f j - algebraMap K B (a i)) • algebraMap L F (c i)) < 1 :=
    w.valuation.map_sum_lt one_ne_zero fun i hi => by
      rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one _ (hc.ne_zero i), mul_one]
      exact hv.lt_one_iff_lt_one.1 (ha i hi)
  simp only [sub_smul, Finset.sum_sub_distrib, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hf, smul_zero,
    zero_sub, Valuation.map_neg, algebraMap_smul, ← algebraMap.coe_smul, ← map_sum] at small
  have := linearIndependent_iff'.1 hc s a (by_contra fun h => small.ne (Valuation.IsTrivialOn.eq_one _ h)) j hj
  simpa [this, h₀] using ha j hj

theorem product_injective {x : B} (hx : Transcendental L (algebraMap B F x)) :
    Function.Injective (product K L B F) :=
  let e := Module.Basis.ofVectorSpace K L
  (product K L B F).toLinearMap.injective_of_linearIndependent (e.baseChange B).span_eq <| by
    simpa [Function.comp_def] using linearIndependent K hx e.linearIndependent

variable (h : adjoin L (Set.range (algebraMap B F)) = ⊤)
include h

theorem exists_transcendental : ∃ x : B, Transcendental L (algebraMap B F x) := by
  obtain ⟨y, hy, -⟩ := ‹IsFunctionField L F›
  refine not_forall.1 fun algebraic => hy (mem_algebraicClosure_iff.1 ?_)
  exact adjoin_le_iff.2 (Set.range_subset_iff.2 fun x => mem_algebraicClosure_iff.2 (algebraic x)) (h.ge mem_top)

include K in
theorem exists_eq_of_isIntegral {f : F} (hf : IsIntegral B f) : ∃ b, algebraMap B F b = f := by
  have := adjoin.finiteDimensional hf
  have := IsFunctionField.of_finite K B B⟮f⟯
  have := IsScalarTower.to₁₃₄ K B B⟮f⟯ F
  obtain ⟨x, hx⟩ := exists_transcendental h
  obtain ⟨y, z, hyz⟩ := exists_eq_div K h f
  by_cases hz : product K L B F z = 0
  · exact ⟨0, by simp [hyz, hz]⟩
  obtain ⟨ρ, hρ⟩ := Module.Projective.exists_dual_eq_one B (one_ne_zero (α := B⟮f⟯))
  let T (a : B⟮f⟯) := ((LinearMap.toSpanSingleton B _ a).restrictScalars K).rTensor L
  have image (a t) : product K L B⟮f⟯ F (T a t) = a * product K L B F t := by
    induction t with
    | tmul b c => simp [T, Algebra.smul_def, mul_assoc, mul_left_comm]
    | add t t' ht ht' => simp only [map_add, ht, ht', mul_add]
  have retract (a t) : (ρ.restrictScalars K).rTensor L (T a t) = ρ a • t := by
    induction t with
    | tmul b c => simp [T, smul_tmul', mul_comm]
    | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
  have : T 1 y = T (AdjoinSimple.gen B f) z := product_injective K (F := F) (x := algebraMap B B⟮f⟯ x) hx <| by
    simp [image, (eq_div_iff hz).1 hyz]
  refine ⟨ρ (AdjoinSimple.gen B f), .trans ?_ hyz.symm⟩
  rw [eq_div_iff hz, ← Algebra.smul_def, ← map_smul, ← retract, ← this, retract, hρ, one_smul]

theorem exists_ringEquiv {σ₀ : K ≃+* K} {σ : L ≃+* L} {e : B ≃+* B}
    (hσ : ∀ c, σ (algebraMap K L c) = algebraMap K L (σ₀ c))
    (he : ∀ c, e (algebraMap K B c) = algebraMap K B (σ₀ c)) :
    ∃ ε : F ≃+* F, (∀ c, ε (algebraMap L F c) = algebraMap L F (σ c)) ∧
      ∀ b, ε (algebraMap B F b) = algebraMap B F (e b) := by
  let θ : B ⊗[K] L ≃+* B ⊗[K] L := .ofRingHom
    (Algebra.TensorProduct.mapRingHom (σ₀ : K →+* K) (e : B →+* B) (σ : L →+* L) (RingHom.ext he) (RingHom.ext hσ))
    (Algebra.TensorProduct.mapRingHom (σ₀.symm : K →+* K) (e.symm : B →+* B) (σ.symm : L →+* L)
      (by ext; simp [e.symm_apply_eq, he]) (by ext; simp [σ.symm_apply_eq, hσ]))
    (by ext <;> simp) (by ext <;> simp)
  let _ := (product K L B F).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (B ⊗[K] L) F).2 <|
    product_injective K (exists_transcendental h).choose_spec
  have := IsFractionRing.of_field (B ⊗[K] L) F (exists_eq_div K h)
  obtain ⟨ε, hε⟩ : ∃ ε : F ≃+* F, ∀ t, ε (product K L B F t) = product K L B F (θ t) :=
    ⟨_, IsFractionRing.ringEquivOfRingEquiv_algebraMap θ⟩
  exact ⟨ε, fun c => by simpa [θ] using hε (1 ⊗ₜ c), fun b => by simpa [θ] using hε (b ⊗ₜ 1)⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.ConstantExtension

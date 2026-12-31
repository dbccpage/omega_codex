import Gln.ForMathlib.NumberTheory.RayClassFields.Ideals

open NumberField ClassFieldTheory AlgebraicNumberTheory

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

theorem norm_int_neg {a : 𝓞 K} {τ : K →+* ℝ} (hneg : τ a < 0)
    (hpos : ∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' a) : Algebra.norm ℤ a < 0 := by
  classical
  have ha : (a : K) ≠ 0 := fun h => by simp [h] at hneg
  obtain ⟨w₀, hw₀, rfl⟩ := exists_embedding_of_isReal_eq τ
  let g : InfinitePlace K → ℝ := fun w =>
    if h : w.IsReal then InfinitePlace.embedding_of_isReal h a else w a ^ 2
  have hg : ∀ w : InfinitePlace K,
      ∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w), φ a = (g w : ℂ) := by
    intro w
    have hw : ((w a : ℝ) : ℂ) ≠ 0 := by simpa using ha
    rw [prod_embeddings_above_place w _ ha]
    by_cases h : w.IsReal
    · simp only [g, h, if_true, dif_pos, InfinitePlace.mult, pow_one, zpow_one,
        InfinitePlace.embedding_of_isReal_apply]
      exact div_mul_cancel₀ _ hw
    · simp [g, h, InfinitePlace.mult]
  have h1 : ((Algebra.norm ℚ (a : K) : ℚ) : ℂ) = ((∏ w, g w : ℝ) : ℂ) := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K)
    rw [eq_ratCast] at this
    rw [this, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => φ a) _ (fun _ => rfl),
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun w _ => hg w
  have h2 : ∏ w, g w < 0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    refine mul_neg_of_neg_of_pos (by simpa [g, hw₀] using hneg) (Finset.prod_pos fun w hw => ?_)
    by_cases h : w.IsReal
    · simp only [g, h, dif_pos]
      exact hpos _ fun e => Finset.ne_of_mem_erase hw (eq_of_embedding_of_isReal_eq h hw₀ e)
    · simp only [g, h, dif_neg, not_false_eq_true]
      exact pow_pos (InfinitePlace.pos_iff.2 ha) 2
  have h3 : ((Algebra.norm ℚ (a : K) : ℚ) : ℝ) = ∏ w, g w := by exact_mod_cast h1
  rw [← h3, ← Algebra.coe_norm_int] at h2
  exact_mod_cast h2

private theorem artinMap_ne_one_of_norm_neg {N : Type} [Field N] [NumberField N] [Algebra K N]
    [IsAbelianGalois K N] {ζ : N} (hζ : IsPrimitiveRoot ζ 4) {a : 𝓞 K}
    (ha4 : a - 1 ∈ Ideal.span {((4 : ℕ) : 𝓞 K)}) (hneg : Algebra.norm ℤ a < 0) :
    artinMap N (principalIdeal (a : K)) ≠ 1 := by
  intro h1
  have ha : a ≠ 0 := fun h => by simp [h] at hneg
  have h := map_principalIdeal_eq_absNorm 4 ((hζ.autToPow K).comp (artinMap N)) (fun v hv => ?_) a ha ha4
  · rw [MonoidHom.comp_apply, h1, map_one, Ideal.absNorm_span_singleton, ← Int.cast_natCast,
      Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg, norm_intCast_eq_of_sub_mem_span 4 ha4] at h
    simp only [Units.val_one, map_one, Int.cast_one] at h
    exact absurd h (by decide)
  · have h1 := IsFrobeniusAbove.apply_of_pow_eq_one 4 v hv _
      (isFrobeniusAbove_frobeniusElement (L := N) v) _ hζ.pow_eq_one
    rw [← hζ.autToPow_spec K (frobeniusElement N v), pow_eq_pow_mod _ hζ.pow_eq_one] at h1
    have h1 := hζ.pow_inj (Nat.mod_lt _ (NeZero.pos 4)) (Nat.mod_lt _ (NeZero.pos 4))
      (h1.trans (pow_eq_pow_mod _ hζ.pow_eq_one))
    rw [MonoidHom.comp_apply, artinMap_ofPrime,
      ← ZMod.natCast_zmod_val (((hζ.autToPow K) (frobeniusElement N v) : (ZMod 4)ˣ) : ZMod 4)]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 h1

private theorem exists_norm_signs {E : Type} [Field E] [NumberField E] [Algebra K E] {m : Ideal (𝓞 K)}
    (hm : m ≠ ⊥) (ρ : E →+* ℝ) {τ : K →+* ℝ} (hρτ : ρ.comp (algebraMap K E) = τ) :
    ∃ (a : 𝓞 E) (b : 𝓞 K), a ≠ 0 ∧ a - 1 ∈ extendIdeal E m ∧ a - 1 ∈ Ideal.span {((4 : ℕ) : 𝓞 E)} ∧
      Algebra.norm ℤ a < 0 ∧ (b : K) = Algebra.norm K (a : E) ∧ b - 1 ∈ m ∧ τ b < 0 ∧
      ∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' b := by
  have h4 : Ideal.span {((4 : ℕ) : 𝓞 E)} ≠ ⊥ := by simp
  have h5 : extendIdeal E m * Ideal.span {((4 : ℕ) : 𝓞 E)} ≠ ⊥ :=
    mul_ne_zero (extendIdeal_ne_bot (L := E) m hm) h4
  obtain ⟨a, ha0, ha1, hneg, hpos⟩ := exists_sub_one_mem_neg_at h5 ρ
  have ha0' : (a : E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha0
  have ham : a - 1 ∈ extendIdeal E m := (Ideal.mul_le_inf ha1).1
  have hN := norm_int_neg hneg hpos
  obtain ⟨b, hb, hb1⟩ := exists_coe_eq_norm_and_sub_one_mem m hm a ham
  have hb0' : (b : K) ≠ 0 := by
    rw [hb]
    exact Algebra.norm_ne_zero_iff.2 ha0'
  have hb0 : b ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 hb0'
  have hbpos : ∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' b := fun τ' h => by
    rw [hb]
    exact map_norm_pos τ' _ ha0' fun φ hφ => hpos φ fun e => h (by rw [← hφ, e, hρτ])
  refine ⟨a, b, ha0, ham, (Ideal.mul_le_inf ha1).2, hN, hb, hb1, ?_, hbpos⟩
  refine lt_of_le_of_ne (not_lt.1 fun h => ?_) ((map_ne_zero τ).2 hb0')
  have h1 := norm_int_pos_of_isTotallyPositive b hb0 fun φ => by
    by_cases e : φ = τ
    · exact e ▸ h
    · exact hbpos φ e
  have h2 : ((Algebra.norm ℤ b : ℤ) : ℚ) = (Algebra.norm ℤ a : ℤ) := by
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, hb, Algebra.norm_norm]
  have h3 : Algebra.norm ℤ b = Algebra.norm ℤ a := by exact_mod_cast h2
  exact absurd (h3 ▸ h1) hN.not_gt

private theorem eq_of_ne_one_of_mul_self {G : Type*} [Group G] {c g : G} (hcc : c * c = 1)
    (hg : g ∈ Subgroup.zpowers c) (hne : g ≠ 1) : g = c := by
  obtain ⟨n, rfl⟩ := hg
  have h2 : ∀ k : ℤ, c ^ (2 * k) = 1 := fun k => by rw [zpow_mul, zpow_two, hcc, one_zpow]
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact absurd (h2 k) hne
  · change c ^ (2 * k + 1) = c
    rw [zpow_add, h2, one_mul, zpow_one]

private theorem exists_conj_of_tower {H E N : Type} [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E]
    [Algebra K N] [Algebra E N] [Algebra H N] [IsScalarTower K E N] [IsScalarTower K H N]
    [IsGalois E N] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hu : UnramifiedOutside H m) (τ : K →+* ℝ)
    (W : N →+* ℂ) (hW : ∀ x : K, W (algebraMap K N x) = (τ x : ℂ)) (c : Gal(N/E))
    (hc : ∀ x, W (c x) = starRingEnd ℂ (W x)) (hgen : ∀ g, g ∈ Subgroup.zpowers c)
    {ζ : N} (hζ : IsPrimitiveRoot ζ 4) :
    ∃ b : 𝓞 K, b - 1 ∈ m ∧ τ b < 0 ∧ (∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' b) ∧
      ∀ y : H, W (algebraMap H N (artinMap H (principalIdeal (b : K)) y)) =
        starRingEnd ℂ (W (algebraMap H N y)) := by
  have : IsCyclic Gal(N/E) := ⟨⟨c, hgen⟩⟩
  have : IsAbelianGalois E N := IsAbelianGalois.of_isCyclic E N
  have hreal : ComplexEmbedding.IsReal (W.comp (algebraMap E N)) :=
    ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      have := hc (algebraMap E N x)
      rw [c.commutes] at this
      exact this.symm)
  have hρτ : hreal.embedding.comp (algebraMap K E) = τ := RingHom.ext fun x => by
    apply Complex.ofReal_injective
    rw [RingHom.comp_apply, ComplexEmbedding.IsReal.coe_embedding_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply, hW]
  obtain ⟨a, b, ha0, ham, ha4, hN, hb, hb1, hbneg, hbpos⟩ := exists_norm_signs hm _ hρτ
  have ha0' : (a : E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha0
  have hcc : c * c = 1 := AlgEquiv.ext fun x => W.injective (by
    rw [AlgEquiv.mul_apply, hc, hc, Complex.conj_conj, AlgEquiv.one_apply])
  have hart : artinMap N (principalIdeal (a : E)) = c :=
    eq_of_ne_one_of_mul_self hcc (hgen _) (artinMap_ne_one_of_norm_neg hζ ha4 hN)
  have hco : principalIdeal (a : E) ∈ coprimeIdeals (extendIdeal E m) := by
    rw [← ofIdeal_span_singleton ha0, ofIdeal_mem_coprimeIdeals_iff (by simpa using ha0)]
    exact isCoprime_span_of_sub_one_mem ham
  refine ⟨b, hb1, hbneg, hbpos, fun y => ?_⟩
  rw [hb, ← idealNorm_principalIdeal _ ha0', algebraMap_artinMap_idealNorm m hu _ hco, hart, hc]

theorem exists_map_artinMap_eq_conj {H : Type} [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hu : UnramifiedOutside H m) (τ : K →+* ℝ)
    (w : H →+* ℂ) (hw : ∀ x : K, w (algebraMap K H x) = (τ x : ℂ)) :
    ∃ b : 𝓞 K, b - 1 ∈ m ∧ τ b < 0 ∧ (∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' b) ∧
      ∀ y : H, w (artinMap H (principalIdeal (b : K)) y) = starRingEnd ℂ (w y) := by
  obtain ⟨N, _, _, _, _, _, _, _, _⟩ := exists_isGalois_over (K := K) (L := H) (E := CyclotomicField 4 K)
  have hζ : IsPrimitiveRoot (algebraMap (CyclotomicField 4 K) N
      (IsCyclotomicExtension.zeta 4 K (CyclotomicField 4 K))) 4 :=
    (IsCyclotomicExtension.zeta_spec 4 K (CyclotomicField 4 K)).map_of_injective
      (algebraMap (CyclotomicField 4 K) N).injective
  have : Algebra.IsAlgebraic H N := Algebra.IsAlgebraic.tower_top (K := ℚ) H
  let W := ComplexEmbedding.lift N w
  have hWH : ∀ y, W (algebraMap H N y) = w y := ComplexEmbedding.lift_algebraMap_apply N w
  have hW : ∀ x : K, W (algebraMap K N x) = (τ x : ℂ) := fun x => by
    rw [IsScalarTower.algebraMap_apply K H N, hWH, hw]
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) W
    (ComplexEmbedding.conjugate W) (RingHom.ext fun x => by
      simp [hW])
  obtain ⟨c, hc, hgen⟩ := exists_generator_fixedField_zpowers σ.symm
  obtain ⟨b, hb1, hbneg, hbpos, hb⟩ := exists_conj_of_tower (H := H) hm hu τ W hW c
    (fun x => by
      have h1 : c x = σ.symm x := DFunLike.congr_fun hc x
      rw [h1]
      exact RingHom.congr_fun hσ x) hgen hζ
  exact ⟨b, hb1, hbneg, hbpos, fun y => by rw [← hWH, ← hWH, hb]⟩

end Science.RayClassFields

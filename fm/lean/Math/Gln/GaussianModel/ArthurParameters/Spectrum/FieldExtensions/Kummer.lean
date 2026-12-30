import Gln.GaussianModel.ArthurParameters.Spectrum.FieldExtensions.GaloisPrimes

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.GaloisExtensionPrimes
open NumberField IsDedekindDomain Module Polynomial
open scoped Pointwise
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] {l : ℕ} [Fact l.Prime]

theorem isAbelianGalois_kummer [IsCyclotomicExtension {l} E K] {ζ b : K} (z : IsPrimitiveRoot ζ l) (b0 : b ≠ 0)
    (eigen : ∀ τ : Gal(K/E), ∃ c, b ^ (z.autToPow E τ : ZMod l).val = τ b * c ^ l)
    (M : Type) [Field M] [NumberField M] [Algebra E M] [Algebra K M] [IsScalarTower E K M] [IsSplittingField K M (X ^ l - C b)] :
    IsAbelianGalois E M := by
  have := IsCyclotomicExtension.isAbelianGalois {l} E K
  have l0 := NeZero.ne l
  let i := algebraMap K M
  have z' : IsPrimitiveRoot (i ζ) l := z.map_of_injective i.injective
  have top : Algebra.adjoin E (Set.range i ∪ {β | β ^ l = i b}) = ⊤ := by
    refine Algebra.eq_top_iff.2 fun x => ?_
    have h : x ∈ Algebra.adjoin K ((X ^ l - C b).rootSet M) := by simp [IsSplittingField.adjoin_rootSet]
    induction h using Algebra.adjoin_induction with
    | mem x h => exact Algebra.subset_adjoin (.inr (by simpa [sub_eq_zero] using (mem_rootSet.1 h).2))
    | algebraMap x => exact Algebra.subset_adjoin (.inl ⟨x, rfl⟩)
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  have root (τ : Gal(K/E)) {β} (h : β ^ l = i b) : ∃ c, (β ^ (z.autToPow E τ : ZMod l).val * i c) ^ l = i (τ b) := by
    obtain ⟨c, e⟩ := eigen τ
    have : c ≠ 0 := by rintro rfl; simp [l0, b0] at e
    refine ⟨c⁻¹, ?_⟩
    rw [mul_pow, pow_right_comm, h, ← map_pow, e]
    simp [this]
  have : Normal E M := by
    refine normal_iff.2 fun x => ⟨.of_finite _ _, IntermediateField.splits_of_mem_adjoin E M (S := Set.range i ∪ {β | β ^ l = i b})
      (fun β h => ⟨.of_finite _ _, ?_⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _ (top ▸ trivial))⟩
    obtain ⟨x, rfl⟩ | (h : β ^ l = _) := h
    · rw [minpoly.algebraMap_eq i.injective, IsScalarTower.algebraMap_eq E K M, ← map_map]
      exact (Normal.splits inferInstance x).map _
    have m := minpoly.monic (IsIntegral.of_finite E b)
    refine Splits.of_dvd (g := ((minpoly E b).comp (X ^ l)).map (algebraMap E M)) ?_ ((m.comp (monic_X_pow l) (by simpa)).map _).ne_zero
      (Polynomial.map_dvd _ (minpoly.dvd _ _ (by simp [aeval_comp, h, i, aeval_algebraMap_apply])))
    rw [map_comp, IsScalarTower.algebraMap_eq E K M, ← map_map, (Normal.splits inferInstance b).eq_prod_roots_of_monic (m.map _),
      Polynomial.map_multiset_prod, multiset_prod_comp]
    refine Splits.multisetProd ?_
    simp only [Multiset.forall_mem_map_iff]
    intro r hr
    obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := r) (y := b) (.of_finite _ _) (by simpa using isRoot_of_mem_roots hr)
    obtain ⟨c, e⟩ := root τ h
    simpa using X_pow_sub_C_splits_of_isPrimitiveRoot z' e
  have : IsGalois E M := {}
  have ratio {x y : M} (y0 : y ^ l ≠ 0) (e : x ^ l = y ^ l) : ∃ j : ℕ, x = i ζ ^ j * y := by
    obtain ⟨j, -, h⟩ := z'.eq_pow_of_pow_eq_one (ξ := x / y) (by rw [div_pow, e, div_self y0])
    exact ⟨j, by rw [h, div_mul_cancel₀ _ (ne_zero_pow l0 y0)]⟩
  have := isCyclic_of_injective _ (z.autToPow_injective E)
  suffices IsMulCommutative Gal(M/E) from {}
  refine (AlgEquiv.restrictNormalHom (F := E) (K₁ := M) K).isMulCommutative_of_isCyclic_of_ker_le_center fun κ hκ =>
    Subgroup.mem_center_iff.2 fun σ => ?_
  have fix (x) : κ (i x) = i x := (κ.restrictNormal_commutes K x).symm.trans congr(i ($(MonoidHom.mem_ker.1 hκ) x))
  have res (x) : σ (i x) = i (σ.restrictNormal K x) := (σ.restrictNormal_commutes K x).symm
  refine AlgEquiv.ext (AlgHom.congr_fun (φ₁ := (σ * κ).toAlgHom) (φ₂ := (κ * σ).toAlgHom) (AlgHom.ext_of_adjoin_eq_top top ?_))
  rintro β (⟨x, rfl⟩ | (h : β ^ l = _))
  · simp [fix, res]
  obtain ⟨c, e⟩ := root (σ.restrictNormal K) h
  obtain ⟨j, hj⟩ := ratio (x := κ β) (y := β) (by simpa [h]) (by rw [← map_pow, h, fix])
  obtain ⟨k, hk⟩ := ratio (x := σ β) (e.trans_ne (by simpa)) (by rw [e, ← map_pow, h, res])
  change σ (κ β) = κ (σ β)
  simp only [hj, hk, map_mul, map_pow, fix, res, ← z.autToPow_spec E]
  ring

end ArthurParameters.GaloisExtensionPrimes

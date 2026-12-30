import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.FixedSpace

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Module Submodule

variable {k Y H : Type} [Field k] [AddCommGroup Y] [Module k Y] [AddCommGroup H] [Module k H]

theorem finrank_map_add_finrank_inf_ker (f : Y →ₗ[k] H) (A : Submodule k Y) [Module.Finite k A] :
    finrank k (A.map f) + finrank k ↥(A ⊓ LinearMap.ker f) = finrank k A := by
  rw [← (f.domRestrict A).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, ← map_comap_subtype, finrank_map_subtype_eq]

theorem finrank_map_add_le (f : Y →ₗ[k] H) {A B : Submodule k Y} [Module.Finite k A] (h : B ≤ A) :
    finrank k (A.map f) + finrank k B ≤ finrank k (B.map f) + finrank k A := by
  have := finiteDimensional_of_le h
  have := finrank_map_add_finrank_inf_ker f A
  have := finrank_map_add_finrank_inf_ker f B
  have := finrank_mono (inf_le_inf_right (LinearMap.ker f) h)
  omega

theorem eventually_lt_finrank_map [Finite k] {f : Y →ₗ[k] H} (hf : (Set.range f).Infinite) (b : ℕ) :
    ∀ᶠ S : Finset Y in .atTop, ∀ (A : Submodule k Y) [Finite A], (∀ y ∈ S, y ∈ A) →
      b < finrank k (A.map f) := by
  classical
  obtain ⟨T, hT, hcard⟩ := hf.exists_subset_card_eq (Nat.card k ^ (b + 1))
  choose y hy using fun t : T => hT t.2
  filter_upwards [Filter.eventually_ge_atTop (Finset.univ.image y)] with S hS A _ hA
  have : Finite (A.map f) := Module.finite_of_finite k
  have := Nat.card_le_card_of_injective
    (fun t : T => (⟨t, y t, hA _ (hS (Finset.mem_image_of_mem _ (Finset.mem_univ t))), hy t⟩ : A.map f))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  rw [Nat.card_eq_finsetCard, hcard, natCard_eq_pow_finrank (K := k) (V := A.map f)] at this
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 this

def inducedAlgebra (R : Subalgebra k (End k Y)) (χ : Y →ₗ[k] H) : Subalgebra k (End k H) where
  carrier := {f | ∃ r ∈ R, ∀ y, χ (r y) = f (χ y)}
  mul_mem' := fun ⟨r, hr, e⟩ ⟨r', hr', e'⟩ => ⟨r * r', mul_mem hr hr', by simp [e, e']⟩
  add_mem' := fun ⟨r, hr, e⟩ ⟨r', hr', e'⟩ => ⟨r + r', add_mem hr hr', by simp [e, e']⟩
  algebraMap_mem' c := ⟨_, R.algebraMap_mem c, by simp⟩

theorem exists_rankOne [Module.Finite k Y] (R : Subalgebra k (End k Y)) (χ : Y →ₗ[k] H)
    {F A : Submodule k H} [Module.Finite k F] {S : Finset H} {κ b B : ℕ} (hχ : ∀ y, χ y ∈ F)
    (hκ : finrank k (LinearMap.ker χ) ≤ κ) (hA : finrank k F ≤ finrank k A + b)
    (hB : S.card + b + κ + κ * κ ≤ B)
    (h : ∀ f : End k H, (∀ t ∈ S, f t = 0) → (∀ t, f t ∈ A) → f ∈ inducedAlgebra R χ) :
    ∃ Y₀ Y₁ : Submodule k Y, finrank k Y₀ ≤ B ∧ finrank k Y ≤ finrank k Y₁ + B ∧
      (Y₁ ≠ ⊥ → finrank k F ≤ finrank k (Y₁.map χ) + B) ∧
      ∀ φ : Dual k Y, (∀ y ∈ Y₀, φ y = 0) → ∀ y ∈ Y₁, φ.smulRight y ∈ R := by
  by_cases hY : finrank k Y ≤ B
  · exact ⟨⊥, ⊥, by simp, by omega, by simp, by simp⟩
  have hS : finrank k (span k (S : Set H)) ≤ S.card := finrank_span_finset_le_card S
  have hF : finrank k Y ≤ finrank k F + κ := by
    have := χ.finrank_range_add_finrank_ker
    have := finrank_mono (show LinearMap.range χ ≤ F from fun _ ⟨y, e⟩ => e ▸ hχ y)
    omega
  let Y₀ := (span k (S : Set H)).comap χ
  have hY₀ : finrank k Y₀ ≤ B := by
    have := finrank_map_add_finrank_inf_ker χ Y₀
    have := finrank_mono (show Y₀.map χ ≤ span k (S : Set H) from map_comap_le _ _)
    have := finrank_mono (inf_le_right : Y₀ ⊓ LinearMap.ker χ ≤ _)
    omega
  have lift (φ : Dual k Y) (hφ : ∀ y ∈ Y₀, φ y = 0) (a) (ha : a ∈ A) :
      ∃ r ∈ R, ∀ y, χ (r y) = φ y • a := by
    obtain ⟨φ, rfl⟩ : φ ∈ LinearMap.range ((span k (S : Set H)).mkQ ∘ₗ χ).dualMap := by
      rwa [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_comp, ker_mkQ,
        mem_dualAnnihilator]
    exact h ((φ ∘ₗ mkQ _).smulRight a)
      (fun t ht => by simp [(Quotient.mk_eq_zero (span k (S : Set H))).2 (subset_span ht)])
      fun _ => A.smul_mem _ ha
  let R₁ : Submodule k (End k Y) :=
    Subalgebra.toSubmodule R ⊓ (LinearMap.ker χ).compatibleMaps (LinearMap.ker χ)
  have reach (y) (hy : y ∉ Y₀) : A ≤ R₁.map (χ ∘ₗ LinearMap.applyₗ y) := fun a ha => by
    obtain ⟨φ, h₁, h₀⟩ := Y₀.exists_le_ker_of_notMem hy
    obtain ⟨r, hr, e⟩ := lift φ h₀ _ (A.smul_mem (φ y)⁻¹ ha)
    refine ⟨r, ⟨hr, fun x hx => (e x).trans ?_⟩, (e y).trans (smul_inv_smul₀ h₁ a)⟩
    rw [show φ x = 0 from h₀ (LinearMap.ker_le_comap χ hx), zero_smul]
  obtain ⟨y₁, hy₁, hy₁A⟩ : ∃ y ∉ Y₀, χ y ∈ A := by
    obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_of_finrank_lt_finrank (s := Y₀) (by omega))
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 fun hle : A ≤ span k (S : Set H) => by
      have := finrank_mono hle
      omega
    obtain ⟨r, -, rfl⟩ := reach y hy ha
    exact ⟨r y, ha', ha⟩
  obtain ⟨q, hq⟩ := (LinearMap.ker χ).subtype.exists_leftInverse_of_injective (ker_subtype _)
  let θ : End k Y →ₗ[k] End k (LinearMap.ker χ) :=
    LinearMap.llcomp k _ _ _ q ∘ₗ LinearMap.domRestrict' _
  let Y₁ := (R₁ ⊓ LinearMap.ker θ).map (LinearMap.applyₗ y₁)
  have hY₁ : finrank k A ≤ finrank k (Y₁.map χ) + κ * κ := by
    have := finrank_mono (reach y₁ hy₁)
    have := (finrank_map_add_le (χ ∘ₗ LinearMap.applyₗ y₁) (inf_le_left : R₁ ⊓ LinearMap.ker θ ≤ _)).trans
      (Nat.add_le_add_left (FixedSpace.finrank_le_inf_ker R₁ θ) _)
    have : finrank k (End k (LinearMap.ker χ)) ≤ κ * κ :=
      (finrank_linearMap ..).trans_le (Nat.mul_le_mul hκ hκ)
    rw [← map_comp]
    linarith!
  refine ⟨Y₀, Y₁, hY₀, by have := finrank_map_le χ Y₁; omega, fun _ => by omega, ?_⟩
  rintro φ hφ _ ⟨r, ⟨⟨hr, hker⟩, hθ⟩, rfl⟩
  obtain ⟨r', hr', e⟩ := lift φ hφ _ hy₁A
  convert R.mul_mem hr hr'
  ext y
  have hx : r' y - φ y • y₁ ∈ LinearMap.ker χ := by simp [e]
  have : r (r' y - φ y • y₁) = 0 := congrArg Subtype.val
    ((LinearMap.congr_fun hq ⟨_, hker hx⟩).symm.trans (LinearMap.congr_fun hθ ⟨_, hx⟩))
  rw [map_sub, map_smul, sub_eq_zero] at this
  exact this.symm

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

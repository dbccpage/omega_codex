import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

variable {R : Type} [CommRing R] (A : Subring R)

theorem finite_of_isClosed [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    (hA : IsClosed (A : Set R)) {I : Ideal A} (hI : IsOpen (I.map (algebraMap A R) : Set R))
    (h0 : ∀ U ∈ nhds (0 : R), ∃ n : ℕ, ((I.map (algebraMap A R) ^ n : Ideal R) : Set R) ⊆ U) :
    Module.Finite A R := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : ContinuousSMul A R := continuousSMul_of_algebraMap _ _ continuous_subtype_val
  have : Finite (R ⧸ I.map (algebraMap A R)) :=
    AddSubgroup.quotient_finite_of_isOpen (I.map (algebraMap A R)).toAddSubgroup hI
  obtain ⟨x, hx⟩ := (Ideal.Quotient.mk_surjective (I := I.map (algebraMap A R))).hasRightInverse
  set N := Submodule.span A (Set.range x)
  have hN : N.FG := Submodule.fg_span (Set.finite_range x)
  have h1 : ⊤ ≤ N ⊔ I • ⊤ := fun a _ => Submodule.mem_sup.2
    ⟨x a, Submodule.subset_span ⟨_, rfl⟩, a - x a, by
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq.1 (hx _).symm, add_sub_cancel _ _⟩
  have hn (n : ℕ) : ⊤ ≤ N ⊔ I ^ n • ⊤ := by
    induction n with
    | zero => simp [Ideal.map_top]
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ((smul_mono_right _ h1).trans ?_))
      rw [Submodule.smul_sup, pow_succ, mul_smul]
      exact sup_le_sup_right Submodule.smul_le_right _
  suffices N = ⊤ from ⟨this ▸ hN⟩
  refine eq_top_iff.2 fun a ha => (Submodule.isCompact_of_fg hN).isClosed.closure_subset
    (mem_closure_iff_nhds_zero.2 fun U hU => ?_)
  obtain ⟨n, hU⟩ := h0 U hU
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hn n ha)
  rw [Ideal.smul_top_eq_map, Ideal.map_pow] at hz
  exact ⟨y, hy, hU (by simpa using hz)⟩

theorem mem_range_of_forall_algHom {K L : Type} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (hD : ∀ D : Derivation K L L, D = 0) {x : L}
    (hx : ∀ σ τ : L →ₐ[K] AlgebraicClosure K, σ x = τ x) : x ∈ (algebraMap K L).range := by
  have : Subsingleton (Derivation K L L) := subsingleton_of_forall_eq 0 hD
  have : Algebra.FormallyUnramified K L := ⟨(Module.subsingleton_dual_iff L).1
    (KaehlerDifferential.linearMapEquivDerivation K L (M := L)).toEquiv.subsingleton⟩
  have := Algebra.FormallyUnramified.isSeparable K L
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos (.of_finite K x)))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := AlgebraicClosure K) (Algebra.IsSeparable.isSeparable K x)
    (IsAlgClosed.splits _), Fintype.card_le_one_iff_subsingleton, Set.subsingleton_coe,
    ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
  exact hx σ τ

def fieldDominion (I : Ideal R) : Subring R :=
  ⨅ (Ω : Type) (_ : Field Ω) (φ : R →+* Ω) (ψ : R →+* Ω) (_ : I ≤ RingHom.ker φ ⊓ RingHom.ker ψ)
    (_ : Set.EqOn φ ψ A), φ.eqLocus ψ

theorem mem_fieldDominion {I : Ideal R} {x : R} : x ∈ fieldDominion A I ↔ ∀ (Ω : Type) [Field Ω]
    (φ ψ : R →+* Ω), I ≤ RingHom.ker φ ⊓ RingHom.ker ψ → Set.EqOn φ ψ A → φ x = ψ x := by
  simp only [fieldDominion, Subring.mem_iInf]
  rfl

variable [Module.Finite A R]

theorem finite_adjoin_range {K C : Type} [CommRing K] [CommRing C] [Algebra K C] (φ : R →+* C)
    (h : ∀ a ∈ A, ∃ k, algebraMap K C k = φ a) : Module.Finite K (Algebra.adjoin K (Set.range φ)) := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A) (M := R)
  suffices (Algebra.adjoin K (Set.range φ)).toSubmodule = .span K (Set.range (φ ∘ x)) from
    Module.Finite.iff_fg (N := (Algebra.adjoin K (Set.range φ)).toSubmodule).2
      (this ▸ Submodule.fg_span (Set.finite_range _))
  refine (Burnside.adjoin_range_toSubmodule φ.toMonoidHom).trans (le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_))
    (Submodule.span_mono (Set.range_comp_subset_range x φ)))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hx.ge (Submodule.mem_top (x := a)))
  choose k hk using fun i => h _ (c i).2
  exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨k, by
    simp only [Subring.smul_def]
    simp [Algebra.smul_def, hk]⟩

variable {L : Type} [Field L] (φ : R →+* L)

theorem exists_common_denominator : ∃ d ∈ A, φ d ≠ 0 ∧
    ∀ x, φ x ∈ Subfield.closure (A.map φ : Set L) → φ (d * x) ∈ A.map φ := by
  classical
  set K := Subfield.closure (A.map φ : Set L)
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A) (M := R)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have hmul {k : L} (hk : k ∈ K) (y : L) : (l (k * y) : L) = k * l y :=
    congrArg Subtype.val (l.map_smul ⟨k, hk⟩ y)
  have hK (k : K) : ∃ d ∈ A, φ d ≠ 0 ∧ φ d * k ∈ A.map φ := by
    have := Subfield.mem_closure_iff.1 k.2
    rw [Subring.closure_eq] at this
    obtain ⟨y, hy, _, ⟨d, hd, rfl⟩, h⟩ := this
    by_cases h0 : φ d = 0
    · exact ⟨1, A.one_mem, by simp, by rw [← h, h0, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨d, hd, h0, by rwa [← h, mul_div_cancel₀ _ h0]⟩
  choose d hd h0 h using fun i => hK (l (φ (x i)))
  refine ⟨∏ i, d i, prod_mem fun i _ => hd i, by simp [Finset.prod_eq_zero_iff, h0], fun a ha => ?_⟩
  rw [map_mul, ← show (l (φ a) : L) = φ a by simpa [hl] using hmul ha 1]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hx.ge (Submodule.mem_top (x := a)))
  rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  refine sum_mem fun i hi => ?_
  have hc : φ (c i) ∈ A.map φ := ⟨_, (c i).2, rfl⟩
  rw [Subring.smul_def, smul_eq_mul, map_mul, hmul (Subfield.subset_closure hc), mul_left_comm,
    ← Finset.prod_erase_mul _ _ hi, map_mul, mul_assoc]
  exact mul_mem hc (mul_mem ⟨_, prod_mem fun i _ => hd i, rfl⟩ (h i))

theorem mem_closure_of_mem_fieldDominion (hφ : ∀ x : L, ∃ s a, φ s ≠ 0 ∧ φ s * x = φ a)
    (hD : ∀ D : L →+ L, (∀ x y, D (x * y) = x * D y + y * D x) → (∀ a ∈ A, D (φ a) = 0) → D = 0) {x : R}
    (hx : x ∈ fieldDominion A (RingHom.ker φ)) : φ x ∈ Subfield.closure (A.map φ : Set L) := by
  set K := Subfield.closure (A.map φ : Set L)
  have hA (a : R) (ha : a ∈ A) : φ a ∈ K := Subfield.subset_closure ⟨a, ha, rfl⟩
  have := finite_adjoin_range A (K := K) φ fun a ha => ⟨⟨_, hA a ha⟩, rfl⟩
  have : Module.Finite K L := .of_surjective (Algebra.adjoin K (Set.range φ)).val.toLinearMap fun y => by
    obtain ⟨s, a, hs, h⟩ := hφ y
    exact ⟨⟨(φ s)⁻¹ * φ a, mul_mem (Algebra.IsIntegral.inv_mem (Algebra.subset_adjoin ⟨s, rfl⟩))
      (Algebra.subset_adjoin ⟨a, rfl⟩)⟩, (inv_mul_eq_iff_eq_mul₀ hs).2 h.symm⟩
  obtain ⟨k, hk⟩ := mem_range_of_forall_algHom (K := K) (x := φ x)
    (fun D => Derivation.ext (DFunLike.congr_fun (F := L →+ L)
      (hD D.toLinearMap.toAddMonoidHom D.leibniz fun a ha => D.map_algebraMap ⟨_, hA a ha⟩)))
    fun σ τ => (mem_fieldDominion A).1 hx _ (σ.toRingHom.comp φ) (τ.toRingHom.comp φ)
      (fun a ha => by simpa using ha) fun a ha =>
        (σ.commutes ⟨_, hA a ha⟩).trans (τ.commutes ⟨_, hA a ha⟩).symm
  exact hk ▸ k.2

end MainClauses.AnabelianReciprocity.Tower.Exact.Image

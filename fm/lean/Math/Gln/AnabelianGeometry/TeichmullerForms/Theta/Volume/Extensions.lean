import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Degree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module Function
open scoped TensorProduct Matrix.Module

section disjoint
open Algebra.TensorProduct
variable {k K E L : Type} [Field k] [Field K] [Field E] [Field L] [Algebra k K] [Algebra k E] [Algebra k L]
  {φ : K →ₐ[k] L} {ψ : E →ₐ[k] L}

theorem mapForm_mem_of_mem_span (φ : K →ₐ[k] L) {S : Set Ω[K⁄k]} {N : Submodule L Ω[L⁄k]}
    (hS : ∀ ω ∈ S, mapForm φ ω ∈ N) {ω : Ω[K⁄k]} (h : ω ∈ Submodule.span K S) : mapForm φ ω ∈ N := by
  induction h using Submodule.span_induction with
  | mem ω h => exact hS ω h
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul c _ _ h => simpa using N.smul_mem _ h

theorem eq_zero_of_disjoint [CharZero k] (h : Injective (productMap φ ψ)) {ω : Ω[K⁄k]}
    (hω : mapForm φ ω ∈ Submodule.span L (Set.range fun f => D k L (ψ f))) : ω = 0 := by
  let := ψ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom ψ
  refine eq_zero_of_map_mapForm (E := E) φ (fun ι z hz => ?_) (LinearMap.mem_ker.1 (Submodule.span_le.2
    (Set.range_subset_iff.2 fun f => (map_D k E L L _).trans ((D E L).map_algebraMap f)) hω))
  refine Injective.of_comp_right ?_ (MvPolynomial.algebraTensorAlgEquiv (σ := ι) k E).surjective
  convert h.comp ((TensorProduct.comm k E K).injective.comp
    (Flat.lTensor_preserves_injective_linearMap (M := E) (MvPolynomial.aeval z).toLinearMap hz))
  ext x
  induction x with
  | add _ _ h h' => simpa using congr($h + $h')
  | tmul c P =>
    simp only [comp_apply, MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, MvPolynomial.aeval_map_algebraMap]
    exact (mul_comm (ψ c) _).trans (congrArg (· * ψ c) (MvPolynomial.comp_aeval_apply z φ P).symm)

theorem mem_of_disjoint (h : Injective (productMap φ ψ)) {A : IntermediateField k K} {f : K}
    (hf : φ f ∈ A.map φ ⊔ ψ.fieldRange) : f ∈ A := by
  let j := Algebra.TensorProduct.map A.val (AlgHom.id k E)
  have le : Algebra.adjoin k (A.map φ ∪ ψ.fieldRange : Set L) ≤ ((productMap φ ψ).comp j).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨e, rfl⟩)
    exacts [⟨⟨a, ha⟩ ⊗ₜ 1, by simp [j]⟩, ⟨1 ⊗ₜ e, by simp [j]⟩]
  obtain ⟨_, hu, _, hv, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain ⟨u, rfl⟩ := le hu
  obtain ⟨v, rfl⟩ := le hv
  change φ f = productMap φ ψ (j u) / productMap φ ψ (j v) at e
  by_cases v0 : j v = 0
  · simp [show f = 0 by simpa [v0] using e]
  have e : f • j v = j u := h <| by simpa [Algebra.smul_def] using (eq_div_iff ((map_ne_zero_iff _ h).2 v0)).1 e
  let b := Algebra.TensorProduct.basis K (Basis.ofVectorSpace k E)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (b.repr.map_ne_zero_iff.2 v0)
  have mem u : b.repr (j u) i ∈ A := by
    induction u with
    | add _ _ h h' => simpa using add_mem h h'
    | tmul a _ => simpa [j, b] using mul_mem a.2 (A.algebraMap_mem _)
  have := div_mem (mem u) (mem v)
  rwa [← e, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi] at this

end disjoint

open Submodule Filter
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem exists_valuationSubring (O : ValuationSubring K) (φ : K →+* L) :
    ∃ O' : ValuationSubring L, ∀ f, φ f ∈ O' ↔ f ∈ O := by
  obtain ⟨O', h, hl⟩ := IsLocalRing.exists_factor_valuationRing (φ.comp O.subtype)
  refine ⟨O', fun f => ⟨fun hf => (O.mem_or_inv_mem f).elim id fun hi => ?_, fun hf => h ⟨f, hf⟩⟩⟩
  obtain rfl | f0 := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨g, e⟩ := (hl.1 ⟨_, hi⟩ (.of_mul_eq_one ⟨_, hf⟩ (Subtype.ext
    (show φ f⁻¹ * φ f = 1 by simp [f0])))).exists_right_inv
  exact (inv_mul_eq_one₀ f0).1 (congrArg Subtype.val e) ▸ g.2

theorem exists_basis_mem [CharZero k] [Algebra.EssFiniteType k K] {H : Set Ω[K⁄k]} (h : span K H = ⊤) :
    ∃ (t : ℕ) (z : Fin t → K) (ω : Basis (Fin t) K Ω[K⁄k]), IsTranscendenceBasis k z ∧ ∀ i, ω i ∈ H := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  have hz := (isTranscendenceBasis_equiv s.equivFin.symm).2 hs
  obtain ⟨b, -⟩ := exists_basis_D hz
  exact ⟨_, _, (Basis.ofSpan h.ge).reindex ((Basis.ofSpan h.ge).indexEquiv b), hz,
    fun i => Basis.ofSpan_subset h.ge ⟨_, (Basis.reindex_apply ..).symm⟩⟩

theorem isFirstKind_of_invariant [CharZero k] {t : ℕ} {z : Fin t → K} (hz : IsTranscendenceBasis k z)
    {ω : Fin t → Ω[K⁄k]} {U : Type} (l : Filter U) [l.NeBot] (τ : U → K →ₐ[k] K)
    (hω : ∀ i a, mapForm (τ a) (ω i) = ω i) (φ : K →ₐ[k] L)
    (h : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → ∀ f, ∀ᶠ a in l, φ (τ a f) ∈ O) :
    IsFirstKind ω := fun O hO => by
  obtain ⟨O', e⟩ := exists_valuationSubring O φ.toRingHom
  have h := h O' fun c => φ.commutes c ▸ (e _).2 (hO c)
  obtain ⟨b, hb⟩ := exists_basis_D hz
  obtain ⟨M, hM⟩ := exists_matrix_smul fun i => b.mem_span (ω i)
  obtain ⟨a, h₁, h₂⟩ := ((eventually_all.2 fun i => h (z i)).and (h M.det)).exists
  refine ⟨τ a ∘ z, (τ a).mapMatrix M, (hz.1.map' (τ a).injective).isTranscendenceBasis_of_trdeg_le_of_finite
    hz.cardinalMk_eq_trdeg.ge, ?_, fun i => (e _).1 (h₁ i), (τ a).map_det M ▸ (e _).1 h₂⟩
  rw [← mapForm_comp_D, ← mapForm_matrix_smul, ← hb, ← hM]
  exact funext fun i => (hω i a).symm

theorem mapForm_mem_of_D_mem (φ : K →ₐ[k] L) {N : Submodule L Ω[L⁄k]} (h : ∀ f, D k L (φ f) ∈ N) (ω : Ω[K⁄k]) :
    mapForm φ ω ∈ N :=
  mapForm_mem_of_mem_span φ (Set.forall_mem_range.2 fun f => mapForm_D φ f ▸ h f)
    ((span_range_derivation _ _).ge mem_top)

theorem D_mem_span {ι : Type} (φ : K →ₐ[k] L) (b : Basis ι K Ω[K⁄k]) (f : K) :
    D k L (φ f) ∈ span L (Set.range (mapForm φ ∘ b)) := mapForm_D φ f ▸ mapForm_mem_span φ b _

theorem D_mem_of_isAlgebraic [CharZero k] [Algebra K L] [IsScalarTower k K L] {N : Submodule L Ω[L⁄k]}
    (h : ∀ f, D k L (algebraMap K L f) ∈ N) {f : L} (hf : IsAlgebraic K f) : D k L f ∈ N := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨b, hb⟩ := exists_basis_D (hs.algebraMap_comp (A := algebraicClosure K L))
  refine span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    (D_mem_span ((algebraicClosure K L).val.restrictScalars k) b ⟨f, mem_algebraicClosure_iff.2 hf⟩)
  rw [hb, mapForm_comp_D]
  exact h i

theorem exists_relation_of_trdeg_le [Algebra K L] [IsScalarTower k K L] {n : ℕ} (h : Algebra.trdeg k K ≤ n)
    (x : Fin (n + 1) → L) (hx : ∀ i, IsAlgebraic K (x i)) :
    ∃ P : MvPolynomial (Fin (n + 1)) k, P ≠ 0 ∧ P.aeval x = 0 := by
  by_contra! H
  have ind : AlgebraicIndependent k x := algebraicIndependent_iff.2 fun P => not_imp_not.1 (H P)
  obtain ⟨y, rfl⟩ : ∃ y, (algebraicClosure K L).val.restrictScalars k ∘ y = x :=
    ⟨fun i => ⟨x i, mem_algebraicClosure_iff.2 (hx i)⟩, rfl⟩
  have := (ind.of_comp _).cardinalMk_le_trdeg
  rw [← trdeg_add_eq k K, trdeg_eq_zero (R := K), add_zero, Cardinal.mk_fin] at this
  exact n.not_succ_le_self (Nat.cast_le.1 (this.trans h))

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume

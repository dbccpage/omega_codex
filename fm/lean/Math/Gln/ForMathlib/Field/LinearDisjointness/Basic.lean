import Gln.ForMathlib.Field.Transcendence.Basis

open IntermediateField Module Set
open Submodule (span)
open scoped TensorProduct

theorem LinearIndependent.exists_linearMap {k ι V W : Type*} [Field k] [AddCommGroup V]
    [AddCommGroup W] [Module k V] [Module k W] {v : ι → V} (hv : LinearIndependent k v)
    (w : ι → W) : ∃ L : V →ₗ[k] W, ∀ i, L (v i) = w i := by
  obtain ⟨π, retracts⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hv)
  refine ⟨Finsupp.linearCombination k w ∘ₗ π, fun i ↦ ?_⟩
  simpa using congr(Finsupp.linearCombination k w ($retracts (.single i 1)))

namespace Submodule

variable {K A C M : Type*} [Field K] [Field A] [CommRing C] [Field M] [Algebra K A] [Algebra K M]
  [Algebra A M] [IsScalarTower K A M] [Algebra C M] {x : M}

theorem _root_.IntermediateField.LinearDisjoint.linearIndepOn {B : IntermediateField K M}
    (h : B.LinearDisjoint A) (subset : range (algebraMap C M) ⊆ B) (s : Set C)
    (hs : LinearIndepOn K (algebraMap C M) s) : LinearIndepOn A (algebraMap C M) s :=
  h.linearIndependent_left (a := fun t : s ↦ ⟨_, subset ⟨t, rfl⟩⟩) (.of_comp B.val.toLinearMap hs)

omit [Algebra K A] [Algebra K M] [IsScalarTower K A M] in
theorem smul_algebraMap_comm (t : C) (a : A) : t • algebraMap A M a = a • algebraMap C M t := by
  simp only [Algebra.smul_def, mul_comm]

omit [Algebra K M] [IsScalarTower K A M] in
theorem apply_mem_span_of_forall_mem_one {ρ : Dual A M}
    (values : ∀ t : C, ρ (algebraMap C M t) ∈ (1 : Submodule K A)) (S : Set A) (y : M)
    (hy : y ∈ span C (algebraMap A M '' S)) : ρ y ∈ span K S := by
  obtain ⟨_, subset, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [smul_algebraMap_comm, map_smul, ← mul_one (span K S)]
  exact mul_mem_mul (subset_span (subset a.2)) (values (t a))

variable (disjoint : ∀ s : Set C,
  LinearIndepOn K (algebraMap C M) s → LinearIndepOn A (algebraMap C M) s)
include disjoint

theorem exists_sum_smul_coefficient_eq (T : Set C) {S₀ : Set A}
    (hx : x ∈ span C (algebraMap A M '' S₀)) :
    ∃ (s : Finset C) (ρ : C → Dual A M), ∑ u ∈ s, u • algebraMap A M (ρ u x) = x ∧
      (∀ u ∉ T, ∀ t ∈ T, ρ u (algebraMap C M t) = 0) ∧
        ∀ u S, ∀ y ∈ span C (algebraMap A M '' S), ρ u y ∈ span K S := by
  classical
  obtain ⟨b₀, subset₀, -, spans₀, independent₀⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K (algebraMap C M)) T.empty_subset
  obtain ⟨b, -, le, spans, independent⟩ :=
    exists_linearIndepOn_extension independent₀ b₀.subset_univ
  obtain ⟨g, basis⟩ : ∃ g : M →ₗ[A] C →₀ A, ∀ t ∈ b, g (algebraMap C M t) = .single t 1 :=
    ((disjoint b independent).exists_linearMap (.single ·.1 1)).imp fun _ eq t ht ↦ eq ⟨t, ht⟩
  let ρ (u : C) : Dual A M := Finsupp.lapply u ∘ₗ g
  refine ⟨(g x).support, ρ, ?_, fun u outside ↦ ?_, fun u ↦ ?_⟩
  ·
    have mem : x ∈ span A (algebraMap C M '' b) := by
      obtain ⟨_, -, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hx
      simp only [smul_algebraMap_comm]
      exact sum_mem fun a _ ↦ smul_mem _ _ (span_subset_span K A _ (spans ⟨_, trivial, rfl⟩))
    simp only [smul_algebraMap_comm]
    exact LinearMap.eqOn_span (f := Finsupp.linearCombination A (algebraMap C M) ∘ₗ g) (g := .id)
      (forall_mem_image.2 fun t ht ↦ by simp [basis t ht]) mem
  ·
    have zero (t) (ht : t ∈ b₀) : ρ u (algebraMap C M t) = 0 := by
      simp [ρ, basis t (le ht), ne_of_mem_of_not_mem (subset₀ ht) outside]
    have kills : span K (algebraMap C M '' b₀) ≤ ((ρ u).restrictScalars K).ker :=
      span_le.2 (image_subset_iff.2 zero)
    exact fun t ht ↦ kills (spans₀ ⟨t, ht, rfl⟩)
  ·
    have rational (t) (ht : t ∈ b) : ρ u (algebraMap C M t) ∈ (1 : Submodule K A) := by
      simp [ρ, basis t ht, Finsupp.single_apply, ite_mem, one_le.1, -Submodule.mem_one]
    have values : span K (algebraMap C M '' b) ≤ comap ((ρ u).restrictScalars K) 1 :=
      span_le.2 (image_subset_iff.2 rational)
    exact apply_mem_span_of_forall_mem_one fun t ↦ values (spans ⟨t, trivial, rfl⟩)

theorem exists_dual_apply_ne_zero {T : Set C} {S₀ : Set A} (hx : x ∈ span C (algebraMap A M '' S₀))
    (notMem : x ∉ span A (algebraMap C M '' T)) :
    ∃ ρ : Dual A M, ρ x ≠ 0 ∧ (∀ t ∈ T, ρ (algebraMap C M t) = 0) ∧
      ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  obtain ⟨s, ρ, sum, adapted, values⟩ := exists_sum_smul_coefficient_eq disjoint T hx
  obtain ⟨u, term⟩ : ∃ u, ρ u x • algebraMap C M u ∉ span A (algebraMap C M '' T) := by
    simp only [smul_algebraMap_comm] at sum
    exact not_forall.1 fun mem ↦ notMem (mem_of_eq_of_mem sum.symm (sum_mem fun u _ ↦ mem u))
  exact ⟨ρ u, fun zero ↦ term (by simp [zero]),
    adapted u fun mem ↦ term (smul_mem _ _ (subset_span ⟨u, mem, rfl⟩)), values u⟩

theorem mem_span_of_algebraMap_mem {S : Set A} {a : A}
    (ha : algebraMap A M a ∈ span C (algebraMap A M '' S)) : a ∈ span K S := by
  have one_mem : (1 : M) ∈ span C (algebraMap A M '' {1}) := by simp
  obtain ⟨ρ, ne, -, values⟩ := exists_dual_apply_ne_zero disjoint (T := ∅) one_mem (by simp)
  obtain ⟨b, hb : b • 1 = ρ 1⟩ := mem_span_singleton.1 (values {1} 1 one_mem)
  have b_ne : b ≠ 0 := fun zero ↦ ne (by simp [← hb, zero])
  have value : ρ (algebraMap A M a) = b • a := by simp [Algebra.algebraMap_eq_smul_one, ← hb]
  exact (smul_mem_iff _ b_ne).1 (value ▸ values S _ ha)

theorem mem_span_image_iInf {ι : Type*} {V : ι → Submodule K A} {S : Set A}
    (hx : x ∈ span C (algebraMap A M '' S)) (each : ∀ i, x ∈ span C (algebraMap A M '' V i)) :
    x ∈ span C (algebraMap A M '' ↑(⨅ i, V i)) := by
  obtain ⟨s, ρ, sum, -, values⟩ := exists_sum_smul_coefficient_eq disjoint ∅ hx
  have mem (u) : ρ u x ∈ ⨅ i, V i := (mem_iInf V).2 fun i ↦ (V i).span_eq.le (values u _ x (each i))
  exact sum ▸ sum_mem fun u _ ↦ smul_mem _ u (subset_span ⟨_, mem u, rfl⟩)

end Submodule

namespace Field

variable {k F K L F' L' : Type*} [Field k] [Field F] [Field K] [Field L] [Field F'] [Field L']

structure IsDisjointCompositum (a : k →+* F) (b : k →+* K) (c : F →+* L) (φ : K →+* L) : Prop where
  comp_eq : φ.comp b = c.comp a
  disjoint :
    letI := b.toAlgebra
    letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent k x → LinearIndependent F (φ ∘ x)
  closure_eq_top : Subfield.closure (range c ∪ range φ) = ⊤

namespace IsDisjointCompositum

variable {a : k →+* F} {b : k →+* K} {c : F →+* L} {φ : K →+* L}

theorem refl (b : k →+* K) : IsDisjointCompositum (.id k) b b (.id K) :=
  ⟨rfl, fun _ _ independent ↦ independent, by simp⟩

theorem commutes (h : IsDisjointCompositum a b c φ) (t : k) : φ (b t) = c (a t) :=
  RingHom.congr_fun h.comp_eq t

theorem mem_of_forall_mem (h : IsDisjointCompositum a b c φ) {S : Subfield L} (hc : ∀ t, c t ∈ S)
    (hφ : ∀ x, φ x ∈ S) (y : L) : y ∈ S :=
  Subfield.closure_le.2 (union_subset (range_subset_iff.2 hc) (range_subset_iff.2 hφ))
    (h.closure_eq_top.ge (Subfield.mem_top y))

section Linear

variable [Algebra k K] [Algebra F L]
  (h : IsDisjointCompositum a (algebraMap k K) (algebraMap F L) φ)
include h

theorem adjoin_eq_top : adjoin F (range φ) = ⊤ :=
  toSubfield_injective h.closure_eq_top

theorem linearIndependent {ι : Type*} {x : ι → K} (hx : LinearIndependent k x) :
    LinearIndependent F (φ ∘ x) := by
  have disjoint := h.disjoint
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap] at disjoint
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  rw [← linearIndependent_equiv s.equivFin.symm]
  exact disjoint _ _ (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))

theorem linearIndepOn [Algebra K L] [Algebra k L] [IsScalarTower k K L] (eq : φ = algebraMap K L)
    (s : Set K) (hs : LinearIndepOn k (algebraMap K L) s) : LinearIndepOn F (algebraMap K L) s :=
  eq ▸ h.linearIndependent (hs.of_comp (IsScalarTower.toAlgHom k K L).toLinearMap)

omit h [Algebra k K] [Algebra F L] in
theorem symm (h : IsDisjointCompositum a b c φ) : IsDisjointCompositum b a φ c := by
  algebraize [a, b, c, φ, c.comp a]
  have : IsScalarTower k K L := .of_algebraMap_eq' h.comp_eq.symm
  refine ⟨h.comp_eq.symm, fun n t ht ↦ ?_, union_comm _ _ ▸ h.closure_eq_top⟩
  rw [linearIndependent_iff_notMem_span] at ht ⊢
  exact fun i mem ↦ ht i (Submodule.mem_span_of_algebraMap_mem
    (linearIndepOn (k := k) (F := F) h rfl) (image_comp .. ▸ mem))

theorem algebraicIndependent {ι : Type*} {x : ι → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent F (φ ∘ x) := by
  rw [algebraicIndependent_iff_linearIndependent_monomials] at hx ⊢
  simpa [Function.comp_def, map_finsuppProd] using h.linearIndependent hx

theorem transcendental {t : K} (ht : Transcendental k t) : Transcendental F (φ t) := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ _)] at ht ⊢
  exact h.algebraicIndependent ht

theorem span_range_eq_top_of_isAlgebraic [Algebra.IsAlgebraic k K] : span F (range φ) = ⊤ := by
  have algebraic : ∀ y ∈ range φ, IsAlgebraic F y := forall_mem_range.2 fun x ↦
    ((Algebra.IsIntegral.isIntegral x).map_of_comp_eq a φ h.comp_eq.symm).isAlgebraic
  rw [← Algebra.top_toSubmodule, ← (adjoin_eq_top_iff_of_isAlgebraic algebraic).1 h.adjoin_eq_top,
    Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem adjoin_image_eq_top {S : Set K} (top : adjoin k S = ⊤) : adjoin F (φ '' S) = ⊤ := by
  algebraize [a, (algebraMap F L).comp a]
  have same : adjoin F (range (φ ∘ ((↑) : S → K))) = adjoin F (range φ) :=
    adjoin_range_comp_of_adjoin_eq_top ⟨φ, h.commutes⟩ (by simpa)
  simpa [range_comp] using same.trans h.adjoin_eq_top

theorem isTranscendenceBasis {ι : Type*} {x : ι → K} (hx : IsTranscendenceBasis k x) :
    IsTranscendenceBasis F (φ ∘ x) := by
  algebraize [a, (algebraMap F L).comp a]
  refine (h.algebraicIndependent hx.1).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  exact Subalgebra.isAlgebraic_of_adjoin_eq_top _ h.adjoin_eq_top <| forall_mem_range.2 <|
    hx.isAlgebraic_apply ⟨φ, h.commutes⟩ _ fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩

end Linear

section Tensor

variable [Algebra k F] [Algebra k K] [Algebra F L]

theorem of_linearDisjoint [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L}
    (disjoint : j.fieldRange.LinearDisjoint F)
    (top : adjoin F (range j) = ⊤) :
    IsDisjointCompositum (algebraMap k F) (algebraMap k K) (algebraMap F L) (j : K →+* L) := by
  refine ⟨by ext; simp [← IsScalarTower.algebraMap_apply], ?_, congrArg toSubfield top⟩
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap]
  exact fun n x hx ↦ disjoint.linearIndependent_left (hx.map' _ j.equivFieldRange.toLinearEquiv.ker)

variable (h : IsDisjointCompositum (algebraMap k F) (algebraMap k K) (algebraMap F L) φ)
include h

theorem exists_algHom_tensorProduct_injective :
    ∃ μ : F ⊗[k] K →ₐ[F] L, Function.Injective μ ∧ ∀ t x, μ (t ⊗ₜ x) = algebraMap F L t * φ x := by
  algebraize [(algebraMap F L).comp (algebraMap k F)]
  let μ : F ⊗[k] K →ₐ[F] L :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F L) ⟨φ, h.commutes⟩
  let v := Basis.ofVectorSpace k K
  refine ⟨μ, μ.toLinearMap.injective_of_linearIndependent (v.baseChange F).span_eq ?_,
    fun _ _ ↦ rfl⟩
  simpa [Function.comp_def, μ] using h.linearIndependent v.linearIndependent

theorem finrank_span_image (V : Submodule k K) : finrank F (span F (φ '' V)) = finrank k V := by
  obtain ⟨μ, injective, product⟩ := h.exists_algHom_tensorProduct_injective
  have image : span F (φ '' V) = (V.baseChange F).map μ.toLinearMap := by
    simp [Submodule.baseChange_eq_span, Submodule.map_span, image_image, product]
  let e := (Submodule.toBaseChange.toLinearEquiv F V).trans
    (Submodule.equivMapOfInjective μ.toLinearMap injective _)
  rw [image, ← e.finrank_eq, finrank_baseChange]

theorem exists_algEquiv [Algebra.IsAlgebraic k F] :
    ∃ e : F ⊗[k] K ≃ₐ[F] L, ∀ t x, e (t ⊗ₜ x) = algebraMap F L t * φ x := by
  algebraize [φ]
  obtain ⟨μ, injective, hμ⟩ := h.exists_algHom_tensorProduct_injective
  have spans : span K (range (algebraMap F L)) = ⊤ := span_range_eq_top_of_isAlgebraic h.symm
  have onto (y : L) : y ∈ μ.range := by
    obtain ⟨x, rfl⟩ :=
      Finsupp.mem_span_range_iff_exists_finsupp.1 (spans.ge (Submodule.mem_top (x := y)))
    exact sum_mem fun t _ ↦ ⟨t ⊗ₜ x t, (hμ ..).trans (mul_comm ..)⟩
  exact ⟨.ofBijective μ ⟨injective, onto⟩, hμ⟩

end Tensor

section Algebraic

variable (h : IsDisjointCompositum a b c φ) (integral : a.IsIntegral)
include h integral

theorem exists_ringHom {M : Type*} [CommRing M] {f : F →+* M} {g : K →+* M}
    (agree : g.comp b = f.comp a) :
    ∃ χ : L →+* M, χ.comp c = f ∧ χ.comp φ = g := by
  algebraize [a, b, c, f.comp a]
  obtain ⟨e, he : ∀ t x, e (t ⊗ₜ x) = c t * φ x⟩ := exists_algEquiv (k := k) (F := F) h
  let ψ : F ⊗[k] K →ₐ[k] M :=
    Algebra.TensorProduct.productMap ⟨f, fun _ ↦ rfl⟩ ⟨g, RingHom.congr_fun agree⟩
  let χ : L →+* M := ψ.toRingHom.comp e.symm
  have product (t x) : χ (c t * φ x) = f t * g x := by simp [← he, χ, ψ]
  exact ⟨χ, RingHom.ext (by simpa using product · 1), RingHom.ext (by simpa using product 1 ·)⟩

theorem exists_lift {a' : F →+* F'} {c' : F' →+* L'} {ψ : K →+* L'}
    (h' : IsDisjointCompositum (a'.comp a) b c' ψ) :
    ∃ φ' : L →+* L', IsDisjointCompositum a' c c' φ' ∧ φ'.comp φ = ψ := by
  obtain ⟨φ', constants, rfl⟩ := h.exists_ringHom integral (f := c'.comp a') h'.comp_eq
  algebraize [a, b, c, a', c', c'.comp a']
  let j : L →ₐ[F] L' := ⟨φ', RingHom.congr_fun constants⟩
  obtain ⟨e, he⟩ := exists_algEquiv (k := k) (F := F) h
  let v := Basis.ofVectorSpace k K
  let w := (v.baseChange F).map (e.trans j.equivFieldRange).toLinearEquiv
  have image : j.fieldRange.val ∘ w = φ'.comp φ ∘ v := funext fun i ↦ by simp [w, he, j]
  have disjoint : j.fieldRange.LinearDisjoint F' :=
    .of_basis_left w (image ▸ linearIndependent (k := k) (F := F') h' v.linearIndependent)
  have generates : adjoin F' (range (φ'.comp φ)) = ⊤ := adjoin_eq_top (k := k) (F := F') h'
  have top : adjoin F' (range φ') = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_comp_subset_range φ φ')) generates
  exact ⟨φ', of_linearDisjoint disjoint top, rfl⟩

theorem exists_ringEquiv_extends (γ : F ≃+* F) (hγ : ∀ t, γ (a t) = a t) :
    ∃ τ : L ≃+* L, (∀ t, τ (c t) = c (γ t)) ∧ ∀ x, τ (φ x) = φ x := by
  obtain ⟨τ, constants, fixes⟩ :=
    h.exists_ringHom integral (f := c.comp γ) (g := φ) (RingHom.ext (by simp [hγ, h.commutes]))
  have onto : ∀ y, y ∈ τ.fieldRange := h.mem_of_forall_mem
    (γ.surjective.forall.2 fun t ↦ ⟨c t, congr($constants t)⟩) fun x ↦ ⟨φ x, congr($fixes x)⟩
  exact ⟨.ofBijective τ ⟨τ.injective, onto⟩, RingHom.congr_fun constants, RingHom.congr_fun fixes⟩

end Algebraic

end IsDisjointCompositum

end Field

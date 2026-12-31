import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.LinearDisjointness

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
open scoped IntermediateField Polynomial TensorProduct
open Module

section
variable (k L k' T : Type) [Field k] [Field L] [Field k'] [Field T] [Algebra k L] [Algebra k k']
    [Algebra k T] [Algebra k' T] [IsScalarTower k k' T] [Algebra L T] [IsScalarTower k L T]

def mu : k' ⊗[k] L →ₐ[k'] T :=
  Algebra.TensorProduct.lift (Algebra.ofId k' T) (IsScalarTower.toAlgHom k L T) fun _ _ => .all _ _

@[simp] theorem mu_tmul (c : k') (a : L) : mu k L k' T (c ⊗ₜ a) = algebraMap k' T c * algebraMap L T a := rfl

def IsLinearlyDisjointIn : Prop := ∀ (ι : Type) (b : ι → L), LinearIndependent k b → LinearIndependent k' (algebraMap L T ∘ b)

variable {k L k' T}

theorem IsLinearlyDisjointIn.injective (H : IsLinearlyDisjointIn k L k' T) : Function.Injective (mu k L k' T) := by
  refine LinearMap.injective_of_linearIndependent (f := (mu k L k' T).toLinearMap)
    (Algebra.TensorProduct.basis k' (Basis.ofVectorSpace k L)).span_eq ?_
  convert H _ _ (Basis.ofVectorSpace k L).linearIndependent using 1
  ext i
  simp

theorem exists_div (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) (x : T) :
    ∃ a b : k' ⊗[k] L, mu k L k' T b ≠ 0 ∧ x = mu k L k' T a / mu k L k' T b := by
  have hle : Algebra.adjoin k' (Set.range (algebraMap L T)) ≤ (mu k L k' T).range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, by simp⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (top.ge (IntermediateField.mem_top (x := x)))
  obtain ⟨a, rfl⟩ := hle hr
  obtain ⟨b, rfl⟩ := hle hs
  by_cases hb : mu k L k' T b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, rfl⟩

theorem IsLinearlyDisjointIn.isFractionRing (H : IsLinearlyDisjointIn k L k' T) (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) :
    letI := (mu k L k' T).toAlgebra; IsFractionRing (k' ⊗[k] L) T := by
  letI := (mu k L k' T).toAlgebra
  haveI : FaithfulSMul (k' ⊗[k] L) T := (faithfulSMul_iff_algebraMap_injective ..).2 H.injective
  refine .of_field _ _ fun x => ?_
  obtain ⟨a, b, -, h⟩ := exists_div (k := k) top x
  exact ⟨a, b, h⟩

theorem IsLinearlyDisjointIn.univ (H : IsLinearlyDisjointIn k L k' T) (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤)
    {U : Type} [Field U] [Algebra k U] [Algebra k' U] [IsScalarTower k k' U] [Algebra L U] [IsScalarTower k L U]
    (H' : IsLinearlyDisjointIn k L k' U) : ∃! u : T →+* U, u.comp (algebraMap L T) = algebraMap L U ∧ u.comp (algebraMap k' T) = algebraMap k' U := by
  letI := (mu k L k' T).toAlgebra
  haveI := H.isFractionRing top
  haveI : IsDomain (k' ⊗[k] L) := H.injective.isDomain _
  have key (x : k' ⊗[k] L) : IsFractionRing.lift (g := (mu k L k' U).toRingHom) H'.injective (mu k L k' T x) = mu k L k' U x :=
    IsFractionRing.lift_algebraMap (g := (mu k L k' U).toRingHom) H'.injective x
  refine ⟨IsFractionRing.lift (g := (mu k L k' U).toRingHom) H'.injective, ⟨?_, ?_⟩, ?_⟩
  · ext a
    simpa using key (1 ⊗ₜ a)
  · ext c
    simpa using key (c ⊗ₜ 1)
  · rintro u ⟨h1, h2⟩
    have (x : k' ⊗[k] L) : u (mu k L k' T x) = mu k L k' U x := by
      induction x with
      | tmul c a => simp [← h1, ← h2]
      | add x y hx hy => simp [hx, hy]
    ext x
    obtain ⟨a, b, -, rfl⟩ := exists_div (k := k) top x
    rw [map_div₀, map_div₀, this, this, key, key]

theorem transcendental_iff_linearIndependent_pow₂ {K T : Type} [Field K] [Field T] [Algebra K T] (t : T) :
    Transcendental K t ↔ LinearIndependent K fun n : ℕ => t ^ n := by
  have e : (Polynomial.aeval t).toLinearMap ∘ Polynomial.basisMonomials K = fun n : ℕ => t ^ n := by
    ext n
    simp
  rw [transcendental_iff_injective, ← e]
  exact ⟨fun h => (Polynomial.basisMonomials K).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    LinearMap.injective_of_linearIndependent (Polynomial.basisMonomials K).span_eq⟩

theorem IsLinearlyDisjointIn.transcendental (H : IsLinearlyDisjointIn k L k' T) {t : L} (ht : Transcendental k t) : Transcendental k' (algebraMap L T t) := by
  rw [transcendental_iff_linearIndependent_pow₂] at ht ⊢
  convert H _ _ ht using 1
  ext n
  simp

theorem const_ext [CharZero k] (h : Algebra.trdeg k L = 1) (hc : ∀ a : L, IsAlgebraic k a → a ∈ (algebraMap k L).range)
    {t : L} (ht : Transcendental k' (algebraMap L T t)) (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤)
    (a : T) (ha : IsAlgebraic k' a) : a ∈ (algebraMap k' T).range := by
  let b := Basis.ofVectorSpace k L
  let B := Algebra.TensorProduct.basis k' b
  haveI : IsScalarTower k (algebraicClosure k' T) T := .of_algebraMap_eq fun _ => rfl
  have H := li (k' := algebraicClosure k' T) (T := T) h hc (t := t) (ht.extendScalars _) b.linearIndependent
  obtain ⟨x, y, hy, e⟩ := exists_div (k := k) top a
  have hm (z : k' ⊗[k] L) : Finsupp.linearCombination (algebraicClosure k' T) (algebraMap L T ∘ b)
      ((B.repr z).mapRange (algebraMap k' _) (map_zero _)) = mu k L k' T z := by
    conv_rhs => rw [← B.linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.linearCombination_apply,
      map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    simp [B]
  have h1 : (⟨a, mem_algebraicClosure_iff.2 ha⟩ : algebraicClosure k' T) • (B.repr y).mapRange (algebraMap k' (algebraicClosure k' T)) (map_zero _) =
      (B.repr x).mapRange (algebraMap k' _) (map_zero _) := by
    apply H
    rw [map_smul, hm, hm]
    change a * _ = _
    rw [e, div_mul_cancel₀ _ hy]
  obtain ⟨j, hj⟩ : ∃ j, B.repr y j ≠ 0 := by
    by_contra! h0
    exact hy (by rw [B.ext_elem (x := y) (y := 0) (by simpa using h0), map_zero])
  have h2 : a * algebraMap k' T (B.repr y j) = algebraMap k' T (B.repr x j) := congrArg (fun f => (f j : T)) h1
  exact ⟨B.repr x j / B.repr y j, by rw [map_div₀, ← h2, mul_div_cancel_right₀ _ (by simpa using hj)]⟩

open IntermediateField.algebraAdjoinAdjoin in
theorem adjoin_iff {K T ι : Type} [Field K] [Field T] [Algebra K T] {t : T} (ht : Transcendental K t) (b : ι → T) :
    LinearIndependent K⟮t⟯ b ↔ LinearIndependent K fun p : ℕ × ι => t ^ p.1 * b p.2 := by
  constructor
  · intro h
    have h0 : LinearIndependent K fun n : ℕ => IntermediateField.AdjoinSimple.gen K t ^ n :=
      LinearIndependent.of_comp K⟮t⟯.val.toLinearMap ((transcendental_iff_linearIndependent_pow₂ t).1 ht)
    exact linearIndependent_smul h0 h
  · intro h
    rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin K {t})]
    rw [linearIndependent_iff'] at h ⊢
    intro s g hg i hi
    have hp (i : ι) : ∃ p : K[X], Polynomial.aeval t p = g i := (Algebra.adjoin_singleton_eq_range_aeval K t).le (g i).2
    choose p hp using hp
    let N := s.sup (fun i => (p i).natDegree) + 1
    have hN (i) (hi : i ∈ s) : (p i).natDegree < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) hi)
    have := h (Finset.range N ×ˢ s) (fun q => (p q.2).coeff q.1) (by
      rw [Finset.sum_product_right, ← hg]
      refine Finset.sum_congr rfl fun i hi => ?_
      change _ = (g i : T) * _
      rw [← hp, Polynomial.aeval_eq_sum_range' (hN i hi), Finset.sum_mul]
      simp)
    apply Subtype.ext
    rw [← hp, Polynomial.aeval_eq_sum_range' (hN i hi)]
    exact Finset.sum_eq_zero fun n hn => by rw [this (n, i) (Finset.mk_mem_product hn hi), zero_smul]

theorem alg_adjoin (h : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) (a : L) :
    IsAlgebraic k'⟮algebraMap L T t⟯ (algebraMap L T a) := by
  letI := (Polynomial.aeval (R := k) t).toAlgebra
  haveI : IsScalarTower k k'⟮algebraMap L T t⟯ T := .of_algebraMap_eq fun _ => rfl
  have e (p : k[X]) : algebraMap k'⟮algebraMap L T t⟯ T
      (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k' (algebraMap L T t)) p) = algebraMap L T (Polynomial.aeval t p) := by
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply]
    rfl
  refine ((alg_of_trdeg h ht).isAlgebraic a).ringHom_of_comp_eq
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k' (algebraMap L T t))).toRingHom (algebraMap L T)
    (fun p q hpq => transcendental_iff_injective.1 ht ((algebraMap L T).injective ?_)) (RingHom.ext e)
  rw [← e, ← e]
  exact congrArg _ hpq

theorem IsLinearlyDisjointIn.basis (H : IsLinearlyDisjointIn k L k' T) (h : Algebra.trdeg k L = 1)
    (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) {t : L} (ht : Transcendental k t) {ι : Type}
    (b : Basis ι k⟮t⟯ L) : Nonempty (Basis ι k'⟮algebraMap L T t⟯ T) := by
  refine ⟨Basis.mk (v := algebraMap L T ∘ b) ?_ ?_⟩
  · rw [adjoin_iff (H.transcendental ht)]
    convert H _ _ ((adjoin_iff ht b).1 b.linearIndependent) using 1
    ext p
    simp
  · have top' : IntermediateField.adjoin k'⟮algebraMap L T t⟯ (Set.range (algebraMap L T)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have : IntermediateField.adjoin k' (Set.range (algebraMap L T)) ≤
          (IntermediateField.adjoin k'⟮algebraMap L T t⟯ (Set.range (algebraMap L T))).restrictScalars k' :=
        IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin k'⟮algebraMap L T t⟯ _)
      exact this (top.ge IntermediateField.mem_top)
    have h1 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := k'⟮algebraMap L T t⟯)
      (S := Set.range (algebraMap L T)) (by rintro _ ⟨a, rfl⟩; exact alg_adjoin h ht a)
    rw [top', IntermediateField.top_toSubalgebra] at h1
    have h2 := Algebra.adjoin_eq_span k'⟮algebraMap L T t⟯ (Set.range (algebraMap L T))
    rw [← h1, Algebra.top_toSubmodule] at h2
    rw [h2, Submodule.span_le]
    intro x hx
    obtain ⟨a, rfl⟩ : x ∈ MonoidHom.mrange (algebraMap L T) := Submonoid.closure_le.2 le_rfl hx
    have hmap (c : L) (hc : c ∈ k⟮t⟯) : algebraMap L T c ∈ k'⟮algebraMap L T t⟯ := by
      have : k⟮t⟯ ≤ (k'⟮algebraMap L T t⟯.restrictScalars k).comap (IsScalarTower.toAlgHom k L T) :=
        IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self k' _)
      exact this hc
    clear hx
    induction b.mem_span a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have := Submodule.smul_mem _ (⟨_, hmap c c.2⟩ : k'⟮algebraMap L T t⟯) hx
      exact (map_mul (algebraMap L T) (c : L) x).symm ▸ this
end

theorem trdeg_of_isCurve {k F : Type} [Field k] [Field F] [Algebra k F] (h : IsCurve k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨t, ht, _⟩ := h.finite
  rw [← trdeg_add_eq k k⟮t⟯, trdeg_eq_zero (R := k⟮t⟯), add_zero, ← (RatFunc.algEquivOfTranscendental t ht).trdeg_eq,
    ← trdeg_add_eq k k[X], Polynomial.trdeg_of_isDomain]
  haveI := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors k[X])
  rw [trdeg_eq_zero, add_zero]

theorem ex (k F k' : Type) [Field k] [Field F] [Field k'] [Algebra k F] [Algebra k k'] (h : IsCurve k F) :
    ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (i : F →+* F'), IsConstExt k F k' F' i := by
  obtain ⟨t, ht, _⟩ := h.finite
  let T := AlgebraicClosure (RatFunc k')
  let x : T := algebraMap (RatFunc k') T RatFunc.X
  have hx : Transcendental k' x := (transcendental_algebraMap_iff (algebraMap (RatFunc k') T).injective).2 RatFunc.transcendental_X
  letI := (Polynomial.aeval (R := k) t).toAlgebra
  letI : Algebra k[X] T := ((Polynomial.aeval (R := k') x).toRingHom.comp (Polynomial.mapRingHom (algebraMap k k'))).toAlgebra
  haveI : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 ht)
  haveI : FaithfulSMul k[X] T := (faithfulSMul_iff_algebraMap_injective ..).2
    ((transcendental_iff_injective.1 hx).comp (Polynomial.map_injective _ (algebraMap k k').injective))
  haveI := alg_of_trdeg (trdeg_of_isCurve h) ht
  let j : F →ₐ[k[X]] T := IsAlgClosed.lift
  have hj (p : k[X]) : j (Polynomial.aeval t p) = Polynomial.aeval x (p.map (algebraMap k k')) := j.commutes p
  let F' := IntermediateField.adjoin k' (Set.range j)
  let i : F →+* F' := j.toRingHom.codRestrict F' fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  refine ⟨F', inferInstance, inferInstance, i, fun a => Subtype.ext ?_, ⟨t, ?_⟩, ?_⟩
  · change j _ = _
    simpa using hj (Polynomial.C a)
  · rw [← transcendental_algebraMap_iff (algebraMap F' T).injective]
    convert hx using 1
    change j _ = _
    simpa using hj Polynomial.X
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

end SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces

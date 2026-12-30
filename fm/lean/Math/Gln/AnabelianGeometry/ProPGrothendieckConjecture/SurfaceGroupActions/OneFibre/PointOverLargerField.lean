import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.ConjugatePoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open Classical
open Polynomial in
theorem exists_conj_of_eqOn_invariants {G R E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [Field E] [CharZero E]
    (a : G → R →+* R) (am : ∀ s u x, a s (a u x) = a (s * u) x) (a1 : ∀ x, a 1 x = x) (op : ∀ x, IsOpen {s | a s x = x})
    (φ ψ : R →+* E) (h : ∀ x, (∀ s, a s x = x) → ψ x = φ x) : ∃ s, ∀ x, ψ x = φ (a s x) := by
  have lc : ∀ x, IsLocallyConstant fun s => a s x := fun x => (IsLocallyConstant.iff_exists_open _).2 fun s =>
    ⟨(fun u => s⁻¹ * u) ⁻¹' {s | a s x = x}, (op x).preimage (continuous_const.mul continuous_id), by simp [a1], fun u o => by
      have o : a (s⁻¹ * u) x = x := o
      conv_rhs => rw [← o, am, mul_inv_cancel_left]⟩
  have fin : ∀ x : R, (Set.range fun s => a s x).Finite := fun x => (lc x).range_finite
  let Z : R → Set G := fun x => {s | ψ x = φ (a s x)}
  have ne : ∀ x, (Z x).Nonempty := fun x => by
    let P : R[X] := ∏ y ∈ (fin x).toFinset, (X - C y)
    have st : ∀ s, ∀ y ∈ (fin x).toFinset, a s y ∈ (fin x).toFinset := fun s y m => by
      rw [Set.Finite.mem_toFinset] at m ⊢
      obtain ⟨u, rfl⟩ := m; exact ⟨s * u, (am ..).symm⟩
    have inv : ∀ s, P.map (a s) = P := fun s => by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Finset.prod_nbij' (a s) (a s⁻¹) (st s) (st s⁻¹) (fun y _ => by rw [am, inv_mul_cancel, a1]) (fun y _ => by rw [am, mul_inv_cancel, a1]) fun _ _ => rfl
    have e : P.map ψ = P.map φ := by
      ext i
      rw [coeff_map, coeff_map]
      refine h _ fun s => ?_
      have := congrArg (fun Q : R[X] => Q.coeff i) (inv s)
      simp only [coeff_map] at this
      exact this
    have e := congrArg (eval (ψ x)) e
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at e
    rw [Finset.prod_eq_zero (f := fun y => ψ x - ψ y) (i := x) ((fin x).mem_toFinset.2 ⟨1, a1 x⟩) (sub_self _)] at e
    obtain ⟨y, m, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
    obtain ⟨s, rfl⟩ := (fin x).mem_toFinset.1 m
    exact ⟨s, sub_eq_zero.1 e⟩
  have cl : ∀ x, IsClosed (Z x) := fun x => ⟨lc x {y | ψ x = φ y}ᶜ⟩
  have di : Directed (· ⊇ ·) Z := fun x y => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).exists_notMem_finite
      ((fin x).image2 (fun u v => -(ψ x - φ u) / (ψ y - φ v)) (fin y))
    have k : ∀ s ∈ Z (x + n * y), s ∈ Z x ∧ s ∈ Z y := fun s m => by
      have m : ψ (x + n * y) = φ (a s (x + n * y)) := m
      simp only [map_add, map_mul, map_natCast] at m
      have o : ψ y = φ (a s y) := by
        by_contra o
        refine hn ⟨_, ⟨s, rfl⟩, _, ⟨s, rfl⟩, ?_⟩
        simp only
        rw [div_eq_iff (sub_ne_zero.2 o)]; linear_combination -m
      rw [o] at m
      exact ⟨add_right_cancel m, o⟩
    exact ⟨x + n * y, fun s m => (k s m).1, fun s m => (k s m).2⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z di ne (fun x => (cl x).isCompact) cl
  exact ⟨s, fun x => Set.mem_iInter.1 hs x⟩
theorem exists_ringHom_extend_of_isAlgebraic₃ {A B L : Type} [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B] [Algebra.IsAlgebraic A B]
    (hf : Function.Injective (algebraMap A B)) (x : A →+* L) (hx : Function.Injective x) : ∃ y : B →+* L, ∀ a, y (algebraMap A B a) = x a := by
  let _ := x.toAlgebra
  have := hf.isDomain
  have := (faithfulSMul_iff_algebraMap_injective A B).2 hf
  have := (faithfulSMul_iff_algebraMap_injective A L).2 hx
  let y : B →ₐ[A] L := IsAlgClosed.lift
  exact ⟨y, y.commutes⟩
theorem exists_ringHom_extend_of_isIntegral₂ {A B L : Type} [CommRing A] [CommRing B] [Field L] [IsAlgClosed L] (f : A →+* B) (hf : Function.Injective f) (hi : f.IsIntegral) (x : A →+* L) :
    ∃ y : B →+* L, ∀ a, y (f a) = x a := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker x) ⊥ fun a ha => by
    have : a = 0 := hf (ha.trans (map_zero f).symm)
    simp [this]
  have : Q.LiesOver (RingHom.ker x) := ⟨hc.symm⟩
  have : Algebra.IsIntegral (A ⧸ RingHom.ker x) (B ⧸ Q) := Algebra.IsIntegral.tower_top A
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker x) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  obtain ⟨y, hy⟩ := exists_ringHom_extend_of_isAlgebraic₃ (A := A ⧸ RingHom.ker x) (B := B ⧸ Q) (FaithfulSMul.algebraMap_injective _ _) x.kerLift x.kerLift_injective
  exact ⟨y.comp (Ideal.Quotient.mk Q), fun a => hy (Ideal.Quotient.mk _ a)⟩
open ProPGrothendieck.SurfaceActionLimitTower.M MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {K N L Ω : Type} [Field K] [Field N] [Algebra K N] [Field L] [Field Ω] [Algebra L Ω] {d : ℕ} {t : Fin d → N} {T : Fin d → Ω}
theorem map_mem_integralElements_of_map_generators (s : N →+* Ω) (σ : K → L) (h : ∀ i, s (t i) = T i) (hc : ∀ c, s (algebraMap K N c) = algebraMap L Ω (σ c)) :
    ∀ a ∈ CoordinateIntegralClosure K t, s a ∈ CoordinateIntegralClosure L T := fun a ha => by
  have st : ∀ z ∈ Algebra.adjoin K (Set.range t), s z ∈ Algebra.adjoin L (Set.range T) := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; rw [h]; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c => rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  have ha : IsIntegral (Algebra.adjoin K (Set.range t)) a := ha
  exact ha.map_of_comp_eq (s.restrict _ _ st) s (RingHom.ext fun _ => rfl)
variable [IsAlgClosed L] [CharZero L] [IsAlgClosed Ω]
theorem exists_embedding_point_over_closed_field [IsAlgClosed N] (ht : IsTranscendenceBasis K t) (hT : AlgebraicIndependent L T) (x : CoordinateIntegralClosure K t →+* L) : ∃ (i : N →+* Ω) (y : RationalPoints₂ L T), (∀ l, i (t l) = T l) ∧
    (∀ c, i (algebraMap K N c) = algebraMap L Ω (x (algebraMap K _ c))) ∧ ∀ (a : CoordinateIntegralClosure K t) (b : CoordinateIntegralClosure L T), b.1 = i a → y b = x a := by
  let κ : K →+* L := x.comp (algebraMap K _)
  have := ht.isAlgebraic
  obtain ⟨i, hi⟩ := exists_ringHom_extend_of_isAlgebraic₃ (A := Algebra.adjoin K (Set.range t)) (B := N) Subtype.val_injective
    ((aeval T : _ →ₐ[L] Ω).toRingHom.comp ((map κ).comp ht.1.aevalEquiv.symm.toRingEquiv.toRingHom))
    fun _ _ e => ht.1.aevalEquiv.symm.injective (map_injective κ κ.injective (hT e))
  have hi : ∀ f, i (aeval t f) = aeval T (map κ f) := fun f => by
    rw [← ht.1.algebraMap_aevalEquiv, hi]; simp
  have h1 : ∀ l, i (t l) = T l := fun l => by simpa using hi (X l)
  have h2 : ∀ c, i (algebraMap K N c) = algebraMap L Ω (κ c) := fun c => by simpa using hi (C c)
  obtain ⟨y, -, hy⟩ := exists_algHom_vanishing_with_values (tA L T) (isIntegral_aeval_tA hT) ⊥ (fun l => x (tA K t l)) (fun f hf => by
    have : f = 0 := injective_aeval_tA hT (by simpa using hf)
    simp [this])
  let r : CoordinateIntegralClosure K t →+* CoordinateIntegralClosure L T := i.restrict _ _ (map_mem_integralElements_of_map_generators i κ h1 h2)
  let F := IntermediateField.adjoin K (Set.range t)
  have : Algebra.IsAlgebraic F N := ht.isAlgebraic_field
  have : CharZero K := κ.charZero
  have : CharZero F := algebraRat.charZero F
  have : IsAlgClosure F N := ⟨inferInstance, inferInstance⟩
  have : IsGalois F N := inferInstance
  have : IsIntegrallyClosed (Algebra.adjoin K (Set.range t)) := IsIntegrallyClosed.of_equiv ht.1.aevalEquiv.toRingEquiv
  have f : ∀ (s : N ≃ₐ[F] N) i, s (t i) = t i := fun s i => s.commutes ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have E : x.comp (aeval (tA K t) : _ →ₐ[K] _).toRingHom = (y.toRingHom.comp r).comp (aeval (tA K t) : _ →ₐ[K] _).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by
      have : r (algebraMap K _ c) = algebraMap L _ (κ c) := Subtype.ext (h2 c)
      simp [this, κ]) fun l => by
      have : r (tA K t l) = tA L T l := Subtype.ext (h1 l)
      simp [this, hy]
  obtain ⟨s, hs⟩ := ProPGrothendieck.SurfaceActionLimitTower.A.homs_conjugate_of_agree_on_invariants (K := F) (CoordinateIntegralClosure K t).toSubring
    (fun s => map_mem_coordinateIntegralClosure_of_semilinear (s : N →+* N) id (f s) fun c => (s.restrictScalars K).commutes c) (y.toRingHom.comp r) x fun a ha => by
      obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a.1).2 ha
      have i : IsIntegral (Algebra.adjoin K (Set.range t)) a.1 := a.2
      rw [← hz, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F N).injective] at i
      obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
      obtain ⟨g, rfl⟩ := ht.1.aevalEquiv.surjective w
      have : a = aeval (tA K t) g := Subtype.ext (by
        rw [← hz, ← hw, val_aeval_tA, ← ht.1.algebraMap_aevalEquiv]; rfl)
      rw [this]; exact RingHom.congr_fun E g
  refine ⟨i.comp (s : N →+* N), y, fun l => (congrArg i (f s l)).trans (h1 l), fun c => (congrArg i ((s.restrictScalars K).commutes c)).trans (h2 c), fun a b e => ?_⟩
  exact (congrArg y (Subtype.ext e)).trans (hs a).symm
theorem exists_point_over_larger_constant_field (ht : IsTranscendenceBasis K t) (hT : AlgebraicIndependent L T) (x : CoordinateIntegralClosure K t →+* L) : ∃ (i : N →+* Ω) (y : RationalPoints₂ L T), (∀ l, i (t l) = T l) ∧
    (∀ c, i (algebraMap K N c) = algebraMap L Ω (x (algebraMap K _ c))) ∧ ∀ (a : CoordinateIntegralClosure K t) (b : CoordinateIntegralClosure L T), b.1 = i a → y b = x a := by
  let M := AlgebraicClosure N
  have hu : IsTranscendenceBasis K (algebraMap N M ∘ t) := ht.algebraMap_comp
  let r : CoordinateIntegralClosure K t →+* CoordinateIntegralClosure K (algebraMap N M ∘ t) := (algebraMap N M).restrict _ _
    (map_mem_integralElements_of_map_generators (algebraMap N M) id (fun _ => rfl) fun c => (IsScalarTower.algebraMap_apply K N M c).symm)
  have rc : ∀ c, r (algebraMap K _ c) = algebraMap K _ c := fun c => Subtype.ext (IsScalarTower.algebraMap_apply K N M c).symm
  have E : r.comp (aeval (tA K t) : _ →ₐ[K] _).toRingHom = (aeval (tA K (algebraMap N M ∘ t)) : _ →ₐ[K] _).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [rc]) fun l => by simp; rfl
  obtain ⟨x', hx⟩ := exists_ringHom_extend_of_isIntegral₂ r (fun a b e => Subtype.ext ((algebraMap N M).injective (congrArg Subtype.val e)))
    (RingHom.IsIntegral.tower_top _ _ (E ▸ isIntegral_aeval_tA hu.1)) x
  obtain ⟨i, y, h1, h2, h3⟩ := exists_embedding_point_over_closed_field hu hT x'
  refine ⟨i.comp (algebraMap N M), y, h1, fun c => ?_, fun a b e => (h3 (r a) b e).trans (hx a)⟩
  rw [← hx, rc, ← h2, IsScalarTower.algebraMap_apply K N M]; rfl
end ProPGrothendieck.OpenSubgroupCriterionThirdCase

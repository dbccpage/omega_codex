import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.CoordinateFunction
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.CoordinateRing₂
open HE LocalSystemEquidistribution TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints FrobeniusPower CoordinateFunction SpecializationOpenStabilizer GeometricEquivalenceCharacter
variable {ka kb ka' K A : Type} [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb] [IsAlgClosure ka kb]
  [CommRing A] [IsDomain A] [Algebra ka' A] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} {j : kb →ₐ[ka] Cl K} {c : ℕ} {t : Fin C.m → A} {E : FractionFieldClosure A ≃+* Cl K}
variable (ka' C S j c t E) in
structure CoordinateRingData : Prop where
  ok : IsAdmissibleCurveCoordinates C ka S
  hc : 1 ≤ c
  fin : Finite ka'
  hq : Nat.card ka' = C.p ^ (C.f * c)
  hk : ∀ k, E (algebraMap A _ (algebraMap ka' A k)) = j (algebraMap ka' kb k)
  ht : ∀ i, E (algebraMap A _ (t i)) = algebraMap K _ (C.t i)
  ad : Algebra.adjoin ka' (Set.range t) = ⊤
variable (H : CoordinateRingData ka' C S j c t E)
include H
omit [IsAlgClosure ka kb] in
theorem CoordinateRingData.ev (v : MvPolynomial (Fin C.m) ka) : E (algebraMap A _ (v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t)) = algebraMap K _ (aeval C.t v) := by
  induction v using MvPolynomial.induction_on with
  | C a => simp [H.hk, ← IsScalarTower.algebraMap_apply ka]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i hp => simp only [eval₂_mul, map_mul, hp, eval₂_X, aeval_X, H.ht]
omit [IsAlgClosure ka kb] [Algebra ka ka'] [IsScalarTower ka ka' kb] in
theorem CoordinateRingData.ind (T : Subring A) (h1 : ∀ k, algebraMap ka' A k ∈ T) (h2 : ∀ i, t i ∈ T) (a : A) : a ∈ T := by
  have : a ∈ Algebra.adjoin ka' (Set.range t) := H.ad ▸ trivial
  induction this using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h2 i
  | algebraMap k => exact h1 k
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
omit [IsAlgClosure ka kb] in
theorem CoordinateRingData.grp : ∃ i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c, ∀ g x, (i g).1 (E x) = E (g x) := by
  have := H.fin
  have fx := fun x => frobenius_fixed_iff_mem_range H.ok H.hc H.hq (j.toRingHom.comp (algebraMap ka' kb)) (x := x)
  have h1 : ∀ g : FractionFieldGaloisGroup A, ∃ γ : ConstantExtensionFixingSubgroup C c, ∀ x, γ.1 (E x) = E (g x) := fun g => by
    let σ := E.symm.trans (g.toRingEquiv.trans E)
    have e : ∀ x, σ (E x) = E (g x) := fun x => by simp [σ]
    refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ) fun x => ?_, (mem_fixingSubgroup_iff _).2 fun x hx => ?_⟩, e⟩
    · by_cases hx : x = 0
      · simp [hx]
      obtain ⟨b, c, h1, h2⟩ := frac H.ok x hx
      rw [(eq_div_iff h1).2 h2, map_div₀, map_div₀, ← H.ev, ← H.ev, e, e, galois_apply_algebraMap, galois_apply_algebraMap]
    · obtain ⟨k, rfl⟩ := (fx x).1 hx
      show σ (j _) = j _
      rw [← H.hk, e, galois_apply_algebraMap]
  have h2 : ∀ γ : ConstantExtensionFixingSubgroup C c, ∃ g : FractionFieldGaloisGroup A, ∀ x, γ.1 (E x) = E (g x) := fun γ => by
    let σ := E.trans (γ.1.toRingEquiv.trans E.symm)
    have e : ∀ x, γ.1 (E x) = E (σ x) := fun x => by simp [σ]
    refine ⟨CliffordClosureAutomorphism.mkG σ (H.ind (RingHom.eqLocus (σ.toRingHom.comp (algebraMap A _)) (algebraMap A _)) (fun k => E.injective ((e _).symm.trans ?_)) fun k => E.injective ((e _).symm.trans ?_)), e⟩
    · rw [H.hk]; exact (mem_fixingSubgroup_iff _).1 γ.2 _ ((fx _).2 ⟨k, rfl⟩)
    · rw [H.ht, AlgEquiv.commutes]
  choose u hu using h1
  choose w hw using h2
  have ex : ∀ γ γ' : ConstantExtensionFixingSubgroup C c, (∀ x, γ.1 (E x) = γ'.1 (E x)) → γ = γ' := fun _ _ e => Subtype.ext (AlgEquiv.ext (E.surjective.forall.2 e))
  let i : FractionFieldGaloisGroup A ≃* ConstantExtensionFixingSubgroup C c := ⟨⟨u, w, fun g => AlgEquiv.ext fun x => E.injective (by rw [← hw, hu]), fun γ => ex _ _ fun x => by rw [hu, hw]⟩,
    fun a b => ex _ _ fun x => by simp [hu]⟩
  refine ⟨⟨i, Continuous.subtype_mk (CoordinateFunction.cont ((ConstantExtensionFixingSubgroup C c).subtype.comp i.toMonoidHom) (E.surjective.forall.2 fun x => ?_)) _, CoordinateFunction.cont i.symm.toMonoidHom fun x => ?_⟩, hu⟩
  · convert stab_open (K := FractionRing A) x using 3 with g
    rw [← E.injective.eq_iff, ← hu]; rfl
  · convert (stab_open (K := K) (E x)).preimage (continuous_subtype_val (p := (· ∈ ConstantExtensionFixingSubgroup C c))) using 1
    ext γ
    show w γ x = x ↔ γ.1 (E x) = E x
    rw [hw, E.injective.eq_iff]
omit [Algebra ka ka'] [IsScalarTower ka ka' kb] in
theorem CoordinateRingData.dg {g : FractionFieldGaloisGroup A} {γ : GK K} (e : ∀ x, γ (E x) = E (g x)) {N : ℕ} (hN : N ≠ 0) : (∀ x : FractionFieldClosure A, IsOfFinOrder x → g x = x ^ N) ↔ ∀ x ∈ kSet (K := K) C.p, γ x = x ^ N := by
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  refine ⟨fun h => E.surjective.forall.2 fun x ⟨n, a, b⟩ => ?_, fun h x hx => E.injective ?_⟩
  · by_cases h0 : x = 0
    · simp [h0, hN]
    have := Nat.one_lt_pow (n := n) (by omega) H.ok.1.one_lt
    rw [e, h x (isOfFinOrder_iff_pow_eq_one.2 ⟨C.p ^ n - 1, by omega, mul_right_cancel₀ h0 (E.injective ?_)⟩), map_pow]
    rw [← pow_succ, Nat.sub_add_cancel this.le, map_pow, b, one_mul]
  · obtain ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    rw [← e, map_pow]
    exact h _ ((jr H.ok j).2 (rt j.toRingHom (N := n + 1) (by omega) (IsAlgClosed.splits _) (by rw [← map_pow, pow_succ, b, one_mul])))
omit H
theorem ex (h : IsAdmissibleCurveCoordinates C ka S) (hc : 1 ≤ c) (hq : Nat.card ka' = C.p ^ (C.f * c)) [Finite ka'] (ι : A →+* Cl K) (hι : Function.Injective ι) (hk : ∀ k, ι (algebraMap ka' A k) = j (algebraMap ka' kb k))
    (ht : ∀ i, ι (t i) = algebraMap K _ (C.t i)) (ad : Algebra.adjoin ka' (Set.range t) = ⊤) (hK : ∀ P : MvPolynomial (Fin C.m) ka, ∃ a, ι a = algebraMap K _ (aeval C.t P)) :
    ∃ E, CoordinateRingData ka' C S j c t E := by
  let φ : FractionRing A →+* Cl K := IsFractionRing.lift hι
  have h1 : ∀ x : K, ∃ y, φ y = algebraMap K _ x := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨b, c, h1, h2⟩ := frac h x hx
    obtain ⟨b', e⟩ := hK b
    obtain ⟨c', e'⟩ := hK c
    exact ⟨algebraMap A _ b' / algebraMap A _ c', by rw [(eq_div_iff h1).2 h2]; simp [φ, e, e']⟩
  choose u hu using h1
  let _ : Algebra K (FractionRing A) := RingHom.toAlgebra ⟨⟨⟨u, φ.injective (by simp [hu])⟩, fun a b => φ.injective (by simp [hu])⟩, φ.injective (by simp [hu]), fun a b => φ.injective (by simp [hu])⟩
  let _ := φ.toAlgebra
  have : IsScalarTower K (FractionRing A) (Cl K) := .of_algebraMap_eq fun x => (hu x).symm
  have : IsAlgClosure (FractionRing A) (Cl K) := ⟨inferInstance, .tower_top _ (K := K)⟩
  let E := IsAlgClosure.equiv (FractionRing A) (FractionFieldClosure A) (Cl K)
  have e : ∀ a, E.toRingEquiv (algebraMap A _ a) = ι a := fun a => by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A)]
    exact (E.commutes _).trans (IsFractionRing.lift_algebraMap hι a)
  exact ⟨E.toRingEquiv, h, hc, inferInstance, hq, fun k => (e _).trans (hk k), fun k => (e _).trans (ht k), ad⟩
end PadicSections.G.FunctionFieldLanglands.CoordinateRing₂

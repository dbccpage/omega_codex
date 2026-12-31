import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity

theorem exists_over {S T R : Type} [CommRing S] [CommRing T] [CommRing R] [IsDomain S] [IsIntegrallyClosed S]
    [IsDomain T] [IsDomain R] (ι : S →+* T) (hι : Function.Injective ι) (hfin : ι.Finite) (φ : S →+* R)
    (P : Ideal T) [P.IsPrime] (hP : RingHom.ker φ ≤ P.comap ι) :
    ∃ ψ : T →+* AlgebraicClosure (FractionRing R),
      (∀ x, ψ (ι x) = algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) (φ x))) ∧ RingHom.ker ψ ≤ P := by
  let K := FractionRing R
  let f : S →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp ((algebraMap R K).comp φ)
  let _ : Algebra S T := ι.toAlgebra
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2 hι
  have : Module.Finite S T := hfin
  have : Algebra.IsIntegral S T := Algebra.IsIntegral.of_finite S T
  have hker : RingHom.ker f = RingHom.ker φ := by
    ext x
    simp [f, RingHom.mem_ker, map_eq_zero_iff _ (IsFractionRing.injective R K)]
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  have : P.LiesOver (P.under S) := ⟨rfl⟩
  obtain ⟨Q, hQP, hQ, hQp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := P.under S) P (hker.le.trans hP)
  have := hQ
  have := hQp
  let _ : Algebra (S ⧸ p) (AlgebraicClosure K) := (RingHom.kerLift f).toAlgebra
  have : IsDomain (T ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (S ⧸ p) := Ideal.Quotient.isDomain p
  have hinjK : Function.Injective (algebraMap (S ⧸ p) (AlgebraicClosure K)) := RingHom.kerLift_injective f
  have hinjT : Function.Injective (algebraMap (S ⧸ p) (T ⧸ Q)) :=
    FaithfulSMul.algebraMap_injective (S ⧸ p) (T ⧸ Q)
  have : Algebra.IsIntegral (S ⧸ p) (T ⧸ Q) := Algebra.IsIntegral.tower_top S
  have : Algebra.IsAlgebraic (S ⧸ p) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (S ⧸ p) (T ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  have : FaithfulSMul (S ⧸ p) (AlgebraicClosure K) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjK
  have : Module.IsTorsionFree (S ⧸ p) (AlgebraicClosure K) := FaithfulSMul.to_isTorsionFree _ _
  let ψ : T ⧸ Q →ₐ[S ⧸ p] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun x => ψ.commutes (Ideal.Quotient.mk p x), fun t ht => hQP ?_⟩
  have hb : RingHom.ker ψ.toRingHom = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := S ⧸ p) (eq_bot_iff.2 fun y hy => Ideal.mem_bot.2 ?_)
    have hy' : ψ (algebraMap (S ⧸ p) (T ⧸ Q) y) = 0 := hy
    rw [ψ.commutes] at hy'
    exact (map_eq_zero_iff _ hinjK).1 hy'
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.injective_iff_ker_eq_bot _).2 hb (by simpa using ht))

theorem exists_normal {S T R : Type} [CommRing S] [CommRing T] [CommRing R] [IsDomain S] [IsIntegrallyClosed S]
    [IsDomain T] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R]
    (ι : S →+* T) (hι : Function.Injective ι) (hfin : ι.Finite) (φ : S →+* R) (hφ : φ.Finite)
    (P : Ideal T) [P.IsPrime] (hP : RingHom.ker φ ≤ P.comap ι) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsIntegrallyClosed Λ) (_ : Algebra R Λ),
      Function.Injective (algebraMap R Λ) ∧ Module.Finite R Λ ∧
      ∃ s : T →+* Λ, (∀ x, s (ι x) = algebraMap R Λ (φ x)) ∧ ∃ Q : Ideal Λ, Q.IsPrime ∧ Q.comap s = P := by
  obtain ⟨ψ, hψ, hk⟩ := exists_over ι hι hfin φ P hP
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hint : ∀ t, IsIntegral R (ψ t) := fun t => by
    let _ : Algebra S T := ι.toAlgebra
    have : Module.Finite S T := hfin
    obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := S) t
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap R (AlgebraicClosure K)).comp φ = ψ.comp ι := RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hψ]
      exact IsScalarTower.algebraMap_apply R K (AlgebraicClosure K) _
    rw [e, ← Polynomial.hom_eval₂]
    exact (congrArg ψ hq0).trans (map_zero ψ)
  obtain ⟨g, hg⟩ : ∃ g : Finset T, ∀ t, ∃ a : T → S, t = ∑ i ∈ g, ι (a i) * i := by
    let _ : Algebra S T := ι.toAlgebra
    have : Module.Finite S T := hfin
    obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := T)
    refine ⟨g, fun t => ?_⟩
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 (hg ▸ Submodule.mem_top : t ∈ Submodule.span S (g : Set T))
    exact ⟨a, ha.symm⟩
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (ψ '' g)
  have : FiniteDimensional K L := by
    have : Finite (ψ '' (g : Set T)) := (g.finite_toSet.image ψ).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hL : ∀ t, ψ t ∈ L := fun t => by
    obtain ⟨a, rfl⟩ := hg t
    rw [map_sum]
    refine sum_mem fun i hi => ?_
    rw [map_mul, hψ]
    exact mul_mem (L.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩)
  let Λ := integralClosure R L
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let s0 : T →+* L := ψ.codRestrict L.toSubfield.toSubring hL
  have hs : ∀ t, s0 t ∈ Λ := fun t => (isIntegral_algHom_iff (L.val.restrictScalars R) Subtype.val_injective).1 (hint t)
  let s : T →+* Λ := s0.codRestrict Λ.toSubring hs
  have hsι : ∀ x, s (ι x) = algebraMap R Λ (φ x) := fun x => Subtype.ext (Subtype.ext ((hψ x).trans
    (IsScalarTower.algebraMap_apply R K (AlgebraicClosure K) _).symm))
  have hΛ : Module.Finite R Λ := IsIntegralClosure.finite R K L Λ
  refine ⟨Λ, inferInstance, inferInstance, integralClosure.isIntegrallyClosedOfFiniteExtension K, inferInstance,
    fun a b h => hinj (congrArg Subtype.val h), hΛ, s, hsι, ?_⟩
  have hsfin : s.IsIntegral := by
    refine RingHom.IsIntegral.tower_top ι s ?_
    rw [show s.comp ι = (algebraMap R Λ).comp φ from RingHom.ext hsι]
    exact (RingHom.Finite.comp (RingHom.finite_algebraMap.2 hΛ) hφ).to_isIntegral
  let _ : Algebra T Λ := s.toAlgebra
  have : Algebra.IsIntegral T Λ := ⟨hsfin⟩
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Λ) P ⊥ (fun t ht => hk (by
    have h0 : s t = 0 := Ideal.mem_bot.1 ht
    exact congrArg (fun z : Λ => ((z : L) : AlgebraicClosure K)) h0))
  exact ⟨Q, hQ, hQP⟩

end ArtinGaloisProofs.SliceExistenceAndDensity

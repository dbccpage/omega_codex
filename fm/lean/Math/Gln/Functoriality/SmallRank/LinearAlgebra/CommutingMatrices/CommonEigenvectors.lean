import Mathlib
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeStatement
section
open scoped TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.CommonEigenvectorReduction

theorem eigenvector (O B : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing B] [Algebra O B]
    [Module.Finite O B] (r : ℕ) (M : B →ₐ[O] Matrix (Fin r) (Fin r) O) (hM : Function.Injective M)
    (τ : O →+* ℂ) (hτ : Function.Injective τ) (θ : B →+* ℂ) (hθ : ∀ o, θ (algebraMap O B o) = τ o) :
    ∃ w : Fin r → ℂ, w ≠ 0 ∧ ∀ b, (M b).map τ *ᵥ w = θ b • w := by
  let _ : Algebra O ℂ := τ.toAlgebra
  have hal : ∀ o, algebraMap O ℂ o = τ o := fun _ => rfl
  have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective O ℂ).2 hτ
  have : Module.IsTorsionFree O ℂ := inferInstance
  have : Module.Flat O ℂ := inferInstance
  let θa : B →ₐ[O] ℂ := { θ with commutes' := hθ }
  let χ : ℂ ⊗[O] B →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) θa (fun _ _ => Commute.all _ _)
  let ρ : ℂ ⊗[O] B →ₐ[ℂ] ℂ ⊗[O] Matrix (Fin r) (Fin r) O := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) M
  let φ : ℂ ⊗[O] B →+* Matrix (Fin r) (Fin r) ℂ :=
    ((matrixEquivTensor (Fin r) O ℂ).symm.toRingEquiv.toRingHom).comp ρ.toRingHom
  have hρ : Function.Injective ρ := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) M.toLinearMap hM
    exact this
  have hφ : Function.Injective φ := (matrixEquivTensor (Fin r) O ℂ).symm.injective.comp hρ
  have h1 : ∀ b, φ (1 ⊗ₜ b) = (M b).map τ := by
    intro b
    simp [φ, ρ, matrixEquivTensor_apply_symm]
    rfl
  have h2 : ∀ z : ℂ, φ (z ⊗ₜ 1) = z • 1 := by
    intro z
    simp [φ, ρ, matrixEquivTensor_apply_symm]
  have : IsArtinianRing (ℂ ⊗[O] B) := IsArtinianRing.of_finite ℂ _
  have hmax : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨z ⊗ₜ 1, by simp [χ]⟩)
  have hmin : RingHom.ker χ ∈ (Module.annihilator (ℂ ⊗[O] B) (ℂ ⊗[O] B)).minimalPrimes := by
    refine ⟨⟨hmax.isPrime, ?_⟩, ?_⟩
    · intro a ha
      have h0 := Module.mem_annihilator.1 ha 1
      simp only [smul_eq_mul, mul_one] at h0
      simp [h0]
    · rintro p ⟨hp, -⟩ hle
      exact ((IsArtinianRing.isMaximal_of_isPrime p).eq_of_le hmax.ne_top hle).ge
  obtain ⟨-, x, hx⟩ := (isAssociatedPrime_iff (I := RingHom.ker χ)).1
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes (ℂ ⊗[O] B) (ℂ ⊗[O] B) hmin)
  have hxm : ∀ a, χ a = 0 → a * x = 0 := by
    intro a ha
    have : a ∈ RingHom.ker χ := ha
    rw [hx] at this
    simpa using Submodule.mem_colon_singleton.1 this
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (1 : ℂ ⊗[O] B) ∈ RingHom.ker χ := by
      rw [hx]; simp [Submodule.mem_colon_singleton]
    exact one_ne_zero (α := ℂ) (by simp at this)
  have hφx : φ x ≠ 0 := fun h => hx0 (hφ (by simpa using h))
  obtain ⟨w', hw'⟩ : ∃ w', φ x *ᵥ w' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hφx (Matrix.mulVec_injective (funext fun w => by simpa using hc w))
  refine ⟨_, hw', fun b => ?_⟩
  have h3 : ((1 : ℂ) ⊗ₜ[O] b - (θ b) ⊗ₜ 1) * x = 0 := hxm _ (by simp [χ, θa])
  have h4 := congrArg φ h3
  rw [map_mul, map_sub, h1, h2, map_zero, sub_mul, sub_eq_zero] at h4
  rw [Matrix.mulVec_mulVec, h4]
  simp [Matrix.smul_mulVec]
end LocallySymmetricDeRham.CommonEigenvectorReduction
end
end
section
open scoped TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.CommonEigenvectorReduction

def scalarTorsionSubmodule (O T H : Type) [CommRing O] [IsDomain O] [CommRing T] [Algebra O T] [AddCommGroup H] [Module T H] [Module O H]
    [IsScalarTower O T H] : Submodule T H where
  carrier := {x | ∃ o : O, o ≠ 0 ∧ o • x = 0}
  zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨o, ho, h⟩ ⟨p, hp, k⟩
    refine ⟨o * p, mul_ne_zero ho hp, ?_⟩
    rw [smul_add, mul_comm o p, mul_smul, h, smul_zero, zero_add, mul_comm p o, mul_smul, k, smul_zero]
  smul_mem' := by
    rintro t a ⟨o, ho, h⟩
    exact ⟨o, ho, by rw [smul_comm, h, smul_zero]⟩

theorem matrices (O T H : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing T] [Algebra O T]
    [AddCommGroup H] [Module T H] [Module O H] [IsScalarTower O T H] [Module.Finite O H]
    (τ : O →+* ℂ) (hτ : Function.Injective τ) (θ : T →+* ℂ) (hθ : ∀ o, θ (algebraMap O T o) = τ o)
    (ht : ∀ t : T, (∀ y : H, ∃ o : O, o ≠ 0 ∧ o • (t • y) = 0) → θ t = 0) :
    ∃ (r : ℕ) (y : Fin r → H) (lam : Fin r → H →ₗ[O] O) (w : Fin r → ℂ), w ≠ 0 ∧
      (∀ i j, lam i (y j) = if i = j then 1 else 0) ∧
      ∀ t : T, ∃ m : Matrix (Fin r) (Fin r) O, m.map τ *ᵥ w = θ t • w ∧
        ∀ j, ∃ o : O, o ≠ 0 ∧ o • (t • y j - ∑ i, m i j • y i) = 0 := by
  let P := scalarTorsionSubmodule O T H
  let π : H →ₗ[O] H ⧸ P := P.mkQ.restrictScalars O
  have hπ : Function.Surjective π := P.mkQ_surjective
  have : Module.Finite O (H ⧸ P) := Module.Finite.of_surjective π hπ
  have : Module.IsTorsionFree O (H ⧸ P) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro o x h
    obtain ⟨x, rfl⟩ := hπ x
    by_cases ho : o = 0
    · exact Or.inl ho
    right
    rw [← map_smul] at h
    obtain ⟨p, hp, k⟩ : o • x ∈ P := (Submodule.Quotient.mk_eq_zero P).1 h
    exact (Submodule.Quotient.mk_eq_zero P).2 ⟨p * o, mul_ne_zero hp ho, by rw [mul_smul, k]⟩
  let b := Module.finBasis O (H ⧸ P)
  let M : T →ₐ[O] Matrix _ _ O := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul O O (H ⧸ P))
  have hMs : ∀ t j, t • b j = ∑ i, M t i j • b i := by
    intro t j
    have := b.sum_repr (t • b j)
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, LinearMap.toMatrixAlgEquiv_apply]
  have hker : ∀ t, M t = 0 → θ t = 0 := by
    intro t h
    refine ht t fun y => ?_
    have h0 : ∀ f : H ⧸ P, t • f = 0 := by
      intro f
      have := b.sum_repr f
      rw [← this, Finset.smul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_comm, hMs t j]
      simp [h]
    exact (Submodule.Quotient.mk_eq_zero P).1 (h0 (P.mkQ y))
  let K : Ideal T := RingHom.ker M
  let Mb : (T ⧸ K) →ₐ[O] Matrix _ _ O := Ideal.Quotient.liftₐ K M (fun a ha => ha)
  have hMb : Function.Injective Mb := by
    intro a c h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine Ideal.Quotient.eq.2 ?_
    change M (a - c) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have : Module.Finite O (T ⧸ K) := Module.Finite.of_injective Mb.toLinearMap hMb
  let θb : (T ⧸ K) →+* ℂ := Ideal.Quotient.lift K θ (fun a ha => hker a ha)
  obtain ⟨w, hw, he⟩ := eigenvector O (T ⧸ K) _ Mb hMb τ hτ θb (fun o => hθ o)
  refine ⟨_, fun j => Function.surjInv hπ (b j), fun i => (b.coord i).comp π, w, hw, ?_, fun t => ⟨M t, he (Ideal.Quotient.mk K t), fun j => ?_⟩⟩
  · intro i j
    simp [Function.surjInv_eq hπ, Finsupp.single_apply, eq_comm]
  · refine (show _ ∈ P from ?_)
    refine (Submodule.Quotient.mk_eq_zero P).1 ?_
    have hy : ∀ j, π (Function.surjInv hπ (b j)) = b j := fun j => Function.surjInv_eq hπ _
    have hs : ∀ x : H, π (t • x) = t • π x := fun _ => rfl
    change π _ = 0
    rw [map_sub, map_sum, hs, hy, hMs, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hy]
end LocallySymmetricDeRham.CommonEigenvectorReduction
end
end
section
open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.CommonEigenvectorReduction

theorem zero_of_scalar {I W : Type} [AddCommGroup W] [Module (MvPolynomial I ℂ) W] {z : ℂ} {v : W} (hz : z ≠ 0)
    (h : (C z : MvPolynomial I ℂ) • v = 0) : v = 0 := by
  have := congrArg (fun u => (C z⁻¹ : MvPolynomial I ℂ) • u) h
  simpa [smul_smul, ← C_mul, inv_mul_cancel₀ hz] using this

section
variable {O A I H : Type} [CommRing O] [CommRing A] [Algebra O A] [AddCommGroup H]
  [Module (MvPolynomial I A) H] [Module O H] [IsScalarTower O (MvPolynomial I A) H]
  {W : Type} [AddCommGroup W] [Module (MvPolynomial I ℂ) W] {σ : A →+* ℂ} {f : H →+ W}

theorem map_osmul (hf : ∀ (t : MvPolynomial I A) y, f (t • y) = MvPolynomial.map σ t • f y) (o : O) (y : H) :
    f (o • y) = (C (σ (algebraMap O A o)) : MvPolynomial I ℂ) • f y := by
  rw [← algebraMap_smul (MvPolynomial I A) o y, hf, MvPolynomial.algebraMap_apply, map_C]

theorem map_tors (hf : ∀ (t : MvPolynomial I A) y, f (t • y) = MvPolynomial.map σ t • f y) {o : O}
    (ho : σ (algebraMap O A o) ≠ 0) {x : H} (h : o • x = 0) : f x = 0 :=
  zero_of_scalar (I := I) ho (by rw [← map_osmul hf, h, map_zero])
end

theorem eigCore (O A I H : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing A] [Algebra O A]
    [AddCommGroup H] [Module (MvPolynomial I A) H] [Module O H] [IsScalarTower O (MvPolynomial I A) H]
    (V : (A →+* ℂ) → Type) [∀ σ, AddCommGroup (V σ)] [∀ σ, Module (MvPolynomial I ℂ) (V σ)] (Φ : ∀ σ, H →+ V σ)
    (hfin : Module.Finite O H)
    (hΦ : ∀ σ (t : MvPolynomial I A) y, Φ σ (t • y) = MvPolynomial.map σ t • Φ σ y)
    (τ : O →+* ℂ) (θ : MvPolynomial I A →+* ℂ) (hτ : Function.Injective τ)
    (hinj : ∀ (r : ℕ) (y : Fin r → H) (s : Fin r → ℂ), (∀ σ : A →+* ℂ, σ.comp (algebraMap O A) = τ →
      ∑ i, (C (s i) : MvPolynomial I ℂ) • Φ σ (y i) = 0) → ∀ lam : H →ₗ[O] O, ∑ i, s i * τ (lam (y i)) = 0)
    (hθ : ∀ o, θ (algebraMap _ _ o) = τ o)
    (ht : ∀ t : MvPolynomial I A, (∀ y : H, ∃ o : O, o ≠ 0 ∧ o • (t • y) = 0) → θ t = 0) :
    ∃ v : V (θ.comp C), v ≠ 0 ∧ ∀ t : MvPolynomial I ℂ,
      t • v = (C (aeval (fun i => θ (X i)) t) : MvPolynomial I ℂ) • v := by
  obtain ⟨r, y, lam, w, hw, hd, hm⟩ := matrices O (MvPolynomial I A) H τ hτ θ hθ ht
  obtain ⟨σ, hσ, hv⟩ : ∃ σ : A →+* ℂ, σ.comp (algebraMap O A) = τ ∧
      ∑ i, (C (w i) : MvPolynomial I ℂ) • Φ σ (y i) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hw (funext fun k => ?_)
    have := hinj r y w hc (lam k)
    simpa [hd, eq_comm] using this
  have hστ : ∀ o, σ (algebraMap O A o) = τ o := fun o => congrArg (fun g => g o) hσ
  generalize hvv : ∑ i, (C (w i) : MvPolynomial I ℂ) • Φ σ (y i) = v at hv
  have eig : ∀ t, MvPolynomial.map σ t • v = (C (θ t) : MvPolynomial I ℂ) • v := by
    intro t
    obtain ⟨m, hm1, hm2⟩ := hm t
    have e1 : ∀ j, MvPolynomial.map σ t • Φ σ (y j) = ∑ i, (C (τ (m i j)) : MvPolynomial I ℂ) • Φ σ (y i) := by
      intro j
      obtain ⟨o, ho, h⟩ := hm2 j
      have h0 := map_tors (hΦ σ) (by rw [hστ]; exact fun h => ho (hτ (by simpa using h))) h
      rw [map_sub, map_sum, hΦ, sub_eq_zero] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_osmul (hΦ σ), hστ]
    have e2 : ∀ i, ∑ j, τ (m i j) * w j = θ t * w i := fun i => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hm1 i
    rw [← hvv, Finset.smul_sum, Finset.smul_sum]
    calc ∑ j, MvPolynomial.map σ t • (C (w j) : MvPolynomial I ℂ) • Φ σ (y j)
        = ∑ j, ∑ i, (C (τ (m i j) * w j) : MvPolynomial I ℂ) • Φ σ (y i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_comm, e1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← C_mul, mul_comm]
      _ = ∑ i, ∑ j, (C (τ (m i j) * w j) : MvPolynomial I ℂ) • Φ σ (y i) := Finset.sum_comm
      _ = ∑ i, (C (θ t) : MvPolynomial I ℂ) • (C (w i) : MvPolynomial I ℂ) • Φ σ (y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_smul, ← map_sum, e2, C_mul, mul_smul]
  have hs : σ = θ.comp C := by
    ext a
    by_contra hne
    have h1 := eig (C a)
    rw [map_C, ← sub_eq_zero, ← sub_smul, ← C_sub] at h1
    exact hv (zero_of_scalar (sub_ne_zero.2 hne) h1)
  subst hs
  refine ⟨v, hv, fun t => ?_⟩
  induction t using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [add_smul, hp, hq, map_add, C_add, add_smul]
  | mul_X p i hp =>
    have h1 := eig (X i)
    rw [map_X] at h1
    rw [mul_smul, h1, smul_comm, hp, map_mul, aeval_X, C_mul, mul_comm (C _), mul_smul]

theorem redCore (O A I H : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing A] [Algebra O A]
    [AddCommGroup H] [Module (MvPolynomial I A) H] [Module O H] [IsScalarTower O (MvPolynomial I A) H]
    (V : (A →+* ℂ) → Type) [∀ σ, AddCommGroup (V σ)] [∀ σ, Module (MvPolynomial I ℂ) (V σ)] (Φ : ∀ σ, H →+ V σ)
    (hΦ : ∀ σ (t : MvPolynomial I A) y, Φ σ (t • y) = MvPolynomial.map σ t • Φ σ y)
    (Y : Type) (c : Y → MvPolynomial I A) (h1 : ∀ y, (∀ σ, Φ σ y = 0) → ∃ o : O, o ≠ 0 ∧ o • y = 0)
    (h2 : ∀ σ, ∃ s : Finset (V σ), (∀ v ∈ s, ∀ i, ∃ z : ℂ, MvPolynomial.map σ (c i) • v = (C z : MvPolynomial I ℂ) • v) ∧
      ∀ v, ∃ z : V σ → ℂ, v = ∑ w ∈ s, (C (z w) : MvPolynomial I ℂ) • w)
    (a : MvPolynomial I A) (ha : a ∈ Algebra.adjoin O (Set.range c)) (n : ℕ)
    (h3 : ∀ y : H, ∃ o : O, o ≠ 0 ∧ o • (a ^ n • y) = 0)
    (h4 : ∀ (σ : A →+* ℂ) (o : O), o ≠ 0 → σ (algebraMap O A o) ≠ 0)
    (h5 : ∀ σ (v : V σ), v ∈ Submodule.span (MvPolynomial I ℂ) (Set.range (Φ σ))) (y : H) :
    ∃ o : O, o ≠ 0 ∧ o • (a • y) = 0 := by
  refine h1 _ fun σ => ?_
  rw [hΦ]
  obtain ⟨s, hs, hsp⟩ := h2 σ
  have key : ∀ b ∈ Algebra.adjoin O (Set.range c), ∀ v ∈ s, ∃ z : ℂ,
      MvPolynomial.map σ b • v = (C z : MvPolynomial I ℂ) • v := by
    intro b hb v hv
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs v hv i
    | algebraMap o => exact ⟨σ (algebraMap O A o), by rw [MvPolynomial.algebraMap_apply, map_C]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, add_smul, hp, hq, C_add, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨q * p, by rw [map_mul, mul_smul, hq, smul_comm, hp, C_mul, mul_smul]⟩
  have kill : ∀ u : V σ, MvPolynomial.map σ (a ^ n) • u = 0 := by
    intro u
    induction h5 σ u using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y', rfl⟩ := hx
      obtain ⟨o, ho, h⟩ := h3 y'
      rw [← hΦ]
      exact map_tors (hΦ σ) (h4 σ o ho) h
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul t x _ hx => rw [smul_comm, hx, smul_zero]
  have ks : ∀ v ∈ s, MvPolynomial.map σ a • v = 0 := by
    intro v hv
    obtain ⟨z, hz⟩ := key a ha v hv
    by_cases hz0 : z = 0
    · simp [hz, hz0]
    have hpow : ∀ k : ℕ, MvPolynomial.map σ (a ^ k) • v = (C (z ^ k) : MvPolynomial I ℂ) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ a, map_mul, mul_smul, hz, smul_comm, ih, ← mul_smul, ← C_mul, pow_succ' z]
    have h0 := kill v
    rw [hpow] at h0
    have hv0 := zero_of_scalar (pow_ne_zero n hz0) h0
    simp [hv0]
  obtain ⟨z, hz⟩ := hsp (Φ σ y)
  rw [hz, Finset.smul_sum]
  exact Finset.sum_eq_zero fun w hw => by rw [smul_comm, ks w hw, smul_zero]
end LocallySymmetricDeRham.CommonEigenvectorReduction
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
def Tors (O : Type) [CommRing O] {H : Type} [AddCommGroup H] [Module O H] (x : H) : Prop := ∃ o : O, o ≠ 0 ∧ o • x = 0
def PtAlg : Prop := PointSeparatedAlgebra → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T H M X : Type) [CommRing T] [Algebra (OE E) T] [AddCommGroup H]
  [Module T H] [Module (OE E) H] [IsScalarTower (OE E) T H] [AddCommGroup M] [Module T M] (res : T →+* kl l) (c : X → T)
  (P : Submodule T H) (f : P →ₗ[T] M) (T₁ : CompleteNoetherianLocalAlgebra E) (ρ : T₁.R →+* AddMonoid.End M) (x : X → T₁.R),
  FiniteDimensional ℚ_[l] E → Module.Finite (OE E) H → (∀ o, res (algebraMap _ _ o) = rs E o) → (∀ t, ∃ o, res t = rs E o) →
  Function.Surjective f → (∀ y : P, Tors (OE E) y.1 → f y = 0) → Finite M → (∀ t, res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) →
  Function.Injective ρ → (∀ (o : OE E) y, ρ (algebraMap _ _ o) y = algebraMap (OE E) T o • y) → (∀ i y, ρ (x i) y = c i • y) →
  (∀ a ∈ Algebra.adjoin (OE E) (Set.range c), ∀ n : ℕ, (∀ y : H, Tors (OE E) (a ^ n • y)) → ∀ y : H, Tors (OE E) (a • y)) →
  ∃ (J : Type) (_ : Finite J) (θ : J → T →+* Ol l), (∀ j, (∀ o : OE E, (θ j (algebraMap _ _ o) : Ql l) = o) ∧
    (∀ t, residue _ (θ j t) = res t) ∧ ∀ t, (∀ y : H, Tors (OE E) (t • y)) → θ j t = 0) ∧ LocalGlobalTorsion.SatisfiesPointRelations T₁ x fun j i => θ j (c i)
def AllPhi (Q : ∀ (O A I H : Type) [CommRing O] [CommRing A] [Algebra O A] [AddCommGroup H] [Module (MvPolynomial I A) H] [Module O H]
    (V : (A →+* ℂ) → Type) [∀ σ, AddCommGroup (V σ)] [∀ σ, Module (MvPolynomial I ℂ) (V σ)], (∀ σ, H →+ V σ) → Prop) : Prop :=
  ∀ (O A I H : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing A] [Algebra O A] [AddCommGroup H]
    [Module (MvPolynomial I A) H] [Module O H] [IsScalarTower O (MvPolynomial I A) H] (V : (A →+* ℂ) → Type)
    [∀ σ, AddCommGroup (V σ)] [∀ σ, Module (MvPolynomial I ℂ) (V σ)] (Φ : ∀ σ, H →+ V σ), Module.Finite O H →
    (∀ σ (t : MvPolynomial I A) y, Φ σ (t • y) = MvPolynomial.map σ t • Φ σ y) → Q O A I H V Φ
def HeckePointHasEigenvector : Prop := AllPhi fun O A I H _ _ _ _ _ _ V _ _ Φ => ∀ (τ : O →+* ℂ) (θ : MvPolynomial I A →+* ℂ), Function.Injective τ →
  (∀ (r : ℕ) (y : Fin r → H) (s : Fin r → ℂ), (∀ σ : A →+* ℂ, σ.comp (algebraMap O A) = τ →
    ∑ i, (C (s i) : MvPolynomial I ℂ) • Φ σ (y i) = 0) → ∀ lam : H →ₗ[O] O, ∑ i, s i * τ (lam (y i)) = 0) →
  (∀ o, θ (algebraMap _ _ o) = τ o) → (∀ t : MvPolynomial I A, (∀ y : H, Tors O (t • y)) → θ t = 0) →
  ∃ v : V (θ.comp C), v ≠ 0 ∧ ∀ t : MvPolynomial I ℂ, t • v = (C (aeval (fun i => θ (X i)) t) : MvPolynomial I ℂ) • v
def ReducedOfSemisimple : Prop := AllPhi fun O A I H _ _ _ _ _ _ V _ _ Φ => ∀ (X : Type) (c : X → MvPolynomial I A),
  (∀ y, (∀ σ, Φ σ y = 0) → Tors O y) →
  (∀ σ, ∃ s : Finset (V σ), (∀ v ∈ s, ∀ i, ∃ z : ℂ, MvPolynomial.map σ (c i) • v = (C z : MvPolynomial I ℂ) • v) ∧
    ∀ v, ∃ z : V σ → ℂ, v = ∑ w ∈ s, (C (z w) : MvPolynomial I ℂ) • w) →
  ∀ a ∈ Algebra.adjoin O (Set.range c), ∀ n : ℕ, (∀ y : H, Tors O (a ^ n • y)) →
    (∀ (σ : A →+* ℂ) (o : O), o ≠ 0 → σ (algebraMap O A o) ≠ 0) → (∀ σ (v : V σ), v ∈ Submodule.span (MvPolynomial I ℂ) (Set.range (Φ σ))) →
    ∀ y : H, Tors O (a • y)
variable {l : ℕ} [Fact l.Prime]
def ComplexSystemsSatisfyHypotheses : Prop := ActMk → LocStr → LocComm → LocGlob → UnitarySystemExists → ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (E : Cf l) (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ), R.Ok →
  (∃ aσ, R.IsComplexSystem σ aσ) ∧ ProductLevelTwoTwo (R.Y.L.mapCharacterComplex σ) (R.D.Y ∪ R.D.Z) ∧ TypeAt (R.Y.L.mapCharacterComplex σ) R.w₀ ∧ OpenOff R.Y.L R.B ∧
    R.Y.L.χ.ker.FiniteIndex ∧ ∀ aσ, R.IsComplexSystem σ aσ → ∀ x : R.D.I, x.1.1 ∉ R.D.Y → SphOp aσ x.1.1 x.1.2 (X x)
def MiddleDegreeUnitaryResidueField : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] (M : Type) [AddCommGroup M]
  [Module R.T M] (T : CompleteNoetherianLocalAlgebra E) (ρ : T.R →+* AddMonoid.End M) (x : _ → T.R), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → PolarisedDeformation.Lrg C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → (∀ x : R.D.I, ∃ o : OE E, R.res (X x) = rs E o) →
  Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) → Finite M →
  IsTorsionSubquotient R.T (l : R.T) M (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) →
  (∀ t, R.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) → Function.Injective ρ →
  (∀ (o : OE E) y, ρ (algebraMap _ _ o) y = R.cS (algebraMap _ _ o) • y) → (∀ i y, ρ (x i) y = R.relationCoordinates i • y) →
  ∃ (J : Type) (_ : Finite J) (θ : J → R.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, R.Form ι (θ j) (Pi j)) ∧
    LocalGlobalTorsion.SatisfiesPointRelations T x fun j i => θ j (R.relationCoordinates i)
def CoeffRingLocalFreeReduced : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (q N m : ℕ), FiniteDimensional ℚ_[l] E → 0 < m →
  FinLocA E (Aco E q N m) ∧ IsReduced (Aco E q N m)
def MidOf : Prop := FlatCoefficientCohomologyFiniteness → UnitaryCohomologyBaseChange → Chr → SatakeHeckePolynomialGL4 → PointSeparatedAlgebra → SubQTor → NoLowU → ChrForm → PtAlg → HeckePointHasEigenvector → ReducedOfSemisimple → ComplexSystemsSatisfyHypotheses → CoeffRingLocalFreeReduced →
  ActMk → LocStr → LocComm → LocGlob → UnitarySystemExists → NeatLevelUnitary → MiddleDegreeUnitaryResidueField
end LocallySymmetricDeRham
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
def IsLargeUnramifiedPrime (C l : ℕ) (F : Fld) : Prop := C < l ∧ UnramIn l F
def LowDegreeVanishingCMField : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (A I : Type)
  [CommRing A] [Algebra (OE E) A] (L : Level A (UUa F)) (a : L.Act (MvPolynomial I A)) (V : Finset (Pl F)) j ϖ y
  (r : MvPolynomial I A →+* kl l) (Nm : Type) [AddCommGroup Nm] [Module A Nm],
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F → IsLargeUnramifiedPrime C₀ l F → FiniteDimensional ℚ_[l] E → FinLocA E A → OpenOff L V →
  SphVar a V j ϖ y →
  GenAt V y r → (∀ o : OE E, r (C (algebraMap _ A o)) = rs E o) → IsArtinian A Nm → IsNoetherian A Nm →
  ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), LocalisationVanishes (RingHom.ker r) (coh a Nm (unitaryRationalToAdelic F) n)
def S6int3 : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ)
  (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ], ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F →
  IsLargeUnramifiedPrime C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) →
  let N₁ := RingHom.ker (algebraMap (Aco E q N m) Λ)
  let H := coh R.Y.a N₁ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))
  Module.Finite (OE E) (RestrictScalars (OE E) R.T H) ∧
  (∃ t ∉ RingHom.ker R.res, ∀ x : H, (∃ o : OE E, o ≠ 0 ∧ algebraMap (OE E) R.T o • x = 0) → t • x = 0) ∧
  ∀ c : ℕ, ∃ t ∉ RingHom.ker R.res, ∀ x : coh R.Y.a N₁ ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
    ((l : R.T) ^ c) • x = 0 → t • x ∈ LinearMap.range (resSiegel R.Y.a N₁ (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).hom
def NoLowU3 : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ))
  (θ : MvPolynomial R.D.I ℂ →ₐ[ℂ] ℂ) (θ₀ : R.T →+* Ol l), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F → IsLargeUnramifiedPrime C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → R.IsComplexSystem σ aσ → (∀ t, residue _ (θ₀ t) = R.res t) →
  (∀ t, θ (MvPolynomial.map σ t) = ι (θ₀ t)) → LocallySymmetricDeRham.NoLow aσ (R.D.Y ∪ R.D.Z) θ
def MiddleDegreeUnitary3 : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] (M : Type) [AddCommGroup M]
  [Module R.T M] (T : CompleteNoetherianLocalAlgebra E) (ρ : T.R →+* AddMonoid.End M) (x : _ → T.R), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → IsLargeUnramifiedPrime C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → (∀ z : R.D.I, ∃ o : OE E, R.res (X z) = rs E o) → Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) → Finite M →
  IsTorsionSubquotient R.T (l : R.T) M (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) →
  (∀ t, R.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) → Function.Injective ρ →
  (∀ (o : OE E) y, ρ (algebraMap _ _ o) y = R.cS (algebraMap _ _ o) • y) → (∀ i y, ρ (x i) y = R.relationCoordinates i • y) →
  ∃ (J : Type) (_ : Finite J) (θ : J → R.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, R.Form ι (θ j) (Pi j)) ∧
    LocalGlobalTorsion.SatisfiesPointRelations T x fun j i => θ j (R.relationCoordinates i)
end LocallySymmetricDeRham
end
end
section
theorem LocallySymmetricDeRham.coeffRingLocalFreeReduced_holds : LocallySymmetricDeRham.CoeffRingLocalFreeReduced := fun _ _ E q N m _ hm =>
  ⟨⟨LocallySymmetricDeRham.CoefficientRingLocal.isLocalRing_coefficientRing (E := E) q N m hm, (LocallySymmetricDeRham.CoefficientRingLocal.finite_free_coefficientRing (E := E) q N m).1, (LocallySymmetricDeRham.CoefficientRingLocal.finite_free_coefficientRing (E := E) q N m).2⟩,
    LocallySymmetricDeRham.CoefficientRingLocal.isReduced_coefficientRing (E := E) q N m⟩
end
section
noncomputable section
namespace LocallySymmetricDeRham

theorem eigC_holds : HeckePointHasEigenvector := by
  unfold HeckePointHasEigenvector AllPhi
  intro O A I H _ _ _ _ _ _ _ _ _ V _ _ Φ hfin hΦ τ θ hτ hinj hθ ht
  exact CommonEigenvectorReduction.eigCore O A I H V Φ hfin hΦ τ θ hτ hinj hθ ht

theorem redC_holds : ReducedOfSemisimple := by
  unfold ReducedOfSemisimple AllPhi
  intro O A I H _ _ _ _ _ _ _ _ _ V _ _ Φ hfin hΦ Y c h1 h2 a ha n h3 h4 h5 y
  exact CommonEigenvectorReduction.redCore O A I H V Φ hΦ Y c h1 h2 a ha n h3 h4 h5 y
end LocallySymmetricDeRham
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing ArithmeticGroupCohomology
open LocallySymmetricDeRham.PointsSeparateAlgebra LocallySymmetricDeRham.LocalIdempotentCore
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
namespace AnnihilatorQuotientFiniteness
section
variable (O T H : Type) [CommRing O] [IsDomain O] [CommRing T] [Algebra O T] [AddCommGroup H] [Module T H] [Module O H]
  [IsScalarTower O T H]

def trS : Submodule O H where
  carrier := {x | Tors O x}
  add_mem' := by
    rintro a b ⟨o, ho, h⟩ ⟨o', ho', h'⟩
    exact ⟨o * o', mul_ne_zero ho ho', by rw [smul_add, mul_comm, mul_smul, h, mul_comm, mul_smul, h']; simp⟩
  zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
  smul_mem' := by
    rintro c x ⟨o, ho, h⟩
    exact ⟨o, ho, by rw [smul_comm, h, smul_zero]⟩

def annModTorsion : Ideal T where
  carrier := {t | ∀ y : H, t • y ∈ trS O H}
  add_mem' := fun ha hb y => by rw [add_smul]; exact add_mem (ha y) (hb y)
  zero_mem' := fun y => by rw [zero_smul]; exact zero_mem _
  smul_mem' := fun a t ht y => by
    rw [smul_eq_mul, mul_comm, mul_smul]; exact ht _

theorem fin_quot [IsNoetherianRing O] [Module.Finite O H] : Module.Finite O (T ⧸ annModTorsion O T H) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule O H).FG)
  let lin : T →ₗ[O] (s → H ⧸ trS O H) :=
    LinearMap.pi fun h => (trS O H).mkQ ∘ₗ (LinearMap.toSpanSingleton T H h.1).restrictScalars O
  have hk : ∀ t, lin t = 0 → t ∈ annModTorsion O T H := fun t ht y => by
    have hy : y ∈ Submodule.span O (s : Set H) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ht ⟨x, hx⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul o x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  have : Module.Finite O (T ⧸ LinearMap.ker lin) := Module.Finite.equiv lin.quotKerEquivRange.symm
  refine Module.Finite.of_surjective
    (Submodule.liftQ (LinearMap.ker lin) (Ideal.Quotient.mkₐ O (annModTorsion O T H)).toLinearMap fun t ht => ?_) ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (hk t ht)
  · intro b
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Submodule.Quotient.mk t, rfl⟩

theorem noZeroSMulDivisors_quotient_annModTorsion : NoZeroSMulDivisors O (T ⧸ annModTorsion O T H) := ⟨fun {o b} h => by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
  by_cases ho : o = 0
  · exact Or.inl ho
  refine Or.inr (Ideal.Quotient.eq_zero_iff_mem.2 fun y => ?_)
  have h1 : o • t ∈ annModTorsion O T H := Ideal.Quotient.eq_zero_iff_mem.1 h
  obtain ⟨o', ho', h2⟩ := h1 y
  rw [smul_assoc] at h2
  exact ⟨o' * o, mul_ne_zero ho' ho, by rw [mul_smul]; exact h2⟩⟩
end
end AnnihilatorQuotientFiniteness
open AnnihilatorQuotientFiniteness

theorem ptAlg_holds : PtAlg := by
  intro hclo l _ E T H M X _ _ _ _ _ _ _ _ res c P f T₁ ρ x hfd hH hres0 hres1 hf hft hMfin hnil hρ hρo hρx hred
  have := noethO hfd
  let act : T →+* AddMonoid.End M := Module.toAddMonoidEnd T M
  have hnt : Nontrivial (AddMonoid.End M) := hρ.nontrivial
  have hkill : ∀ t ∈ annModTorsion (OE E) T H, act t = 0 := fun t ht => AddMonoidHom.ext fun y => by
    obtain ⟨z, rfl⟩ := hf y
    change t • f z = 0
    rw [← map_smul]
    exact hft _ (ht z.1)
  have hres : ∀ t ∈ annModTorsion (OE E) T H, res t = 0 := fun t ht => by
    obtain ⟨o, ho⟩ := hres1 t
    by_contra h
    rw [ho] at h
    have hu : IsUnit o := by
      by_contra hn
      exact h (residue_eq_zero_iff_norm_lt_one₃.2 (mem_lam.1 ((mem_maximalIdeal o).2 hn)))
    obtain ⟨k, hk⟩ := hnil (t - algebraMap _ _ o) (by rw [map_sub, hres0, ho, sub_self])
    have h1 : act (t - algebraMap _ _ o) ^ k = 0 := by
      rw [← map_pow]
      exact AddMonoidHom.ext fun y => hk y
    rw [map_sub, hkill t ht, zero_sub] at h1
    exact (((hu.map (algebraMap _ T)).map act).neg.pow k).ne_zero h1
  have fB := fin_quot (OE E) T H
  have tB := noZeroSMulDivisors_quotient_annModTorsion (OE E) T H
  let I := annModTorsion (OE E) T H
  obtain ⟨J, hJ, θ, h1, h2, h3⟩ := core hclo (E := E) (T ⧸ I) X M hfd (Ideal.Quotient.lift I res hres) (fun o => hres0 o)
    (fun b => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact hres1 t)
    ((Algebra.adjoin (OE E) (Set.range c)).map (Ideal.Quotient.mkₐ (OE E) I))
    (fun a ha n h => by
      obtain ⟨a', ha', rfl⟩ := Subalgebra.mem_map.1 ha
      have h1 : a' ^ n ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow]; exact h)
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hred a' ha' n h1))
    (fun i => Ideal.Quotient.mk I (c i))
    (fun i => Subalgebra.mem_map.2 ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩)
    (Ideal.Quotient.lift I act hkill)
    (fun b hb => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨k, hk⟩ := hnil t hb
      refine ⟨k, ?_⟩
      rw [Ideal.Quotient.lift_mk, ← map_pow]
      exact AddMonoidHom.ext fun y => hk y)
    T₁ ρ x hρ (fun o => AddMonoidHom.ext fun y => hρo o y) (fun i => AddMonoidHom.ext fun y => hρx i y)
  refine ⟨J, hJ, fun j => (θ j).comp (Ideal.Quotient.mk I), fun j => ⟨fun o => h1 j o, fun t => h2 j _, fun t ht => ?_⟩, h3⟩
  have : Ideal.Quotient.mk I t = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ht
  rw [RingHom.comp_apply, this, map_zero]

end LocallySymmetricDeRham
end
end

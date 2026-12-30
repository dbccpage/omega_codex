import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.ExtensionToCompletion
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem alg_range {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (hφ : Function.Injective φ) (x : K) :
    IsAlgebraic φ.range x ↔ (letI := φ.toAlgebra; IsAlgebraic A x) := by
  let := φ.toAlgebra
  let e : A ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  exact (isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id K) Function.injective_id
    (by ext a; rfl) (a := x))

theorem ker_sq {K : Type} [CommRing K] :
    (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  ext <;> simp [hx', hy']

theorem formallyEtale_of_injective_of_isAlgebraic {A K : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] (φ : A →+* K)
    (hφ : Function.Injective φ) (halg : ∀ x : K, IsAlgebraic φ.range x) :
    let := φ.toAlgebra; Algebra.FormallyEtale A K := by
  let := φ.toAlgebra
  let : Algebra (FractionRing A) K := (IsFractionRing.lift hφ).toAlgebra
  have : IsScalarTower A (FractionRing A) K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hφ a).symm
  have : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : CharZero (FractionRing A) := (algebraMap (FractionRing A) K).charZero
  have : Algebra.IsAlgebraic (FractionRing A) K :=
    ⟨fun x => ((alg_range φ hφ x).1 (halg x)).extendScalars (IsFractionRing.injective A (FractionRing A))⟩
  have : Algebra.FormallyEtale (FractionRing A) K := Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp A (FractionRing A) K

def derOf {K : Type} [CommRing K] (L : K →+* DualNumber K) (hL : ∀ x, (L x).fst = x) :
    Derivation ℤ K K where
  toFun x := (L x).snd
  map_add' x y := by rw [L.map_add]; rfl
  map_smul' n x := by
    show (L (n • x)).snd = n • (L x).snd
    rw [zsmul_eq_mul, zsmul_eq_mul, L.map_mul, map_intCast, DualNumber.snd_mul, hL]
    simp
  map_one_eq_zero' := by
    show (L 1).snd = 0
    rw [L.map_one]; rfl
  leibniz' a b := by
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [L.map_mul, DualNumber.snd_mul, hL, hL, smul_eq_mul, smul_eq_mul]; ring

theorem derOf_apply {K : Type} [CommRing K] (L : K →+* DualNumber K) (hL : ∀ x, (L x).fst = x) (x : K) :
    derOf L hL x = (L x).snd := rfl

theorem ext_deriv {A K : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] (φ : A →+* K)
    (hφ : Function.Injective φ) (halg : ∀ x : K, IsAlgebraic φ.range x) (ψ : A →+* DualNumber K)
    (hψ : ∀ a, (ψ a).fst = φ a) : ∃ D : Derivation ℤ K K, ∀ a, D (φ a) = (ψ a).snd := by
  let := φ.toAlgebra
  have := formallyEtale_of_injective_of_isAlgebraic φ hφ halg
  let : Algebra A (DualNumber K) := ψ.toAlgebra
  let fstA : DualNumber K →ₐ[A] K :=
    { (TrivSqZeroExt.fstHom K K K).toRingHom with commutes' := fun a => hψ a }
  have hs : Function.Surjective fstA := fun x => ⟨TrivSqZeroExt.inl x, by simp [fstA]⟩
  have hn : IsNilpotent (RingHom.ker (fstA : DualNumber K →+* K)) := ⟨2, ker_sq⟩
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) fstA hs hn
  have hL : ∀ x, (L x).fst = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) fstA hs hn x
  have hL' : ∀ x, ((L : K →+* DualNumber K) x).fst = x := hL
  refine ⟨derOf (L : K →+* DualNumber K) hL', fun a => ?_⟩
  show ((L : K →+* DualNumber K) (φ a)).snd = _
  have : (L : K →+* DualNumber K) (φ a) = ψ a := L.commutes a
  rw [this]

theorem uniq_hom {A K K' : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] [CommRing K']
    (φ : A →+* K) (hφ : Function.Injective φ) (halg : ∀ x : K, IsAlgebraic φ.range x)
    (L1 L2 : K →+* DualNumber K') (h : ∀ a, L1 (φ a) = L2 (φ a)) (hf : ∀ x, (L1 x).fst = (L2 x).fst) :
    L1 = L2 := by
  let := φ.toAlgebra
  have := formallyEtale_of_injective_of_isAlgebraic φ hφ halg
  let : Algebra A (DualNumber K') := (L1.comp φ).toAlgebra
  let g1 : K →ₐ[A] DualNumber K' := { L1 with commutes' := fun a => rfl }
  let g2 : K →ₐ[A] DualNumber K' := { L2 with commutes' := fun a => (h a).symm }
  have e := Algebra.FormallyUnramified.ext (RingHom.ker (TrivSqZeroExt.fstHom K' K' K').toRingHom)
    ⟨2, ker_sq⟩ (g₁ := g1) (g₂ := g2) fun x => by
      rw [Ideal.Quotient.eq, RingHom.mem_ker]
      simp [g1, g2, hf x]
  ext x
  · exact congrArg (fun g : K →ₐ[A] DualNumber K' => (g x).fst) e
  · exact congrArg (fun g : K →ₐ[A] DualNumber K' => (g x).snd) e

end ArtinGaloisProofs.FrameExistenceUniqueness

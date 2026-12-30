import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.OccurrenceFieldMaps
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitSurjective
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Zb Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem goodJ_of_good (C : Cx D c H) {L : Type} [Field L] {y : bT D c →+* L} (h : C.Good y) : C.IsUnobstructedOutside C.EisensteinClosureIdeal y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  by_contra h4
  push Not at h4
  refine h3 ?_
  show (⟨RingHom.ker y, RingHom.ker_isPrime y⟩ : PrimeSpectrum (bT D c)) ∈ closure C.EisensteinPointSet
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact fun a ha => h4 a ha

theorem incl_surjective (b : Bse D c) (h : Function.Surjective b.s) : Function.Surjective b.incl := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | tmul a t =>
    obtain ⟨s, rfl⟩ := h a
    refine ⟨s • t, ?_⟩
    show (1 : b.A) ⊗ₜ[bS D c] (s • t) = b.s s ⊗ₜ[bS D c] t
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl

theorem exists_psi (b : Bse D c) (Z : Cmp D c) (a : b.A →+* Z.A) (ha : ∀ s, a (b.s s) = Z.π (levelwiseAlgebraMap D c s)) :
    ∃ ψ : b.T →+* Z.A, (∀ t, ψ (b.incl t) = Z.π t) ∧ ∀ r, ψ (algebraMap b.A b.T r) = a r := by
  letI : Algebra (bS D c) Z.A := (Z.π.comp (levelwiseAlgebraMap D c)).toAlgebra
  let f : b.A →ₐ[bS D c] Z.A := ⟨a, ha⟩
  let g : bT D c →ₐ[bS D c] Z.A := ⟨Z.π, fun s => rfl⟩
  refine ⟨(Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom, fun t => ?_, fun r => ?_⟩
  · show Algebra.TensorProduct.lift f g _ ((1 : b.A) ⊗ₜ[bS D c] t) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · show Algebra.TensorProduct.lift f g _ (r ⊗ₜ[bS D c] (1 : bT D c)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

set_option maxHeartbeats 800000 in
theorem comp_unique (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (Z Z' : Cmp D c)
    (hinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A))
    (hocc : C.OccursInDegree D.β ((algebraMap Z.A (FractionRing Z.A)).comp Z.π)) (hZ' : Z'.IsComp C.loci) {L : Type} [Field L]
    (x : Z.A →+* L) (x' : Z'.A →+* L) (e : x'.comp Z'.π = x.comp Z.π) (hgood : C.Good (x.comp Z.π)) :
    RingHom.ker Z'.π = RingHom.ker Z.π := by
  obtain ⟨l, hl, b, i, hi⟩ := exists_base (D := D) (c := c)
  have hbs : Function.Surjective b.s := fun r => by
    obtain ⟨s, hs⟩ := lim_surjective D c l hl (i r)
    exact ⟨s, i.injective ((hi s).trans hs)⟩
  have hincl := incl_surjective b hbs
  have ha : ∀ Y : Cmp D c, ∀ s, ((algebraMap (WeightDiamondIwasawaAlgebra D c) Y.A).comp i.toRingHom) (b.s s) = Y.π (levelwiseAlgebraMap D c s) := fun Y s =>
    ((congrArg (algebraMap (WeightDiamondIwasawaAlgebra D c) Y.A) (hi s)).trans (Y.compat s (l s) ((hl _ _).2 rfl)).symm)
  obtain ⟨ψ, hψ, hψa⟩ := exists_psi b Z _ (ha Z)
  obtain ⟨ψ', hψ', -⟩ := exists_psi b Z' _ (ha Z')
  have hXI : ∀ (Y : Cmp D c) (φ : b.T →+* Y.A), (∀ t, φ (b.incl t) = Y.π t) →
      C.OccursInDegree D.β ((algebraMap Y.A (FractionRing Y.A)).comp Y.π) → b.OccurringPointsIdeal C ≤ RingHom.ker φ := fun Y φ hφ ho =>
    sInf_le ⟨FractionRing Y.A, inferInstance, (algebraMap Y.A (FractionRing Y.A)).comp φ,
      RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _),
      Eq.subst (motive := fun z => C.OccursInDegree D.β z) (RingHom.ext fun t => congrArg (algebraMap Y.A (FractionRing Y.A)) (hφ t).symm) ho⟩
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, hQψ⟩ := Ideal.exists_minimalPrimes_le (hXI Z ψ hψ hocc)
  obtain ⟨Q', hQ', hQψ'⟩ := Ideal.exists_minimalPrimes_le (hXI Z' ψ' hψ' hZ'.1)
  have hxx : x'.comp ψ' = x.comp ψ := RingHom.ext fun z => by
    obtain ⟨t, rfl⟩ := hincl z
    simp only [RingHom.comp_apply, hψ, hψ']
    exact RingHom.congr_fun e t
  have hG : C.IsUnobstructedOutside C.EisensteinClosureIdeal ((x.comp ψ).comp b.incl) := by
    refine Eq.subst (motive := fun z => C.IsUnobstructedOutside C.EisensteinClosureIdeal z) (RingHom.ext fun t => congrArg x (hψ t).symm) (goodJ_of_good C hgood)
  obtain ⟨hu, hc⟩ := h64 B D c H C hC C.EisensteinClosureIdeal b
  obtain ⟨Q0, -, huniq⟩ := hu L (x.comp ψ) hG
  have hk : ∀ z, ψ z = 0 → (x.comp ψ) z = 0 := fun z hz => by rw [RingHom.comp_apply, hz, map_zero]
  have hk' : ∀ z, ψ' z = 0 → (x.comp ψ) z = 0 := fun z hz => by rw [← hxx, RingHom.comp_apply, hz, map_zero]
  obtain rfl : Q' = Q := (huniq Q' ⟨hQ', fun z hz => hk' z (hQψ' hz)⟩).trans (huniq Q ⟨hQ, fun z hz => hk z (hQψ hz)⟩).symm
  haveI : Q'.IsPrime := hQ.1.1
  let φ : b.T ⧸ Q' →+* Z.A := Ideal.Quotient.lift Q' ψ fun z hz => hQψ hz
  let K : b.GoodFamilyComponent C C.EisensteinClosureIdeal :=
    { Z := b.T ⧸ Q'
      π := Ideal.Quotient.mk Q'
      surj := Ideal.Quotient.mk_surjective
      hπ := fun a => rfl
      comp := by rw [Ideal.mk_ker]; exact hQ
      good := ⟨L, inferInstance, x.comp φ, hG⟩ }
  obtain ⟨-, hKinj, hfin, -⟩ := hc K
  haveI : Module.Finite b.A (b.T ⧸ Q') := hfin
  haveI : Nontrivial b.A := ((algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A).comp i.toRingHom).domain_nontrivial
  have hz : RingHom.ker φ = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := b.A) ((Submodule.eq_bot_iff _).2 fun r hr => ?_)
    have h1 : φ (Ideal.Quotient.mk Q' (algebraMap b.A b.T r)) = 0 := hr
    rw [show φ (Ideal.Quotient.mk Q' (algebraMap b.A b.T r)) = ψ (algebraMap b.A b.T r) from rfl, hψa] at h1
    exact i.injective ((hinj (h1.trans (map_zero _).symm)).trans (map_zero i).symm)
  refine (hZ'.2 Z hocc fun t ht => ?_).symm
  have h1 : Ideal.Quotient.mk Q' (b.incl t) ∈ RingHom.ker φ := (hψ t).trans ht
  rw [hz, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact (hψ' t).symm.trans (hQψ' h1)

end ArtinGaloisProofs.f2_22

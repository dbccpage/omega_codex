import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8F_rec
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem sph_of_form {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : ArtinGalois.Aut.Sph φ := by
  obtain ⟨-, -, -, -, ⟨ψ, hψ, hne, -⟩, -, -⟩ := h
  by_contra hn
  apply hne
  have he : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    rintro x ⟨hs, -⟩
    exact absurd hs hn
  rw [he] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem occ_beta_of_limOf (C : Cx D c H) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (χ : Arith D) (y : bT D c →+* Ql B.p)
    (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (hχ : IsOfFinOrder χ.μ) (h : LimOf χ y Fs) : C.OccursInDegree D.β y := by
  obtain ⟨f, hf, hlim⟩ := h
  refine occ_of_mem_closure C h61 hC D.β y (κ := {n // IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n)}) (fun _ => Ql B.p)
    (fun a => (f a.1).comp (prT D c a.1))
    (fun a => (hC.form a.1 χ (Fs a.1) (f a.1) _ hχ a.2.1 (sph_of_form a.2.1) a.2.2 rfl).2.1) fun t ht => ?_
  refine tendsto_nhds_unique (hlim t) ?_
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hf] with n hn
  exact (ht ⟨n, hn⟩).symm

section base
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x)

def base : Bse D c where
  A := WeightDiamondIwasawaAlgebra D c
  s := l
  kind := Or.inl ⟨RingEquiv.refl _, fun x z h => (hl x z).1 h⟩

theorem incl_levelwiseAlgebraMap₂ (b : Bse D c) (s : bS D c) : b.incl (levelwiseAlgebraMap D c s) = algebraMap b.A b.T (b.s s) :=
  ((Algebra.TensorProduct.includeRight : bT D c →ₐ[bS D c] b.T).commutes s).trans
    (IsScalarTower.algebraMap_apply (bS D c) b.A b.T s)

theorem incl_surj (b : Bse D c) (hs : Function.Surjective b.s) : Function.Surjective b.incl := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a t =>
    obtain ⟨s, rfl⟩ := hs a
    refine ⟨levelwiseAlgebraMap D c s * t, ?_⟩
    rw [map_mul, incl_levelwiseAlgebraMap₂]
    show (b.s s ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : b.A) ⊗ₜ[bS D c] t) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

theorem lift_base (b : Bse D c) {R : Type} [CommRing R] (σ : b.A →+* R) (φ : bT D c →+* R)
    (h : ∀ s, φ (levelwiseAlgebraMap D c s) = σ (b.s s)) :
    ∃ Φ : b.T →+* R, (∀ a, Φ (algebraMap b.A b.T a) = σ a) ∧ ∀ t, Φ (b.incl t) = φ t := by
  letI : Algebra (bS D c) R := (σ.comp b.s).toAlgebra
  let g1 : b.A →ₐ[bS D c] R := { σ with commutes' := fun _ => rfl }
  let g2 : bT D c →ₐ[bS D c] R := { φ with commutes' := fun s => h s }
  refine ⟨(Algebra.TensorProduct.productMap g1 g2).toRingHom, fun a => ?_, fun t => ?_⟩
  · exact Algebra.TensorProduct.productMap_left_apply g1 g2 a
  · exact Algebra.TensorProduct.productMap_right_apply g1 g2 t

end base

structure OccurringPoint (C : Cx D c H) (b : Bse D c) : Type 1 where
  L : Type
  [fld : Field L]
  y : b.T →+* L
  occ : C.OccursInDegree D.β (y.comp b.incl)

attribute [instance] OccurringPoint.fld

theorem occurs_of_supportIdeal_le_ker (C : Cx D c H) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (b : Bse D c) {L : Type} [Field L] (y : b.T →+* L)
    (h : b.OccurringPointsIdeal C ≤ RingHom.ker y) : C.OccursInDegree D.β (y.comp b.incl) := by
  refine occ_of_mem_closure C h61 hC D.β _
    (fun z : OccurringPoint C b => z.L) (fun z => z.y.comp b.incl) (fun z => z.occ) fun t ht => ?_
  refine RingHom.mem_ker.1 (h ?_)
  rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf]
  rintro P ⟨K, i, z, rfl, hz⟩
  letI := i
  exact ht ⟨K, z, hz⟩

theorem goodAwayFromIdeal_of_good (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (h : C.Good y) :
    C.IsUnobstructedOutside C.EisensteinClosureIdeal y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  by_contra hn
  apply h3
  rw [Cx.InE, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro a ha
  by_contra hne
  exact hn ⟨a, ha, fun h0 => hne (RingHom.mem_ker.2 h0)⟩

end ArtinGaloisProofs.F8F_rec

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8F_rec

theorem recognitionImplication_holds : RecognitionImplication := by
  intro _ hU hS hF B D c 𝔊 φ0 𝓕
  obtain ⟨H, C, rfl, hC, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  refine ⟨fun χ y Fs hχ hl => occ_beta_of_limOf C hU.occurringPointsClosed₂ hC χ y Fs hχ hl, ?_⟩
  intro R _ _ φ σ hσ hocc hgood
  obtain ⟨-, ⟨l, lsurj, hl⟩, -⟩ := hS B D c
  obtain ⟨-, -, hcomp, -⟩ := (hF B D c H C 𝓕.can hC).2 φ0 𝓕
  let b : Bse D c := base l hl
  have hbs : Function.Surjective b.s := lsurj
  obtain ⟨π, hπa, hπi⟩ := lift_base b (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) 𝓕.π
    fun s => 𝓕.compat s (l s) ((hl s _).2 rfl)
  obtain ⟨Φ, -, hΦi⟩ := lift_base b σ φ fun s => hσ s (l s) ((hl s _).2 rfl)
  have hπc : π.comp b.incl = 𝓕.π := RingHom.ext hπi
  have hΦc : Φ.comp b.incl = φ := RingHom.ext hΦi
  have hsurj : Function.Surjective π := fun a => by
    obtain ⟨t, rfl⟩ := 𝓕.surj a
    exact ⟨b.incl t, hπi t⟩
  have hgen : ((algebraMap 𝓕.A (FractionRing 𝓕.A)).comp π).comp b.incl = 𝓕.toCmp.gen := by
    rw [RingHom.comp_assoc, hπc]
    rfl
  have hker : RingHom.ker ((algebraMap 𝓕.A (FractionRing 𝓕.A)).comp π) = RingHom.ker π :=
    RingHom.ker_comp_of_injective _ (IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A))
  have hmin : RingHom.ker π ∈ (b.OccurringPointsIdeal C).minimalPrimes := by
    refine ⟨⟨RingHom.ker_isPrime π, sInf_le ⟨_, inferInstance, _, hker, ?_⟩⟩, ?_⟩
    · rw [hgen]
      exact hcomp.1
    · rintro Q ⟨hQ, hXQ⟩ hle
      haveI := hQ
      letI : Algebra (WeightDiamondIwasawaAlgebra D c) (b.T ⧸ Q) :=
        ((Ideal.Quotient.mk Q).comp (algebraMap b.A b.T)).toAlgebra
      have hq : Function.Surjective ((Ideal.Quotient.mk Q).comp b.incl) :=
        Ideal.Quotient.mk_surjective.comp (incl_surj b hbs)
      let Z' : Cmp D c :=
        { A := b.T ⧸ Q
          π := (Ideal.Quotient.mk Q).comp b.incl
          surj := hq
          compat := fun s x hx => by
            show Ideal.Quotient.mk Q (b.incl (levelwiseAlgebraMap D c s)) = Ideal.Quotient.mk Q (algebraMap b.A b.T x)
            rw [incl_levelwiseAlgebraMap₂, ← (hl s x).1 hx]
            rfl }
      let y : b.T →+* FractionRing (b.T ⧸ Q) :=
        (algebraMap (b.T ⧸ Q) (FractionRing (b.T ⧸ Q))).comp (Ideal.Quotient.mk Q)
      have hy : RingHom.ker y = Q := by
        rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective (b.T ⧸ Q) (FractionRing (b.T ⧸ Q))),
          Ideal.mk_ker]
      have hX : Z'.LiesInOccurrenceLocus C.loci := occurs_of_supportIdeal_le_ker C hU.occurringPointsClosed₂ hC b y (hXQ.trans_eq hy.symm)
      have hle' : RingHom.ker Z'.π ≤ RingHom.ker 𝓕.π := by
        intro t ht
        rw [RingHom.mem_ker, ← hπi t]
        exact hle (Ideal.Quotient.eq_zero_iff_mem.1 ht)
      have he := hcomp.2 Z' hX hle'
      intro x hx
      obtain ⟨t, rfl⟩ := incl_surj b hbs x
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      have : t ∈ RingHom.ker Z'.π := by
        rw [he, RingHom.mem_ker, ← hπi t]
        exact hx
      exact this
  let algA : Algebra b.A 𝓕.A := 𝓕.alg
  let Z : b.GoodFamilyComponent C C.EisensteinClosureIdeal :=
    { Z := 𝓕.A
      alg := algA
      π := π
      surj := hsurj
      hπ := hπa
      comp := hmin
      good := ⟨_, inferInstance, algebraMap 𝓕.A (FractionRing 𝓕.A), by
        rw [hgen]
        exact goodAwayFromIdeal_of_good C _ 𝓕.good⟩ }
  obtain ⟨hk, ψ, hψ⟩ := hU.f65 B D c H C hC C.EisensteinClosureIdeal b Z R Φ
    {P | ∃ (L : Type) (_ : Field L) (y : R →+* L), RingHom.ker y = P ∧ C.OccursInDegree D.β (y.comp φ)}
    (by
      rintro P ⟨L, i, y, hy, ho⟩
      refine ⟨L, i, y, hy, ?_⟩
      rw [RingHom.comp_assoc, hΦc]
      exact ho)
    (by
      rw [eq_bot_iff]
      intro r hr
      by_contra hne
      obtain ⟨L, i, y, hy, ho⟩ := hocc r (fun h0 => hne (Submodule.mem_bot R |>.2 h0))
      rw [Submodule.mem_sInf] at hr
      exact hy (RingHom.mem_ker.1 (hr _ ⟨L, i, y, rfl, ho⟩)))
    (by
      obtain ⟨L, i, y, hg, hk⟩ := hgood
      refine ⟨L, i, y, ?_, ?_⟩
      · rw [RingHom.comp_assoc, hΦc]
        exact goodAwayFromIdeal_of_good C _ hg
      · intro x hx
        obtain ⟨t, rfl⟩ := incl_surj b hbs x
        show y (Φ (b.incl t)) = 0
        rw [hΦi]
        refine RingHom.mem_ker.1 (hk (RingHom.mem_ker.2 ?_))
        rw [← hπi t]
        exact hx)
  have hkφ : RingHom.ker 𝓕.π ≤ RingHom.ker φ := by
    intro t ht
    rw [RingHom.mem_ker, ← hΦi t]
    refine RingHom.mem_ker.1 (hk (RingHom.mem_ker.2 ?_))
    show π (b.incl t) = 0
    rw [hπi t]
    exact ht
  refine ⟨⟨RingHom.liftOfSurjective 𝓕.π 𝓕.surj ⟨φ, hkφ⟩, RingHom.ext fun t =>
    RingHom.liftOfRightInverse_comp_apply 𝓕.π _ (Function.rightInverse_surjInv 𝓕.surj) ⟨φ, hkφ⟩ t⟩, ψ, ?_⟩
  refine RingHom.ext fun t => Subtype.ext ?_
  have e := hψ (b.incl t)
  rw [hΦi] at e
  refine Eq.trans ?_ e
  show (ψ (algebraMap 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)) (𝓕.π t)) : FractionRing R) =
    (ψ (algebraMap 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)) (π (b.incl t))) : FractionRing R)
  rw [hπi t]

end ArtinGalois.Fam

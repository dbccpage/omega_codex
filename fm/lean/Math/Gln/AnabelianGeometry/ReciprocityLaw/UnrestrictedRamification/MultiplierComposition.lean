import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateRepresentations
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.CuspsPreserved
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter Weights

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {v : Place K} {p q : ℕ}

theorem prime_eq_of_mem {R : Type} [CommRing R] {v : IsDedekindDomain.HeightOneSpectrum R}
    (hp : p.Prime) (hq : q.Prime) (h : (p : R) ∈ v.asIdeal) (h' : (q : R) ∈ v.asIdeal) : p = q := by
  by_contra hne
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes hp hq).2 hne).cast (R := R)
  exact v.isPrime.one_notMem (hab ▸ add_mem (Ideal.mul_mem_left _ a h) (Ideal.mul_mem_left _ b h'))

theorem eventually_prime_under {P : ℕ → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ v : Place K in cofinite, ∀ p : ℕ, p.Prime → (p : 𝓞 K) ∈ v.asIdeal → P p := by
  have (p : ℕ) : ∀ᶠ v : Place K in cofinite, p.Prime → (p : 𝓞 K) ∉ v.asIdeal :=
    eventually_imp_distrib_left.2 fun hp => eventually_natCast_notMem K p (h := ⟨hp⟩)
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => this p] with v hv p hp hpv
  exact by_contra fun hP => hv p hP hp hpv

theorem eventually_places_over {P : Place K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : ℕ in cofinite, p.Prime → ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → P v := by
  have (v : Place K) : ∀ᶠ p : ℕ in cofinite, p.Prime → (p : 𝓞 K) ∉ v.asIdeal := by
    obtain ⟨q, hq, -, hv, -⟩ := localBasics.embedding K v
    exact (eventually_cofinite_ne q).mono fun p hne hp h => hne (prime_eq_of_mem hp hq.out h hv)
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun v _ => this v] with p hv hp v hpv
  exact by_contra fun hP => hv v hP hp hpv

variable [Fact p.Prime]

theorem IsOver.natCast_mem {L : Type} [Field L] [NumberField L] [Algebra K L]
    {ι : AlgebraicClosure L →+* ℂ_[p]} (h : IsOver ι v) : (p : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨κ, rfl⟩ := Embedding.exists_factorization ι
  refine (Embedding.mem_iff_norm_lt_one (j := κ.comp (algebraMap K _))
    (fun x hx => by simpa using h x hx) _).2 ?_
  simpa using Embedding.norm_prime_lt_one (ℓ := p)

variable (p) in
theorem exists_layer_ne_zero (hX : X.IsHyperbolic) : ∃ (Y : X.Level) (V : Y.Layer p), V.N ≠ 0 := by
  obtain ⟨Y, X', -, ⟨F⟩, hX'⟩ := fillingsExist K X hX ⊤
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  exact ⟨Y, V, DualBasis.rank_ne_zero hX' (Filling.topLayer F V)⟩

variable (conversion : Conversion)
include conversion

theorem isHodgeTate_of_curvePlaces_of (hodgeTate : HodgeTateOfCurve) (hX : X.IsHyperbolic)
    (h : ∀ᶠ v in cofinite, v ∈ X.curvePlaces) : X.IsHodgeTate := by
  filter_upwards [eventually_places_over h, eventually_cofinite_ne 2] with p h odd hp
  refine (conversion.hodgeTateAt_iff K X hX.type p).2 fun ι => ?_
  obtain ⟨v, hv, hι⟩ := exists_induces ι
  exact hodgeTate K X hX p ι v odd hι (h hp.out v hv)

variable (weight : DeterminantWeight)
include weight

theorem weightsAt_of_isBalancedAt (hX : X.IsHyperbolic) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (hT : ∀ ι : _ →+* PadicAlgCl p, Induces ι v → AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X ι))
    (hB : IsBalancedAt X p v) : X.WeightsAt v := by
  intro ℓ hℓ Y V ι hι hN
  obtain rfl := prime_eq_of_mem hℓ.out Fact.out (IsOver.natCast_mem hι) hv
  have top := (conversion.layers K X hX ℓ v hT Y V ι hι).1
  obtain ⟨a, ha, h1, h0⟩ := weight _ ℓ _ V.ρ ι top
  obtain ⟨b, hb, hW⟩ := hB Y V ι hι
  obtain rfl := (ha b).1 hW
  exact ⟨top, mt h0 (by omega), mt h1 (by omega)⟩

variable (hecke : HeckeWeights) (balanced : BalancedOfWeightOne)
include hecke balanced

theorem eventually_weightsAt_of_weilWeight (hX : X.IsHyperbolic) (hT : X.IsHodgeTate)
    (h : ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime],
      ∃ (Y : X.Level) (V : Y.Layer p), V.N ≠ 0 ∧ HasWeilWeight (determinant V.ρ) V.N) :
    ∀ᶠ v in cofinite, X.WeightsAt v := by
  filter_upwards [eventually_prime_under (K := K) ((eventually_cofinite_ne 2).and (h.and hT))]
    with v h
  obtain ⟨p, hp, κ, hv, hκ⟩ := localBasics.embedding K v
  obtain ⟨odd, h, hT⟩ := h p hp.out hv
  obtain ⟨Y, V, hN, hW⟩ := @h hp
  replace hT := (conversion.hodgeTateAt_iff K X hX.type p).1 hT
  have layers (w : Place K) := conversion.layers K X hX p w (fun ι _ => hT ι) Y V
  choose a ha h1 _ using fun ι => weight _ p _ V.ρ ι
    ((exists_isOver K ι).elim fun w hw => (layers w ι hw.2).1)
  have hB (w ι) (hι : IsOver ι w) (h : a ι ≠ 0) : IsBalancedAt X p w :=
    ((layers w ι hι).2 (mt (h1 ι) h)).elim fun κ hκ => balanced K X hX p κ w odd hκ.1 hT hκ.2
  have half := (hecke _ p _ a _ odd (fun ι => (ha ι _).2 rfl) hW).2 fun ι => by
    by_cases h : a ι = 0
    · simp [h]
    obtain ⟨w, -, hι⟩ := exists_isOver K ι
    obtain ⟨b, hb, hW⟩ := hB w ι hι h Y V ι hι
    exact ((ha ι b).1 hW ▸ hb).le
  let ι := (algebraMap _ ℂ_[p]).comp (κ.comp Y.τ.toAlgHom.toRingHom)
  exact weightsAt_of_isBalancedAt conversion weight hX hv (fun ι _ => hT ι)
    (hB v ι (fun x hx => by simpa [ι] using hκ x hx) (by have := half ι; omega))

theorem eventually_weightsAt_of_weightOne_of (nodal : WeilWeightOfWeights) (hX : X.IsHyperbolic)
    (hT : X.IsHodgeTate) (odd : p ≠ 2) (hp : X.HodgeTateAt p) (h1 : X.HasWeightOneAt p) :
    ∀ᶠ v in cofinite, X.WeightsAt v := by
  obtain ⟨ι, h1⟩ := conversion.weightOne K X hX.type p hp h1
  obtain ⟨v, hv, hι⟩ := exists_induces ι
  rw [conversion.hodgeTateAt_iff K X hX.type] at hp
  exact eventually_weightsAt_of_weilWeight conversion weight hecke balanced hX hT
    (nodal K X hX v (fun h => odd (prime_eq_of_mem Fact.out Nat.prime_two hv h))
      (weightsAt_of_isBalancedAt conversion weight hX hv (fun ι _ => hp ι)
        (balanced K X hX p ι v odd hι hp h1)))

theorem eventually_weightsAt_of_model_of (curve : CurveDeterminants) (v : Place K) {k : Type}
    [Field k] [Algebra K k] [Algebra (v.adicCompletion K) k]
    [IsScalarTower K (v.adicCompletion K) k] [FiniteDimensional (v.adicCompletion K) k]
    (hX : X.HasHyperbolicType) (hT : X.IsHodgeTate) (M : X.Model k) :
    X.IsHyperbolic ∧ ∀ᶠ v in cofinite, X.WeightsAt v := by
  have good : ∀ᶠ p : ℕ in cofinite, p ≠ 2 ∧ (p.Prime → (p : 𝓞 K) ∉ v.asIdeal) :=
    (eventually_cofinite_ne 2).and
      ((eventually_places_over (eventually_cofinite_ne v)).mono fun _ h hp hv => h hp v hv rfl)
  obtain ⟨p, hp, ⟨odd, hv⟩, h⟩ :=
    (Nat.infinite_setOfPred_prime.frequently_cofinite.and_eventually (good.and hT)).exists
  have : Fact p.Prime := ⟨hp⟩
  replace hX := isHyperbolic_of_model_of hecke conversion weight curve v hX M odd (hv hp) h
  refine ⟨hX, eventually_weightsAt_of_weilWeight conversion weight hecke balanced hX hT ?_⟩
  filter_upwards [good] with p ⟨odd, hv⟩ hp
  obtain ⟨Y, V, hN⟩ := exists_layer_ne_zero p hX
  exact ⟨Y, V, hN, (curve.weilWeight K k v X hX.type M p Y odd (hv hp.out)).1 V⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong

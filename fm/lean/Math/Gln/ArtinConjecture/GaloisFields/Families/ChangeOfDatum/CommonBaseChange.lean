import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.TwoAlteredData
import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.Bijectivity
import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.EigenvalueIntegrality
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

theorem above {A T K : Type} [CommRing A] [CommRing T] [Field K] [IsAlgClosed K] [Algebra A T]
    [Algebra.IsIntegral A T] (x0 : A →+* K) {t : T} (ht : ∀ y : T →+* K, y.comp (algebraMap A T) = x0 → y t ≠ 0) :
    ∃ k : A, x0 k ≠ 0 ∧ t ∣ algebraMap A T k := by
  by_contra hc
  push Not at hc
  let P := RingHom.ker x0
  have hP : P.IsPrime := RingHom.ker_isPrime x0
  obtain ⟨Q, htQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := T) P (Ideal.span {t})
    (fun k hk => by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hk
      exact RingHom.mem_ker.2 (not_not.1 fun h => hc k h hk))
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have : IsDomain (T ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  let algK : Algebra (A ⧸ P) K := (RingHom.kerLift x0).toAlgebra
  have : FaithfulSMul (A ⧸ P) (T ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.2 ?_
    have hab' : Ideal.Quotient.mk Q (algebraMap A T a) = Ideal.Quotient.mk Q (algebraMap A T b) := hab
    rw [Ideal.Quotient.eq, ← map_sub] at hab'
    rw [show P = Q.comap (algebraMap A T) from hQP.symm]
    exact hab'
  have : FaithfulSMul (A ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective x0)
  have : Algebra.IsIntegral (A ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.tower_top A
  have : Algebra.IsAlgebraic (A ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let y : T ⧸ Q →ₐ[A ⧸ P] K := IsAlgClosed.lift
  refine ht (y.toRingHom.comp (Ideal.Quotient.mk Q)) (RingHom.ext fun a => y.commutes (Ideal.Quotient.mk P a)) ?_
  show y (Ideal.Quotient.mk Q t) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (htQ (Ideal.subset_span rfl)), map_zero]

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

theorem read (hUp : Up) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) {A A2 : Alt D} (hσ : A.σ = A2.σ) {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {𝔊2 : Loci A2.dat c} {φ2 : RamanujanSelberg.G A2.dat.K A2.dat.N → ℂ}
    (𝓕2 : FamilyThroughAnchor 𝔊2 φ2) {𝔊E : Loci A.dat c} {φE : RamanujanSelberg.G A.dat.K A.dat.N → ℂ} (𝓕E : FamilyThroughAnchor 𝔊E φE)
    {f : 𝓕E.TT →+* 𝓕.TT} (hf : IsFamilyBaseChangeMap 𝓕E 𝓕 (alteredLiesOver A) f) {f2 : 𝓕E.TT →+* 𝓕2.TT}
    (hf2 : IsFamilyBaseChangeMap 𝓕E 𝓕2 (alteredLiesOverAltered A2 A hσ) f2) (b2 : Function.Bijective f2) (w : RamanujanSelberg.Pl D.K)
    (hoff : Off A2.dat fun _ => w) : ∃ (H : 𝓕.TT[X]) (h : 𝓕.A), 𝓕.x0 h ≠ 0 ∧
    ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 → ∃ a : ℕ → Multiset ℂ,
      (∀ᶠ n in NatHyperfilter₂, SatAt w (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp B (a n)) (H.map x) := by
  obtain ⟨H2, C2, rfl, hH2, -⟩ := hUp.spec B A2.dat c 𝔊2 𝓕2.ok.1 𝓕2.can
  have hP2 := (hFk B A2.dat c H2 C2 𝓕2.can hH2).2 φ2 𝓕2
  let g : 𝓕2.TT →+* 𝓕.TT := f.comp (RingEquiv.ofBijective f2 b2).symm.toRingHom
  have hg : ∀ t, g (f2 t) = f t := fun t => congrArg f ((RingEquiv.ofBijective f2 b2).symm_apply_apply t)
  have gf : g.comp f2 = f := RingHom.ext hg
  have gS : ∀ s : WeightDiamondIwasawaAlgebra D c, g (algebraMap (WeightDiamondIwasawaAlgebra A2.dat c) 𝓕2.TT s) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT s := fun s => by
    obtain ⟨u, rfl⟩ := (sm_bijective_of_field_eq (alteredLiesOverAltered A2 A hσ) c rfl).2 s
    rw [← hf2.1.1 u, hg, hf.1.1 u]
    rfl
  obtain ⟨-, -, ⟨J, ⟨a, haJ, ha0⟩, hJ, -⟩, lift, -, -⟩ := facts hUp hFk 𝓕
  obtain ⟨-, -, ⟨J2, ⟨a2, haJ2, ha20⟩, hJ2, -⟩, lift2, cl2, -⟩ := facts hUp hFk 𝓕2
  obtain ⟨-, -, ⟨JE, ⟨aE, haJE, haE0⟩, hJE, -⟩, liftE, -, uniqE⟩ := facts hUp hFk 𝓕E
  obtain ⟨X0, hX0, uX0⟩ := lift _ 𝓕.x0 ((hJ _ _).2 ⟨a, haJ, ha0⟩)
  obtain ⟨X2, hX2, -⟩ := lift2 _ 𝓕2.x0 ((hJ2 _ _).2 ⟨a2, haJ2, ha20⟩)
  have eX : X0.comp g = X2 := by
    have e := (liftE _ 𝓕E.x0 ((hJE _ _).2 ⟨aE, haJE, haE0⟩)).unique (hf.2.2.1 X0 hX0) (hf2.2.2.1 X2 hX2)
    refine RingHom.ext fun t => ?_
    obtain ⟨u, rfl⟩ := b2.2 t
    show X0 (g (f2 u)) = X2 (f2 u)
    rw [hg]
    exact DFunLike.congr_fun e u
  obtain ⟨-, -, -, hD, hD0, hhD⟩ := hf
  obtain ⟨-, -, -, h2, h20, hh2⟩ := hf2
  have hint : Algebra.IsIntegral 𝓕.A 𝓕.TT :=
    inferInstanceAs (Algebra.IsIntegral 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)))
  obtain ⟨k, hk0, d, hd⟩ := above 𝓕.x0 (t := g (algebraMap _ _ (a2 * h2))) fun y hy => by
    obtain rfl := uX0 y hy
    show (y.comp g) (algebraMap _ _ (a2 * h2)) ≠ 0
    rw [eX, ← RingHom.comp_apply, hX2, map_mul]
    exact mul_ne_zero ha20 h20
  refine ⟨(𝓕2.FamilyHeckePolynomial fun _ => w).map g, hD * k, by rw [map_mul]; exact mul_ne_zero hD0 hk0, fun χ x Fs hA' hne => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff] at hne
  obtain ⟨χE, FsE, hAE, hbc⟩ := hhD χ x Fs hA' hne.1
  have hne2 : x.comp g (algebraMap _ _ (a2 * h2)) ≠ 0 := fun z => hne.2 (by
    rw [hd, map_mul, ← RingHom.comp_apply, z, zero_mul])
  rw [map_mul, map_mul, mul_ne_zero_iff] at hne2
  have hcl : 𝓕2.Cl (car A2 χ) (x.comp g) := by
    refine ⟨(hJ2 _ ((x.comp g).comp (algebraMap _ _))).2 ⟨a2, haJ2, hne2.1⟩, hA'.1.2.1, ?_⟩
    have : (x.comp g).comp (algebraMap (WeightDiamondIwasawaAlgebra A2.dat c) 𝓕2.TT) = x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) :=
      RingHom.ext fun s => congrArg x (gS s)
    rw [this]
    exact hA'.1.2.2
  obtain ⟨Fs2, hA2'⟩ := cl2 _ _ hcl
  obtain ⟨χE', FsE', hAE', hbc2⟩ := hh2 _ _ Fs2 hA2' hne2.2
  rw [RingHom.comp_assoc, gf] at hAE'
  obtain rfl : χE = χE' := evSr_char hS hAE.1.2.2 hAE'.1.2.2
  obtain ⟨a', ha', hlim⟩ := hP2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ Fs2 (fun _ => w) hA2' hoff
  refine ⟨a', ?_, by rw [Polynomial.map_map]; exact hlim⟩
  obtain ⟨f1', hf1', -⟩ := hAE.2.1
  obtain ⟨f2', hf2', -⟩ := hAE'.2.1
  filter_upwards [ha', hf1', hf2', hbc, hbc2, uniqE _ _ _ _ _ hAE hAE' rfl] with n ⟨ψ, q1, q2, q3⟩ c1 c2 d1 d2 u
  refine ⟨ψ, ?_, q2, q3⟩
  have c3 : EvF n χE (FsE' n) (f1' n) := (u _ _ c1.2 c2.2).symm ▸ c2.2
  rw [pair (K := D.K) rfl d1 d2 (sat_eq (D := A.dat) (χ := χE) (cuspidal_of_isForm c1.1) (cuspidal_of_isForm c2.1) c1.2 c3)]
  exact q1

end ArtinGaloisProofs.F9_two

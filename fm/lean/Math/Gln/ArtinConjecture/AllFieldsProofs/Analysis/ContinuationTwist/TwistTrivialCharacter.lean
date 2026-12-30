import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistContinuation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
set_option autoImplicit false
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistRoot
open PadicInt

theorem padic_eq_one {p : ℕ} [Fact p.Prime] (hp1 : Odd p) {y : ℤ_[p]} (hd : (p : ℤ_[p]) ∣ y - 1) (hf : IsOfFinOrder y) : y = 1 := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have hp := PadicInt.prime_p (p := p)
  have hx : ¬ (p : ℤ_[p]) ∣ y := fun h => hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub h hd))
  have hxa : ¬ (p : ℤ_[p]) ∣ y ^ p ^ a := fun h => hx (hp.dvd_of_dvd_pow h)
  have hda : (p : ℤ_[p]) ∣ y ^ p ^ a - 1 := hd.trans (by simpa using sub_dvd_pow_sub_pow y 1 (p ^ a))
  have hm' : ¬ (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
    rw [← PadicInt.norm_lt_one_iff_dvd,
      (PadicInt.norm_natCast_eq_one_iff (p := p)).2 ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hm)]
    exact lt_irrefl 1
  have E1 := emultiplicity_pow_sub_pow_of_prime hp (x := y ^ p ^ a) (y := 1) hda hxa hm'
  have E2 := emultiplicity_pow_prime_pow_sub_pow_prime_pow hp hp1 (x := y) (y := 1) hd hx a
  rw [one_pow, ← pow_mul, e, sub_self, emultiplicity_zero] at E1
  rw [one_pow] at E2
  rw [E2] at E1
  by_contra hne
  have fin := FiniteMultiplicity.of_not_isUnit hp.not_isUnit (sub_ne_zero.2 hne)
  rw [fin.emultiplicity_eq_multiplicity] at E1
  exact absurd E1.symm (by norm_cast)

section
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Torus K}
  {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C]

theorem character_eq_one_of_norm_eq_one {χ₀ : Chars 𝒯.G C} {k : ℤ} {ρ : ℝ} (hρ : ρ < 1) (h1 : ∀ g, ‖(χ₀ g : C) - 1‖ ≤ ρ)
    (ca : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (χ₀ (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (Loc.algHom (fun _ => k) u : ℂ_[p])) :
    ∀ d ∈ 𝒯.E.D, 𝒯.E.ℓ d = 1 → χ₀ d = 1 := by
  intro d hd hl
  obtain ⟨u, hu, rfl⟩ := 𝒯.alone.onto d hd
  have l0 : Vec.logNorm (u : K) = 0 := (𝒯.S.ker u hu).1 hl
  set n := Algebra.norm ℚ_[p] (u : K)
  have e : ClassicalWeights.NormToPadicComplex (u : K) = algebraMap ℚ_[p] ℂ_[p] n := by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], Algebra.norm_eq_prod_embeddings, map_prod]; rfl
  have one : ‖n‖ = 1 := by
    rw [← norm_algebraMap' ℂ_[p], ← e, ClassicalWeights.Nm_eq_prod_embIn, norm_prod]; simp only [Vec.FarTwistSite.norm_embIn, hu, Finset.prod_const_one]
  have fo : IsOfFinOrder n := by
    have a := ArtinSoluble.P.padicLog_algebraMap (p := p) one
    rw [show ArtinSoluble.P.padicLogarithm n = 0 from l0, map_zero] at a
    obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 ((ArtinSoluble.P.padicLogarithm_eq_zero_iff ((norm_algebraMap' _ n).trans one)).1 a)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, (algebraMap ℚ_[p] _).injective ((map_pow _ n m).trans (hm1.trans (map_one _).symm))⟩
  have n0 : n ≠ 0 := fun h => by simp [h] at one
  have onek : ‖n ^ k‖ = 1 := by rw [norm_zpow, one, one_zpow]
  have ck : (χ₀ (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (algebraMap ℚ_[p] ℂ_[p] (n ^ k)) := by
    rw [ca u hu, ClassicalWeights.algHom_const_eq_norm_zpow, map_zpow₀, e]
    simp only [map_zpow₀]
  let y : ℤ_[p] := ⟨n ^ k, onek.le⟩
  have hy : y = 1 := by
    refine padic_eq_one (Nat.Prime.odd_of_ne_two Fact.out (by have := (Fact.out : 7 ≤ p); omega)) ?_ ?_
    · rw [← PadicInt.norm_lt_one_iff_dvd]
      have := h1 (𝒯.S.π u)
      rw [ck, ← map_one (algebraMap ℂ_[p] C), ← map_sub, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap',
        norm_algebraMap'] at this
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
      exact this.trans_lt hρ
    · obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Subtype.ext ?_⟩
      show (n ^ k) ^ m = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm1, one_zpow]
  have : n ^ k = 1 := congrArg Subtype.val hy
  exact Units.ext (by rw [ck, this, map_one, map_one, Units.val_one])
end

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistRoot

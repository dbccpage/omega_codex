import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.CharacterContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open scoped An

theorem character_eq_cycPow_on_units_of_reciprocity {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯₂ : An.Torus K) {R : Type} [CommRing R]
    [PComplete p R] [Algebra (Z2 p) R] {e : ℤ} (a₂ : 𝒯₂.G →* Rˣ)
    (loc : ∀ s : Blk.weil K, a₂ (𝒯₂.S.π (recip s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ e)) :
    ∀ z : (↥K)ˣ, ‖(z : ↥K)‖ = 1 → (a₂ (𝒯₂.S.π z) : R) = algebraMap (Z2 p) R (An.cycPow e (z : ↥K)) := by
  have cl : ∀ t : Blk.weil K, Blk.deg t.1 = 0 → EF.Op.cyc (recip t : ↥K) = ((Blk.cyc t.1 : ℤ_[p]ˣ) : ℤ_[p]) := by
    intro t ht
    have hn := Blk.algNorm_recip t
    rw [ht, zpow_zero, mul_one] at hn
    have hu : ‖((Blk.cyc t.1 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
      rw [PadicInt.padic_norm_e_of_padicInt]; exact (PadicInt.isUnit_iff).1 (Blk.cyc t.1).isUnit
    have hne : ((Blk.cyc t.1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
    have hv : ((Blk.cyc t.1 : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
      have h2 := Padic.norm_eq_zpow_neg_valuation hne
      rw [hu] at h2
      have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have h3 : -((Blk.cyc t.1 : ℤ_[p]) : ℚ_[p]).valuation = 0 :=
        zpow_right_injective₀ (zero_lt_one.trans h1) h1.ne' (h2.symm.trans (zpow_zero _).symm)
      exact neg_eq_zero.1 h3
    unfold EF.Op.cyc
    rw [hn, hv, zpow_zero, div_one]
    exact @Function.leftInverse_invFun _ _ ⟨(0 : ℤ_[p])⟩ _ Subtype.coe_injective _
  intro z hz1
  obtain ⟨s, rfl⟩ := Blk.recip_surjective (K := K) z
  have hdeg : Blk.deg (s ^ e).1 = 0 := by
    refine (Blk.Sen.norm_recip_eq_one (s ^ e)).1 ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, hz1, one_zpow]
  have hpow : ((recip s : (↥K)ˣ) : ↥K) ^ e = ((recip (s ^ e) : (↥K)ˣ) : ↥K) := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rw [loc s]
  unfold An.cycPow
  rw [hpow, cl _ hdeg, ← RingHom.comp_apply, ← padicIntHom_unique ((algebraMap (Z2 p) R).comp Vec.toUnramifiedQuadraticIntegers)]
  congr 2
  show fixingCyclotomicCharacter (weilToGalois s) ^ e = fixingCyclotomicCharacter (weilToGalois (s ^ e))
  rw [map_zpow, map_zpow]

theorem exists_chars_coe_eq_comp {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {R : Type} [CommRing R]
    [IsLocalRing R] [PComplete p R] {A : Type} [NormedField A] (ι : R →+* A)
    (hι : ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ), ∀ a ∈ maximalIdeal R ^ k, ‖ι a‖ ≤ M * ρ ^ k)
    (a₂ : G →* Rˣ) (small : ∀ g, (a₂ g).1 - 1 ∈ maximalIdeal R) :
    ∃ χ₀ : Chars G A, ∀ g, (χ₀ g : A) = ι (a₂ g) := by
  have hc := continuous_point_char ι hι a₂ small
  refine ⟨{ toMonoidHom := (Units.map ι.toMonoidHom).comp a₂, continuous_toFun := ?_ }, fun g => rfl⟩
  exact Units.isEmbedding_val₀.continuous_iff.2 hc

end ArtinAllFieldsProofs.RetractionTameTwist

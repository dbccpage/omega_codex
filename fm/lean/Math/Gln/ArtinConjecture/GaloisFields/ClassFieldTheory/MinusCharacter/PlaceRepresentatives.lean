import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.RealSubfield
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem nat_ne_bot (P₀ : Ideal Zb) (hm : P₀.IsMaximal) : ∃ n : ℕ, n ≠ 0 ∧ (n : Zb) ∈ P₀ := by
  have hmax : (P₀.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ P₀
  have hb : P₀.under ℤ ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax Int.not_isField
  obtain ⟨m, hm1, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine ⟨m.natAbs, Int.natAbs_ne_zero.2 hm0, ?_⟩
  obtain ⟨k, hk⟩ := Int.dvd_natAbs.2 (dvd_refl m)
  have h1 : (m : Zb) ∈ P₀ := by simpa [Ideal.under, Ideal.mem_comap] using hm1
  have := Ideal.mul_mem_right (k : Zb) P₀ h1
  rw [← Int.cast_mul, ← hk, Int.cast_natCast] at this
  exact this

theorem smul_nat (s : G) (Q : Ideal Zb) (n : ℕ) : (n : Zb) ∈ s • Q ↔ (n : Zb) ∈ Q := by
  have e : s⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) n
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]


theorem reps (p : ℕ) [hp : Fact p.Prime] (F E K Kp : Fld) [NumberField K] [NumberField Kp]
    (hFKp : F ≤ Kp) (pl : AutomorphicRepresentationsGL.Plus Kp K) (c₀ : G) (c₀1 : c₀ ∈ Gal Kp) (c₀2 : c₀ ∉ Gal K) (c₀E : c₀ ∉ Gal E)
    (hEK : E ≤ K) (hnE : ∀ g ∈ Gal F, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E)
    (T : Finset (Ideal Zb)) (hT : ∀ P₀ ∈ T, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Dec P₀ ⊓ Gal F ≤ Gal E ⊓ Gal (AutomorphyLiftingStatement.cyc p)) :
    ∃ (J : Type) (_ : Finite J) (R : J → Ideal Zb), (∀ j, (R j).IsMaximal) ∧
      (∀ j j', Same Kp (R j) (R j') → j = j') ∧ (∀ j, (p : Zb) ∉ R j) ∧
      (∀ j, Dec (R j) ⊓ Gal Kp ≤ Gal K) ∧ (∀ j, Dec (R j) ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc p)) ∧
      (∀ j, ∃ P₀ ∈ T, ArtinGalois.Data.LieOverSamePlace F (R j) P₀) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → ∀ P₀ ∈ T, ArtinGalois.Data.LieOverSamePlace F Q P₀ → ∃ j, Same Kp (R j) Q) := by
  classical
  have hnz : ∀ P₀ ∈ T, ∃ n : ℕ, n ≠ 0 ∧ (n : Zb) ∈ P₀ := fun P₀ h0 => nat_ne_bot P₀ (hT P₀ h0).1
  choose! nn hnn0 hnnP using hnz
  let N : ℕ := ∏ P₀ ∈ T, nn P₀
  have N0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun P₀ h => hnn0 P₀ h
  let Js : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 Kp)) := {v | ∃ P₀ ∈ T, ∃ Q : Ideal Zb, Q.IsMaximal ∧
    Q.under (𝓞 Kp) = v.asIdeal ∧ ArtinGalois.Data.LieOverSamePlace F Q P₀}
  have fJ : Finite Js := by
    have fS : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 Kp) | (N : 𝓞 Kp) ∈ v.asIdeal}.Finite :=
      (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 Kp)}) (by simpa using N0)).subset
        fun v hv => Ideal.dvd_span_singleton.2 hv
    refine (fS.subset ?_).to_subtype
    rintro v ⟨P₀, h0, Q, hQ, hu, hs⟩
    have h1 : (nn P₀ : Zb) ∈ Q := by
      rw [← nat_mem_under F Q, hs, nat_mem_under]; exact hnnP P₀ h0
    have h2 : (nn P₀ : 𝓞 Kp) ∈ v.asIdeal := by rw [← hu, nat_mem_under]; exact h1
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nn h0
    show (N : 𝓞 Kp) ∈ v.asIdeal
    rw [show N = nn P₀ * k from hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h2
  let R : Js → Ideal Zb := fun j => Classical.choose (WeilDeligneTheory.exists_over Kp j.1)
  have hR : ∀ j, (R j).IsMaximal ∧ (R j).under (𝓞 Kp) = j.1.asIdeal :=
    fun j => Classical.choose_spec (WeilDeligneTheory.exists_over Kp j.1)
  have hRF : ∀ j, ∃ P₀ ∈ T, ∃ g ∈ Gal F, R j = g • P₀ := fun j => by
    obtain ⟨P₀, h0, Q, hQ, hu, hs⟩ := j.2
    have := (hR j).1.isPrime
    have := hQ.isPrime
    have := (hT P₀ h0).1.isPrime
    obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes Kp (R j) Q ((hR j).2.trans hu.symm)
    have e1 : (R j).under (𝓞 F) = P₀.under (𝓞 F) := (Same.under ⟨g, CharactersWithLocalConditions.Gal_anti hFKp hg, e⟩).trans hs
    obtain ⟨g', hg', e'⟩ := CharactersWithLocalConditions.trans_primes F P₀ (R j) e1.symm
    exact ⟨P₀, h0, g', hg', e'⟩
  refine ⟨Js, fJ, R, fun j => (hR j).1, fun j j' e => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun Q hQ P₀ h0 hs => ?_⟩
  · have := Same.under e
    rw [(hR j).2, (hR j').2] at this
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext this)
  · obtain ⟨P₀, h0, g, -, e⟩ := hRF j
    rw [e, smul_nat]; exact (hT P₀ h0).2.1
  · obtain ⟨P₀, h0, g, hg, e⟩ := hRF j
    rintro d ⟨hd1, hd2⟩
    rw [e] at hd1
    have m1 := mem_Dec_smul.1 hd1
    have m2 : g⁻¹ * d * g ∈ Gal F := mul_mem (mul_mem (inv_mem hg) (CharactersWithLocalConditions.Gal_anti hFKp hd2)) hg
    have m3 := ((hT P₀ h0).2.2 ⟨m1, m2⟩).1
    have dE : d ∈ Gal E := by simpa [mul_assoc] using hnE g hg _ m3
    by_contra hdK
    have := AutomorphicRepresentationsGL.La.P.idx pl hd2 c₀1 hdK c₀2
    have h4 : d * c₀ ∈ Gal E := CharactersWithLocalConditions.Gal_anti hEK this
    exact c₀E (by simpa using mul_mem (inv_mem dE) h4)
  · obtain ⟨P₀, h0, g, hg, e⟩ := hRF j
    rintro d ⟨hd1, hd2⟩
    rw [e] at hd1
    have m1 := mem_Dec_smul.1 hd1
    have m2 : g⁻¹ * d * g ∈ Gal F :=
      mul_mem (mul_mem (inv_mem hg) (CharactersWithLocalConditions.Gal_anti (hFKp.trans (AutomorphicRepresentationsGL.La.P.le pl)) hd2)) hg
    have m3 := ((hT P₀ h0).2.2 ⟨m1, m2⟩).2
    simpa [mul_assoc] using PolarisedDeformation.df3.cyc_normal (g := g) m3
  · obtain ⟨P₀, h0, g, hg, e⟩ := hRF j
    refine ⟨P₀, h0, ?_⟩
    show (R j).under (𝓞 F) = P₀.under (𝓞 F)
    exact (Same.under ⟨g, hg, e⟩).symm
  · have hv : CharactersWithLocalConditions.placeUnderMaximalIdeal₃ Kp Q ∈ Js := ⟨P₀, h0, Q, hQ, rfl, hs⟩
    refine ⟨⟨_, hv⟩, ?_⟩
    have := (hR ⟨_, hv⟩).1.isPrime
    have := hQ.isPrime
    exact CharactersWithLocalConditions.trans_primes Kp (R ⟨_, hv⟩) Q ((hR _).2.trans rfl)

end ArtinGaloisProofs.GlobalMinusCharacter

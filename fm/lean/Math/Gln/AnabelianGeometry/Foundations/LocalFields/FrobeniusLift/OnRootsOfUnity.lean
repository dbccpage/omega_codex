import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.CyclotomicUnion
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.OnRootsOfUnity
open Polynomial IntermediateField PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement PadicSections.G.ArtinSchreierPicard.CyclotomicUnion

variable {l : ℕ} [Fact l.Prime]

theorem exists_frobenius_lift_on_rootsOfUnity (hG0 : G0) : ∃ Φ : Au l, Iso Φ ∧ ∀ (ζ : ℂ_[l]) (N : ℕ), 0 < N → ¬ l ∣ N → ζ ^ N = 1 → Φ ζ = ζ ^ l := by
  have halg : Algebra.IsAlgebraic ℚ_[l] (⨆ n, E l n : IntermediateField ℚ_[l] ℂ_[l]) :=
    isAlgebraic_iSup fun n => by haveI := adjoin.finiteDimensional (hint (l := l) n); infer_instance
  obtain ⟨Φ, hΦi, hΦ⟩ := (hG0 l).2.1 (⨆ n, E l n) (f0 : (⨆ n, E l n : IntermediateField ℚ_[l] ℂ_[l]) →ₐ[ℚ_[l]] ℂ_[l]) halg
  refine ⟨Φ, hΦi, fun ζ N hN hlN hζ => ?_⟩
  have hζM : ζ ^ PrimeToFactorial l N = 1 := by obtain ⟨c, hc⟩ := dvd_primeToFactorial hN hlN; rw [hc, pow_mul, hζ, one_pow]
  have hζE : ζ ∈ E l N := root_mem hζM
  have hζK : ζ ∈ (⨆ n, E l n : IntermediateField ℚ_[l] ℂ_[l]) := (le_iSup (E l) N) hζE
  have h1 := hΦ ⟨ζ, hζK⟩
  have h2 := f0_apply N ζ hζE hζK
  have h3 := fE_eq_pow_of_pow_eq_one N ⟨ζ, hζE⟩ hζM
  exact h1.trans (h2.trans h3)

theorem gk_inv_mul {k : FinitePadicSubfield l} {x y : Au l} (hx : IsIsometryFixingField k x) (hy : IsIsometryFixingField k y) : IsIsometryFixingField k (x⁻¹ * y) := by
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · show ‖x⁻¹ (y z)‖ = ‖z‖; rw [FrobeniusLiftReduction.iso_inv hx.1, hy.1]
  · show x.symm (y a) = a
    rw [hy.2 a ha, RingEquiv.symm_apply_eq, hx.2 a ha]

theorem iso_pow₂ {Φ : Au l} (h : Iso Φ) (n : ℕ) : Iso (Φ ^ n) := fun z => FrobeniusLiftFixingFiniteSet.iso_pow h n z

theorem pow_act {Φ : Au l} {N : ℕ} (hΦ : ∀ ζ : ℂ_[l], ζ ^ N = 1 → Φ ζ = ζ ^ l) (d : ℕ) :
    ∀ ζ : ℂ_[l], ζ ^ N = 1 → (Φ ^ d) ζ = ζ ^ l ^ d := by
  induction d with
  | zero => intro ζ _; simp
  | succ d ih =>
    intro ζ hζ
    have h1 : (ζ ^ l) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    rw [pow_succ, show (Φ ^ d * Φ) ζ = (Φ ^ d) (Φ ζ) from rfl, hΦ ζ hζ, ih _ h1, ← pow_mul, pow_succ']

theorem fu (hG0 : G0) : FrobeniusLiftOnRootsOfUnity := by
  intro l _ k
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_frobenius_lift_on_rootsOfUnity (l := l) hG0
  obtain ⟨k', hkk', -, T, -, hT2⟩ := (hG0 l).2.2.2.2 k
  let c : ℕ → T := fun a => ⟨_, ((hT2 (Φ ^ a) (iso_pow₂ hΦi a)).exists.choose_spec).1⟩
  have hc : ∀ a, IsIsometryFixingField k' ((c a : Au l)⁻¹ * Φ ^ a) := fun a => ((hT2 (Φ ^ a) (iso_pow₂ hΦi a)).exists.choose_spec).2
  have key : ∀ a b, a < b → c a = c b → ∃ (σ : Au l) (f : ℕ), 0 < f ∧ IsIsometryFixingField k σ ∧
      ∀ (ζ : ℂ_[l]) (n : ℕ), 0 < n → ¬ l ∣ n → ζ ^ n = 1 → σ ζ = ζ ^ l ^ f := by
    intro a b hlt hcab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    refine ⟨Φ ^ d, d, by omega, ?_, fun ζ n hn hln hζ => pow_act (fun z hz => hΦ z n hn hln hz) d ζ hζ⟩
    have h1 := gk_inv_mul (hc a) (hc (a + d))
    rw [hcab] at h1
    have e : ((c (a + d) : Au l)⁻¹ * Φ ^ a)⁻¹ * ((c (a + d) : Au l)⁻¹ * Φ ^ (a + d)) = Φ ^ d := by
      rw [pow_add]; group
    rw [e] at h1
    exact ⟨h1.1, fun x hx => h1.2 x (hkk' hx)⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h he
  · exact key b a h he.symm

end PadicSections.G.ArtinSchreierPicard.OnRootsOfUnity

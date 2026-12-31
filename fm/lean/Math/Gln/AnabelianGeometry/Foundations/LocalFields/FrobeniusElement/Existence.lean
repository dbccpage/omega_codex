import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusElement.FiniteLevel
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.EqualizerField
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

set_option maxHeartbeats 1000000 in
theorem existsFrobeniusOfDegreeTwoMul_holds (hG0 : PadicSections.G.SectionDatumSenTheory.G0) : ExistsFrobeniusOfDegreeTwoMul := by
  intro l _ k ρ f R _ P
  have hk : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖c ^ l ^ (2 * f) - c‖ < 1 := fun c hc h1 =>
    ((P.cs ⟨c, hc⟩).2.2.2.2.1 h1).2.2.trans_lt P.ul.2.2.2.1
  have hlev : ∀ n, ∃ g : Au l, IsIsometryFixingField k g ∧ ∀ ζ : ℂ_[l], ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l n = 1 → g ζ = ζ ^ l ^ (2 * f) := fun n =>
    exists_aut_rootOfUnity_eq_pow hG0 k (2 * f) hk _ (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.cyclotomicLevel_pos n) (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.not_dvd_cyclotomicLevel n) _ (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hθ n)
  choose g hGk hg using hlev
  let A : ℕ → (ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) := fun n => IsometryAlgHom hG0 (g n) (hGk n).1
  have hKle : ∀ a c, a ≤ c → (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l a) ≤ AlgHomEqualizerField (A a) (A c) := by
    intro a c hac
    refine sup_le (fun x hx => ?_) ?_
    · show (g a) x = (g c) x
      rw [(hGk a).2 x hx, (hGk c).2 x hx]
    · rw [adjoin_simple_le_iff]
      show (g a) _ = (g c) _
      have h1 := (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hθ (l := l) a).pow_eq_one
      rw [hg a _ h1, hg c _ (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.pow_primeToFactorial_eq_one_of_le hac h1)]
  have hmono : Monotone (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n)) := fun a c h => sup_le_sup_left (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.mono h) _
  let F0 : ∀ n, (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n).toSubalgebra →ₐ[ℚ_[l]] ℂ_[l] := fun n => (A n).comp ((k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n)).toSubalgebra.val
  have hdir : Directed (· ≤ ·) (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n).toSubalgebra) :=
    Monotone.directed_le (fun a c h => toSubalgebra_le_toSubalgebra.mpr (hmono h))
  have hf : ∀ (a c : ℕ) (h : (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l a).toSubalgebra ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l c).toSubalgebra), F0 a = (F0 c).comp (Subalgebra.inclusion h) := by
    intro a c h
    ext ⟨x, hx⟩
    show (g a) x = (g c) x
    rcases le_total a c with hac | hca
    · exact hKle a c hac hx
    · exact (hKle c a hca (h hx)).symm
  have hT : (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l]).toSubalgebra ≤ ⨆ n, (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n).toSubalgebra := by
    rw [toSubalgebra_iSup_of_directed (Monotone.directed_le hmono)]
  let f0 := Subalgebra.iSupLift _ hdir F0 hf _ hT
  have hf0 : ∀ n x (hxK : x ∈ (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l])) (hxn : x ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n)), f0 ⟨x, hxK⟩ = (g n) x := fun n x hxK hxn =>
    Subalgebra.iSupLift_mk (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n).toSubalgebra) (⟨x, hxn⟩ : (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n).toSubalgebra) hxK
  have hfd : ∀ n, FiniteDimensional ℚ_[l] (↥(k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l])) := fun n => by
    have : FiniteDimensional ℚ_[l] k.1 := k.2
    have : FiniteDimensional ℚ_[l] (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n) := adjoin.finiteDimensional (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.hint _)
    infer_instance
  have halg : Algebra.IsAlgebraic ℚ_[l] (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l]) := isAlgebraic_iSup fun n => by have := hfd n; exact Algebra.IsAlgebraic.of_finite ℚ_[l] _
  obtain ⟨h, hhi, hh⟩ := (hG0 l).2.1 (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l]) (f0 : (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l]) →ₐ[ℚ_[l]] ℂ_[l]) halg
  have hval : ∀ n x, x ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n) → h x = (g n) x := fun n x hx => by
    have hxK : x ∈ (⨆ n, k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n : IntermediateField ℚ_[l] ℂ_[l]) := le_iSup (fun n => (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l n)) n hx
    exact (hh ⟨x, hxK⟩).trans (hf0 n x hxK hx)
  have hfixk : ∀ c ∈ k.1, h c = c := fun c hc =>
    (hval 0 c ((le_sup_left : k.1 ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l 0)) hc)).trans ((hGk 0).2 c hc)
  have hroot : ∀ (ζ : ℂ_[l]) (N : ℕ), 0 < N → ¬ l ∣ N → ζ ^ N = 1 → h ζ = ζ ^ l ^ (2 * f) := by
    intro ζ N hN hlN hζ
    have hζM : ζ ^ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.PrimeToFactorial l N = 1 := by
      obtain ⟨c, hc⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.dvd_primeToFactorial (l := l) hN hlN
      rw [hc, pow_mul, hζ, one_pow]
    have hζK : ζ ∈ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l N) := (le_sup_right : PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l N ≤ (k.1 ⊔ PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.E l N)) (PadicSections.G.ArtinSchreierPicard.FrobeniusOnCyclotomicLevel.root_mem hζM)
    rw [hval N ζ hζK, hg N ζ hζM]
  refine ⟨h, ⟨hhi, hfixk⟩, fun c hc => ?_⟩
  obtain ⟨ζ, hz, hcz⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.teich PadicSections.G.ArtinSchreierPicard.ResidueTorsion.rs c hc
  have hq0 : 0 < l ^ (2 * f) := pow_pos (Fact.out : l.Prime).pos _
  have hhz : h ζ = ζ ^ l ^ (2 * f) := by
    rcases hz with rfl | ⟨n, hn, hln, hzn⟩
    · rw [map_zero, zero_pow hq0.ne']
    · exact hroot ζ n hn hln hzn
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rcases hz with rfl | ⟨n, hn, hln, hzn⟩
    · simp
    · exact (PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hn hzn).le
  have e : h c - c ^ l ^ (2 * f) = h (c - ζ) + (ζ ^ l ^ (2 * f) - c ^ l ^ (2 * f)) := by
    rw [map_sub, hhz]; ring
  rw [e]
  refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add ?_ ?_
  · rw [hhi]; exact hcz
  · refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw hζ1 hc ?_ _
    rw [norm_sub_rev]; exact hcz
end PadicSections.G.LocalCurveModels

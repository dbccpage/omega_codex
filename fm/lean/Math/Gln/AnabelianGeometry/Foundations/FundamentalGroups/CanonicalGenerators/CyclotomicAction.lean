import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusRootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.CyclotomicSetClosed
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ConstantsStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicCuspAction

open B CyclicSubgroupClosure ConjugacyStableCyclicCoset

theorem cyc (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (hy : HR.AllGeneraHypotheses p l n g π c PL ka S₀) (hn : 1 ≤ n)
    (hY : existsRootOfParameterUpToUnit) (hsep : InertiaGroupsSeparated) {b : ℕ} (hb : 1 ≤ b) (e : E) :
    ∃ a : ℕ, (∀ ζ : HE.Cl K, ζ ^ (l ^ b) = 1 → π e ζ = ζ ^ a) ∧
      ∃ x : π.ker, (x : E) = e * c ⟨0, hn⟩ * e⁻¹ ∧ x ∈ conjugateCosetSet (c ⟨0, hn⟩) (l ^ b) a := by
  obtain ⟨hp, hl, hpl, -, hπc, hπs, hS₀, hInn, -, hDen, hFr⟩ := hy
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (HE.Cl K) p := ConstantsGaloisStable.charP_cl ka
  have hN0 : 0 < l ^ b := pow_pos hl.pos b
  have hcop : p.Coprime (l ^ b) := Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).2 hpl)
  have hNz : ((l ^ b : ℕ) : HE.Cl K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h
    have h1 : p ∣ Nat.gcd p (l ^ b) := Nat.dvd_gcd dvd_rfl h
    rw [hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hlz : ((l : HR.kF (K := K) p)) ≠ 0 := by
    intro h
    have h2 : ((l : HE.Cl K)) = 0 := by
      have h3 := congrArg (HR.kF (K := K) p).subtype h
      rwa [map_natCast, map_zero] at h3
    apply hNz
    rw [Nat.cast_pow, h2, zero_pow (by omega)]
  set c0 := c ⟨0, hn⟩ with hc0
  have hF : ∀ e ∈ CyclotomicCompatibleSet.CyclotomicConjugationSet π c0 (l ^ b), ∀ f ∈ π.ker, e * f ∈ CyclotomicCompatibleSet.CyclotomicConjugationSet π c0 (l ^ b) :=
    fun e he f hf => CyclotomicCompatibleSet.conj_mem π c0 (l ^ b) he hf rfl
      (fun ζ _ => by rw [map_mul, (MonoidHom.mem_ker).1 hf, mul_one])
  have hden : ∀ (g : HE.GK K) (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → N.Normal →
      ∃ h ∈ π '' CyclotomicCompatibleSet.CyclotomicConjugationSet π c0 (l ^ b), g⁻¹ * h ∈ N := by
    intro g N hNo hNn
    obtain ⟨u, hu, hbu, ph, n', hdeg', hfr', hgph⟩ := hDen.2.2 N hNo hNn g S₀ hS₀
    obtain ⟨d, hdeg, L, A, _, _, _, _, S, hcur, al, hmark, ph0, hF0, hK0, e, hfe, hR⟩ := hFr u hu
    have hnd : n' = d := Nat.pow_right_injective hp.two_le (hdeg'.symm.trans hdeg)
    subst hnd
    have hT : twTowHyp (HR.kF (K := K) p) L A l (Set.range S) :=
      ⟨HR.FrobeniusFixedConstants.isAlgClosed_constantField hp hchar, HR.FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hchar, hcur.1,
        hcur.2.2.2.2.1, hcur.2.2.2.2.2, hl, hlz, hcur.2.2.2.1⟩
    have hQ : (p ^ n').Coprime l := Nat.Coprime.pow_left n' ((Nat.coprime_primes hp hl).2 hpl)
    obtain ⟨x, hx, hk⟩ :=
      FrobeniusCuspPowerClass.frobenius_conj_mem_kset S hT hY hsep hb π.ker c al hmark ph0 hF0 hK0 e hR hQ ⟨0, hn⟩
    have hχe : ∀ ζ : HE.Cl K, ζ ^ (l ^ b) = 1 → π e ζ = ζ ^ (p ^ n') :=
      fun ζ hζ => FrobeniusOnRootsOfUnity.fr_root hfe hN0 (by exact_mod_cast FrobeniusOnRootsOfUnity.valN u hNz) hζ
    have he : e ∈ CyclotomicCompatibleSet.CyclotomicConjugationSet π c0 (l ^ b) := CyclotomicCompatibleSet.mem_Hs π c0 (l ^ b) hN0 hχe hx hk
    have hi := FrobeniusOnRootsOfUnity.inert_of_fr hfe hfr'
    obtain ⟨e', he'⟩ := hπs ((π e)⁻¹ * ph)
    have hutop : u ≠ ⊤ := fun h => hDen.1 (h ▸ hu)
    obtain ⟨f, hf, hfx⟩ := hInn u hutop hbu e' (he' ▸ hi)
    have hee := hfx c0 c0.2
    have hmem := CyclotomicCompatibleSet.conj_mem π c0 (l ^ b) he hf hee (fun ζ hζ => by
      rw [map_mul, he', mul_inv_cancel_left,
        FrobeniusOnRootsOfUnity.fr_root hfr' hN0 (by exact_mod_cast FrobeniusOnRootsOfUnity.valN u hNz) hζ, hχe ζ hζ])
    exact ⟨π (e * e'), ⟨_, hmem, rfl⟩, by rw [map_mul, he', mul_inv_cancel_left]; exact hgph⟩
  obtain ⟨a, -, h1, x, hx, hk⟩ :=
    ClosedKernelStableSubset.all_of_dense π hπc _ (CyclotomicCompatibleSet.Hs_closed π c0 (l ^ b) hπc) hF hden e
  exact ⟨a, h1, x, hx, hk⟩

end CyclotomicCuspAction
end G
end PadicSections

end

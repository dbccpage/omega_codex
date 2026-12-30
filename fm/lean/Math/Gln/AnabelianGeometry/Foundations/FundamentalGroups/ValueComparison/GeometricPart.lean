import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Equivariance

noncomputable section

namespace PadicSections
namespace G
namespace GeometricImageFixesRoots

open RootActionExponent PulledBackKummerCharacters

theorem geometric_image_fixes_roots (hK3 : EquivariantCharSystemTrivial) (hL1 : InertialPairOfNontrivialImage) {p l : ℕ} [Fact p.Prime] (hl : l.Prime)
    (hpl : p ≠ l) {F K' : Type} [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K']
    (hK : B.IsFunField F K') {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))} {a : ProfiniteInteger}
    (hin : IsGaloisHomToRatFuncDatum p l K' th a) {h : HE.Cl (RatFunc (ZMod p))} (h0 : h ≠ 0)
    (hfix : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → th g h = h)
    (hunit : ∀ s W, IsInertialPair p th l s W → W.valuation h = 1) :
    ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → ∀ (c : ℕ)
      (w : HE.Cl (RatFunc (ZMod p))), w ^ (l ^ c) = h → th g w = w := by
  haveI : CharP (HE.Cl K') p := HE.charP_algClosure_of_algebra (ka := F) p
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p := HE.charP_algClosure_of_algebra (ka := ZMod p) p
  have hcop : ∀ c : ℕ, Nat.Coprime p (l ^ c) := fun c =>
    Nat.Coprime.pow_right c ((Nat.coprime_primes (Fact.out) hl).2 hpl)
  obtain ⟨ζ, hζ⟩ := CompatibleRootSystems.compat (A := HE.Cl (RatFunc (ZMod p))) p l hl hpl
  obtain ⟨ξ, hξ⟩ := CompatibleRootSystems.compat (A := HE.Cl K') p l hl hpl
  have hw : ∀ c, CompatibleRootSystems.compatibleRoots hl.pos h c ^ (l ^ c) = h := CompatibleRootSystems.compatibleRoots_pow hl.pos h
  have hws := CompatibleRootSystems.compatibleRoots_succ_pow hl.pos h
  have hζp : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c) := fun c => (hζ c).1
  have hξp : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c) := fun c => (hξ c).1
  let U : Subgroup (HE.GK K') :=
    Subgroup.comap th (MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) h)
  have hU : IsOpen (U : Set (HE.GK K')) :=
    hin.cont.isOpen_preimage _ (stabilizer_isOpen_of_isIntegral h)
  have hz : ∀ g : HE.GK K', g ∈ HE.barPart (K := K') p ⊤ → ∀ c, th g (ζ c) = ζ c := by
    intro g hg c
    obtain ⟨n, hn, hzn⟩ := exists_pow_pow_eq_self_of_pow_eq_one p (l ^ c) (Nat.one_le_pow _ _ hl.pos) (hcop c) (ζ c)
      (hζp c).pow_eq_one
    exact (hin.ker g).2 hg.2 (ζ c) ⟨n, hn, hzn⟩
  have hXi : IsCompatibleGeometricCharSystem p l U (KummerCharacter₅ th ζ (CompatibleRootSystems.compatibleRoots hl.pos h) ξ) := by
    intro c
    refine ⟨fun g hgU hgb g' hg'U _ => xi_mul hl.pos hζp hξp h0 hw hgU hg'U c (hz g hgb c),
      fun g hgU _ => ⟨xi_pow hξp c g, Xi_succ_pow hl.pos hζp (fun c => (hζ c).2) hξp
        (fun c => (hξ c).2) h0 hw hws hgU c⟩, ?_⟩
    exact ⟨Subgroup.comap th (MulAction.stabilizer _ (CompatibleRootSystems.compatibleRoots hl.pos h c)),
      hin.cont.isOpen_preimage _ (stabilizer_isOpen_of_isIntegral _),
      fun g hgN hgU _ => (xi_one_iff hl.pos hζp hξp h0 hw hgU c).2 hgN⟩
  have hEq : ∀ c, ∀ s ∈ U, ∀ g ∈ U, g ∈ HE.barPart (K := K') p ⊤ →
      KummerCharacter₅ th ζ (CompatibleRootSystems.compatibleRoots hl.pos h) ξ c (s * g * s⁻¹) =
        s (KummerCharacter₅ th ζ (CompatibleRootSystems.compatibleRoots hl.pos h) ξ c g) := by
    intro c s hs g hg hgb
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have h1 : ξ 0 = 1 := by
        have := hξp 0; rw [pow_zero] at this; exact IsPrimitiveRoot.one_right_iff.1 this
      unfold KummerCharacter₅; rw [h1, one_pow, one_pow, map_one]
    · obtain ⟨P, hP1, hP2⟩ := KummerCharacterEquivariance.samePow hl hpl hin hc (hζp c).pow_eq_one
        (hξp c).pow_eq_one s
      exact KummerCharacterEquivariance.xi_conj hl.pos hζp hξp h0 hw hs hg c (hz g hgb c) hP1 hP2
  have hIn : ∀ c, ∀ w : ValuationSubring (HE.Cl K'), w ≠ ⊤ → ∀ g ∈ U,
      g ∈ HE.barPart (K := K') p ⊤ → HE.InertAt g w →
        KummerCharacter₅ th ζ (CompatibleRootSystems.compatibleRoots hl.pos h) ξ c g = 1 := by
    intro c w hw' g hg _ hgi
    exact (xi_one_iff hl.pos hζp hξp h0 hw hg c).2
      (InertiaImageFixesRoots.inertFix hl hpl hK hin hL1 h0 hfix hunit hw' hgi (hw c))
  have hK3' := hK3 p l (Fact.out) hl hpl F K' hK U hU _ hXi hEq hIn
  intro g hg c w hwc
  have hgU : th g h = h := hfix g hg
  have hgb : g ∈ HE.barPart (K := K') p ⊤ := ⟨Subgroup.mem_top g, hg⟩
  have h1 := (xi_one_iff hl.pos hζp hξp h0 hw hgU c).1 (hK3' c g hgU hgb)
  obtain ⟨j, hj⟩ := rootRel (pow_pos hl.pos c) (hζp c) h0 (hw c) hwc
  rw [← hj, map_mul, map_pow, hz g hgb c, h1]

end GeometricImageFixesRoots
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacters

noncomputable section

namespace PadicSections
namespace G

def ProPrimePartMovesRoot : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))),
    Continuous th → (∀ g, IsTrivialOnConstants p g → IsTrivialOnConstants p (th g)) →
    ∀ r : ℕ, r.Prime → r ≠ p → ∀ u : HE.Cl (RatFunc (ZMod p)), u ≠ 0 →
    (∀ g, IsTrivialOnConstants p g → th g (u ^ r) = u ^ r) →
    ∀ (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'), s ≠ ⊤ → HE.InertAt ta s →
      IsTrivialOnConstants p ta → th ta u ≠ u →
      ∃ ta' : HE.GK K', HE.IsProLElement r ta' ∧ HE.InertAt ta' s ∧ IsTrivialOnConstants p ta' ∧ th ta' u ≠ u

def FrobeniusFiniteDegreesAtConstants : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))), Function.Injective c →
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∃ T : Finset ℕ, (∀ d ∈ T, 0 < d) ∧ ∃ N : ℕ, ∀ r : ℕ, r.Prime → N < r →
      ∀ (k : Fin m → ℕ) (u : HE.Cl (RatFunc (ZMod p))), u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
      ∀ (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'), s ≠ ⊤ → HE.InertAt ta s → HE.IsProLElement r ta →
        IsTrivialOnConstants p ta → th ta u ≠ u →
        ∃ (ph : HE.GK K') (d : ℕ), d ∈ T ∧ HE.Fr p ph s d ∧ ∀ i, th ph (c i) = c i

def FrobeniusHasDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (ph : HE.GK E)
    (s : ValuationSubring (HE.Cl E)) (d : ℕ), HE.Fr p ph s d → ActsOnConstantsWithDegree p ph (ProfiniteInteger.ofNat d)

def KummerTameRelation : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ r : ℕ, r.Prime → r ≠ p → ∀ u : HE.Cl (RatFunc (ZMod p)), u ≠ 0 →
    (∀ g, IsTrivialOnConstants p g → th g (u ^ r) = u ^ r) →
    ∀ (s : ValuationSubring (HE.Cl K')) (ph ta : HE.GK K') (d : ℕ), s ≠ ⊤ → HE.Fr p ph s d →
      HE.InertAt ta s → IsTrivialOnConstants p ta →
      th (ph * ta * ph⁻¹) u / u = (th ta u / u) ^ (p ^ d)

def AutomorphismDegreeExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (g : HE.GK E), ∃ e : ProfiniteInteger, ActsOnConstantsWithDegree p g e

theorem pow_eq_self_of_pow_eq_one_of_mod_eq_one {Y : Type} [Field Y] (r M : ℕ) (z : Y) (hz : z ^ r = 1) (hM : M % r = 1) :
    z ^ M = z := by
  conv_lhs => rw [← Nat.div_add_mod M r, hM, pow_add, pow_mul, hz, one_pow, one_mul, pow_one]

theorem pow_orderOf_mod_prime_eq_one (p r : ℕ) (hr : r.Prime) (n : ℕ) (hn : n = orderOf (p : ZMod r)) :
    p ^ n % r = 1 := by
  have h1 : ((p ^ n : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    rw [Nat.cast_pow, hn, pow_orderOf_eq_one, Nat.cast_one]
  rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h1, Nat.mod_eq_of_lt hr.one_lt]

theorem ramifiedKummerFiniteDegrees_of_tameRelation (hR1 : ProPrimePartMovesRoot) (hR2 : FrobeniusFiniteDegreesAtConstants)
    (hR3 : FrobeniusHasDegree) (hR4 : KummerTameRelation) (hR7 : AutomorphismDegreeExists) :
    RamifiedKummerFiniteDegrees := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin m c hcinj hck
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  obtain ⟨T, hT, N, hFin⟩ := hR2 hC hN hH h0 p l hl hpl F K' hK th a hin m c hcinj hck
  refine ⟨T, hT, max N p, ?_⟩
  intro r hr hrN n hn k u hu s ta hs hta hgeo hmv
  have : Fact r.Prime := ⟨hr⟩
  have hrN' : N < r := lt_of_le_of_lt (le_max_left _ _) hrN
  have hrp : r ≠ p := by
    intro h; have := lt_of_le_of_lt (le_max_right _ _) hrN; omega
  have hu0 : u ≠ 0 := by
    intro h; apply hmv; rw [h, map_zero]
  have hthc : ∀ g, IsTrivialOnConstants p g → ∀ i, th g (c i) = c i :=
    fun g hg i => (hin.ker g).mpr hg (c i) (hck i)
  have hfix : ∀ g, IsTrivialOnConstants p g → th g (u ^ r) = u ^ r := by
    intro g hg; rw [hu]; exact map_prod_linear_factors_pow_of_fixed (th g) c (hthc g hg) _
  have hmu : ∀ g, IsTrivialOnConstants p g → ∀ z : HE.Cl (RatFunc (ZMod p)), z ^ r = 1 → th g z = z := by
    intro g hg z hz
    exact (hin.ker g).mpr hg z ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp z hz⟩
  obtain ⟨ta', hpro, hta', hgeo', hmv'⟩ := hR1 p K' th hin.cont (fun g hg => (hin.ker g).mpr hg) r hr hrp u hu0 hfix s ta hs hta hgeo hmv
  obtain ⟨ph, d, hdT, hFr, hphc⟩ := hFin r hr hrN' k u hu s ta' hs hta' hpro hgeo' hmv'
  have hdeg := hR3 p K' ph s d hFr
  obtain ⟨e, he⟩ := hR7 p (RatFunc (ZMod p)) (th ph)
  have htame := hR4 p l hl hpl F K' hK th a hin r hr hrp u hu0 hfix s ph ta' d hs hFr hta' hgeo'
  have htu0 : th ta' u = (th ta' u / u) * u := by field_simp
  set χ := th ta' u / u with hχ
  have hχr : χ ^ r = 1 := by rw [hχ, div_pow, ← map_pow, hfix ta' hgeo', div_self (pow_ne_zero _ hu0)]
  have hχ1 : χ ≠ 1 := by
    intro h; apply hmv'; rw [hχ, div_eq_one_iff_eq hu0] at h; exact h
  have hphr : th ph (u ^ r) = u ^ r := by rw [hu]; exact map_prod_linear_factors_pow_of_fixed (th ph) c hphc _
  have hinv : ∀ x, th ph (th ph⁻¹ x) = x := by
    intro x; rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have hphir : th ph⁻¹ (u ^ r) = u ^ r := by
    apply (th ph).injective; rw [hinv, hphr]
  have hzu : th ph⁻¹ u = (th ph⁻¹ u / u) * u := by field_simp
  set z := th ph⁻¹ u / u with hz
  have hzr : z ^ r = 1 := by rw [hz, div_pow, ← map_pow, hphir, div_self (pow_ne_zero _ hu0)]
  have hconj : th (ph * ta' * ph⁻¹) u / u = th ph χ := by
    have e1 : th (ph * ta' * ph⁻¹) u = th ph (th ta' (th ph⁻¹ u)) := by
      rw [map_mul, map_mul]; rfl
    have e2 : th ph z * th ph u = u := by rw [← map_mul, ← hzu, hinv]
    rw [e1, hzu, map_mul (th ta'), hmu ta' hgeo' z hzr, htu0, map_mul (th ph), map_mul (th ph),
      div_eq_iff hu0]
    linear_combination (th ph χ) * e2
  have hχk : χ ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp χ hχr⟩
  have hχn : χ ^ (p ^ (n : ℕ)) = χ := pow_eq_self_of_pow_eq_one_of_mod_eq_one r _ χ hχr (pow_orderOf_mod_prime_eq_one p r hr n hn)
  have hdegχ : th ph χ = χ ^ (p ^ (e.1 n).val) := he n χ hχk hχn
  have heq : χ ^ (p ^ d) = χ ^ (p ^ (e.1 n).val) := by rw [← hdegχ, ← hconj, htame]
  have hord : orderOf χ = r := orderOf_eq_prime hχr hχ1
  have hfin : IsOfFinOrder χ := orderOf_pos_iff.mp (by rw [hord]; exact hr.pos)
  have hmod : p ^ d ≡ p ^ (e.1 n).val [MOD r] := by
    have := hfin.pow_eq_pow_iff_modEq.mp heq; rwa [hord] at this
  refine ⟨ph, d, hdT, hdeg, e, he, ?_⟩
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [Nat.cast_pow, Nat.cast_pow] at h2
  exact h2

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.Statements

noncomputable section

namespace PadicSections
namespace G

def CommonResidueAfterScaling : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∃ u : HE.Cl (RatFunc (ZMod p)) → HE.Cl K',
      (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, u c ∈ HE.kSet (K := K') p ∧ u c ≠ 0) ∧
      {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
        ∃ t : HE.Cl K', ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p,
          s.valuation (u c * b c + j c - t) < 1}.Infinite

def ZeroOfInfinitelyManyZeros : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ d : HE.Cl K', (∀ g ∈ HE.barPart (K := K') p ⊤, g d = d) →
    {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
      s.valuation d < 1}.Infinite → d = 0

namespace ScalingByConstants

variable {K : Type} [Field K] {p : ℕ}

theorem iter {x : HE.Cl K} {n : ℕ} (h : x ^ p ^ n = x) : ∀ k : ℕ, x ^ p ^ (n * k) = x
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, iter h k, h]

theorem mul_mem {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, iter hxn m, mul_comm n m, iter hym n]

theorem inv_mem {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, hxn]⟩

theorem root_mem (hp : p.Prime) [CharP (HE.Cl K) p] {u v : HE.Cl K} (hu : u ∈ HE.kSet (K := K) p)
    {n : ℕ} (hn : 0 < n) (hv : v ^ n = u) : v ∈ HE.kSet (K := K) p := by
  classical
  have : ExpChar (HE.Cl K) p := ExpChar.prime hp
  obtain ⟨m, hm, hum⟩ := hu
  let f : ℕ → (Polynomial.nthRoots n u).toFinset := fun k =>
    ⟨v ^ p ^ (m * k), by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, pow_right_comm, hv, iter hum k]⟩
  have key : ∀ a b : ℕ, a < b → v ^ p ^ (m * a) = v ^ p ^ (m * b) → v ∈ HE.kSet (K := K) p := by
    intro a b hab heq
    refine ⟨m * (b - a), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply iterateFrobenius_inj (HE.Cl K) p (m * a)
    simp only [iterateFrobenius_def]
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hab.le, heq]
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : v ^ p ^ (m * a) = v ^ p ^ (m * b) := by
    simpa [f] using congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h heq'
  · exact key b a h heq'.symm

end ScalingByConstants

end G
end PadicSections

namespace PadicSections
namespace G

theorem kummerMatchScaling_of_commonResidueAfterScaling (hV : CommonResidueAfterScaling) (hZ : ZeroOfInfinitelyManyZeros) : KummerMatchScaling := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha h7
  obtain ⟨j, b, hbij, hjm, hb⟩ := h7
  have hAt : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c :=
    fun c hc => ⟨hbij, hjm, (hb c hc).1, (hb c hc).2⟩
  obtain ⟨u, hu, hinf⟩ := hV hC hN hH h0 p l hl hpl F K' hK th a hin ha j b hAt
  have hch : CharP (HE.Cl K') p :=
    charP_of_injective_ringHom ((algebraMap K' (HE.Cl K')).comp (algebraMap F K')).injective p
  have hp : p.Prime := Fact.out
  refine ⟨j, fun c => u c * b c, fun c hc => ⟨hbij, hjm, ?_, fun g hg => ⟨?_, ?_⟩⟩,
    fun c hc c' hc' => ?_⟩
  · intro hmem
    apply (hb c hc).1
    have h1 := ScalingByConstants.mul_mem (ScalingByConstants.inv_mem (hu c hc).1) hmem
    rwa [← mul_assoc, inv_mul_cancel₀ (hu c hc).2, one_mul] at h1
  · show g (u c * b c) = u c * b c
    rw [map_mul, hg.2 _ (hu c hc).1, ((hb c hc).2 g hg).1]
  · intro n hn hpn w w' hw hw'
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u c) hn
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact (hu c hc).2 (by rw [← hv, zero_pow hn.ne'])
    have hvk : v ∈ HE.kSet (K := K') p := ScalingByConstants.root_mem hp (hu c hc).1 hn hv
    have hw'' : (w' / v) ^ n = b c := by
      rw [div_pow, hv, hw', mul_div_cancel_left₀ _ (hu c hc).2]
    have := ((hb c hc).2 g hg).2 n hn hpn w (w' / v) hw hw''
    rw [this, map_div₀, hg.2 _ hvk]
    exact div_div_div_cancel_right₀ hv0 _ _
  · have hfix : ∀ g ∈ HE.barPart (K := K') p ⊤,
        g (u c * b c + j c - (u c' * b c' + j c')) = u c * b c + j c - (u c' * b c' + j c') := by
      intro g hg
      simp only [map_sub, map_add, map_mul, hg.2 _ (hu c hc).1, hg.2 _ (hu c' hc').1,
        ((hb c hc).2 g hg).1, ((hb c' hc').2 g hg).1, hg.2 _ (hbij.mapsTo hc),
        hg.2 _ (hbij.mapsTo hc')]
    refine sub_eq_zero.1 (hZ p F K' hK _ hfix (hinf.mono ?_))
    rintro v ⟨s, hs, hsv, t, ht⟩
    refine ⟨s, hs, hsv, ?_⟩
    have e : u c * b c + j c - (u c' * b c' + j c') =
        (u c * b c + j c - t) - (u c' * b c' + j c' - t) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (ht c hc) (ht c' hc'))

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

def PairwiseResidueAfterScaling : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∃ u : HE.Cl (RatFunc (ZMod p)) → HE.Cl K',
      (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, u c ∈ HE.kSet (K := K') p ∧ u c ≠ 0) ∧
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
        {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
          s.valuation (u c * b c + j c - (u c' * b c' + j c')) < 1}.Infinite

theorem kummerMatchScaling_of_pairwiseResidue (hV : PairwiseResidueAfterScaling) (hZ : ZeroOfInfinitelyManyZeros) : KummerMatchScaling := by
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
    exact sub_eq_zero.1 (hZ p F K' hK _ hfix (hinf c hc c' hc'))

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.OrbitSum
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.TwistedSum
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

open B V KummerReductionSourceData HE

theorem van_holds : ConstantBaseChange.ConstantBaseChangeProperties → EffectiveDivisorSumVanishing := by
  intro hBr p _ k K _ _ _ _ _ S n F _ _ ι s b hH g hg hram om N hN
  obtain ⟨hFF, hSfin, hSne, hSPl, hn, hBD, hb0, hbS⟩ := hH
  have hBD' := hBD
  obtain ⟨hιk, -, hfixι, hfrob⟩ := hBD'
  obtain ⟨hFun, hGen, hOrbFin, hValGp, hPl, hTfin, hTcard, -⟩ :=
    hBr p k K hFF S hSfin hSPl n hn F ι s hBD
  obtain ⟨-, hu, hdiv, hL0, -, hdeg1, -⟩ := CBaseT_base (AlgebraicClosure k) F hFun
  have hcom : ∀ V : HPlace (AlgebraicClosure k) F,
      (HPlace.push s V).1.comap ι = V.1.comap ι := by
    intro V; ext x
    have h1 : s.σ.symm (ι x) = ι x := by rw [RingEquiv.symm_apply_eq, hfixι]
    show s.σ.symm (ι x) ∈ V.1 ↔ ι x ∈ V.1
    rw [h1]
  have hper : ∀ V : HPlace (AlgebraicClosure k) F, V ∈ Function.periodicPts (HPlace.push s) := by
    intro V
    have hfinV := (hBr p k K hFF {V.1.comap ι} (Set.finite_singleton _)
      (Set.singleton_subset_iff.2 (hPl V)) n hn F ι s hBD).2.2.2.2.2.1
    exact FiniteOrbitPeriodicity.periodic_of_finite (HPlace.push_injective s) hfinV
      (fun W hW => by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hW ⊢
        rw [hcom]; exact hW) (by simp)
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨f, -, hcard⟩ := FiniteField.card k p
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  have hQpow : Nat.card k ^ n = p ^ ((f : ℕ) * n) := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  have hfn : (f : ℕ) * n ≠ 0 := Nat.mul_ne_zero f.pos.ne' (by omega)
  have hQ2 : 2 ≤ Nat.card k ^ n :=
    le_trans (Finite.one_lt_card (α := k)) (Nat.le_self_pow (by omega) _)
  have hQ0 : ((Nat.card k ^ n : ℕ) : AlgebraicClosure k) = 0 := by
    rw [hQpow, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hfn]
  have hfadd : ∀ a c : AlgebraicClosure k,
      (a + c) ^ (Nat.card k ^ n) = a ^ (Nat.card k ^ n) + c ^ (Nat.card k ^ n) := by
    intro a c; rw [hQpow]; exact add_pow_char_pow a c p ((f : ℕ) * n)
  have hgF := hGen g hg
  have hg0 : 0 ≤ g := by
    have := (hgF.1 0).2
    rw [hL0] at this
    simp [HDiv.deg] at this
    omega
  have hgN : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0
  have hgenN : IsGenus (AlgebraicClosure k) F ((g.toNat : ℕ) : ℤ) := by rw [hgN]; exact hgF
  obtain ⟨P, hPS, hTwistDegreePosOfRamified⟩ := hram
  obtain ⟨W0, hW0⟩ := ValuationExtension.exists_over ι hιk P (hSPl hPS)
  have hmemT : ∀ V, V ∈ hTfin.toFinset ↔ V.1.comap ι ∈ S := fun V => Set.Finite.mem_toFinset _
  let X : FiniteOrbitPeriodicity.FrobeniusTwistData₂ (AlgebraicClosure k) F :=
    { s := s, Q := Nat.card k ^ n, hQ2 := hQ2, hQ0 := hQ0, frob := hfrob, add_pow_frobenius := hfadd,
      fin := hFun, g := g.toNat, gen := hgenN, T := hTfin.toFinset,
      Tst := fun V => by rw [hmemT, hmemT, hcom], orbit_finite₂ := hOrbFin, W0 := W0,
      hW0 := by rw [hmemT, hW0]; exact hPS }
  have hιb0 : ι b ≠ 0 := (map_ne_zero ι).2 hb0
  obtain ⟨B, hB⟩ := hdiv (ι b) hιb0
  have hoff1 : ∀ V : HPlace (AlgebraicClosure k) F, V.1.comap ι ∉ S →
      V.1.valuation (ι b) = 1 := by
    intro V hV
    have h1 := hbS _ (hPl V) hV
    have := (ValuationExtension.comap_val_eq ι V.1 b 1).1 (by rw [h1, map_one])
    rwa [map_one, map_one] at this
  have hBT : ∀ V, V ∉ X.T → B V = 0 := fun V hV =>
    TwistRelation.div_zero_of_unit X hB (hoff1 V (fun h => hV ((hmemT V).2 h)))
  have hram' : ¬ ((X.Q - 1 : ℕ) : ℤ) ∣ B X.W0 := by
    rintro ⟨e, he⟩
    obtain ⟨t, ht⟩ := hu W0
    have h1 := hB W0 t ht
    have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero W0 ht (by rw [h, map_zero])
    obtain ⟨y, hy⟩ := hValGp W0 (t ^ e) (zpow_ne_zero _ ht0)
    apply hTwistDegreePosOfRamified
    refine ⟨y, ?_⟩
    rw [← hW0, ← map_pow]
    apply (ValuationExtension.comap_val_eq ι W0.1 b (y ^ (Nat.card k ^ n - 1))).2
    rw [map_pow, map_pow, ← hy, h1, map_zpow₀, ← zpow_natCast, ← zpow_mul]
    congr 1
    change B W0 = _ at he
    rw [he, mul_comm]
  have hTc : (hTfin.toFinset.card : ℤ) = CharacterLPolynomial.placeSetDegree k S := by
    rw [← Set.ncard_eq_toFinset_card _ hTfin, hTcard]; rfl
  have hN' : 2 * (X.g : ℤ) - 2 + X.T.card < (N : ℤ) := by
    show 2 * ((g.toNat : ℕ) : ℤ) - 2 + (hTfin.toFinset.card : ℤ) < N
    rw [hgN, hTc]; exact hN
  rw [EffectiveDivisorSum.effSum_eq hper hcom om hQ2 hdeg1 hfrob (hfixι b) hoff1 N]
  have hset : EffectiveDivisorSum.InvariantEffectiveDivisorsOffPlacesOver ι S s N = TwistRelation.InvariantEffectiveDivisors X N := by
    ext Δ
    simp only [EffectiveDivisorSum.InvariantEffectiveDivisorsOffPlacesOver, TwistRelation.InvariantEffectiveDivisors, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun V hV => h3 V ((hmemT V).1 hV), h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun V hV => h3 V ((hmemT V).2 hV), h4⟩
  rw [hset]
  exact TwistedSum.twist_sum (X := X) (hfixι b) hB hBT hram' hN' om.om om.mul (fun x hx =>
    om.sep x 1 (by rw [hx, EffectiveDivisorSum.teichmuller_om_one₂ om, sub_self, norm_zero]; exact one_pos))

end FrobeniusOrbitSums
end G
end PadicSections

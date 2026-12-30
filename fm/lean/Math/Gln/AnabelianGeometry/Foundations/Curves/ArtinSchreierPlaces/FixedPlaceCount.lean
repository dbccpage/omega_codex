import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.ValueAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace ArtinSchreierFixedPlaceCount

open PadicSections.B PadicSections.O Polynomial PlaceResidueConstants

theorem not_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 * (p ^ 2 - 1) := by
  intro hd
  have h1 : p ∣ 2 * p ^ 2 := ⟨2 * p, by ring⟩
  have hP : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have h2 : 2 * p ^ 2 - 2 * (p ^ 2 - 1) = 2 := by omega
  have h3 : p ∣ 2 := by rw [← h2]; exact Nat.dvd_sub h1 hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)

theorem main (hPl : ArtinSchreierPlaces) : OddCharTwistedFrobeniusFixedPlaces := by
  intro p hp hp2 F _ _ _ hF t₀ Y₀ _ _ z₀ y₀ κ₀ hP s hs m hm h
  refine ⟨ArtinSchreierFrobeniusAction.orbits hp hP hs m h, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hchK : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hchY : CharP Y₀ p := charP_of_injective_algebraMap (algebraMap (AlgebraicClosure F) Y₀).injective p
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hF]; have := hp.two_le; nlinarith
  have hN : 1 ≤ Fintype.card F - 1 := by omega
  let f : (AlgebraicClosure F)[X] := X ^ (2 * (Fintype.card F - 1)) +
    C (algebraMap F (AlgebraicClosure F) t₀) * X ^ (Fintype.card F - 1)
  have hdeg : f.natDegree = 2 * (Fintype.card F - 1) := by
    have h1 : (C (algebraMap F (AlgebraicClosure F) t₀) * X ^ (Fintype.card F - 1)).natDegree <
        (X ^ (2 * (Fintype.card F - 1)) : (AlgebraicClosure F)[X]).natDegree := by
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by omega)
    show (X ^ (2 * (Fintype.card F - 1)) + _).natDegree = _
    rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hpd : ¬ p ∣ f.natDegree := by rw [hdeg, hF]; exact not_dvd hp hp2
  have heq : y₀ ^ p - y₀ = aeval z₀ f := by
    rw [hP.2.2.1]; simp [f]
  have hz : Transcendental (AlgebraicClosure F) z₀ := by
    intro halg
    obtain ⟨c, hc⟩ := hP.1.2.2 z₀ halg
    have hy : IsAlgebraic (AlgebraicClosure F) y₀ := by
      refine ⟨X ^ p - X - C (f.eval c), ?_, ?_⟩
      · intro h0
        have := congrArg (fun g => g.coeff p) h0
        simp [coeff_X, coeff_C, hp.one_lt.ne, hp.ne_zero] at this
      · have e : aeval z₀ f = algebraMap (AlgebraicClosure F) Y₀ (f.eval c) := by
          rw [← hc, aeval_algebraMap_apply_eq_algebraMap_eval]
        simp only [map_sub, map_pow, aeval_X, aeval_C]
        rw [heq, e, sub_self]
    obtain ⟨d, hd⟩ := hP.1.2.2 y₀ hy
    obtain ⟨x, hxt, -⟩ := hP.1.2.1
    have hle : IntermediateField.adjoin (AlgebraicClosure F) ({z₀, y₀} : Set Y₀) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      obtain hw | hw := hw
      · rw [hw]; exact IntermediateField.mem_bot.2 ⟨c, hc⟩
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]; exact IntermediateField.mem_bot.2 ⟨d, hd⟩
    have hx := IntermediateField.mem_bot.1 (hle (hP.2.2.2.1 x))
    obtain ⟨e, he⟩ := hx
    exact hxt (he ▸ isAlgebraic_algebraMap e)
  obtain ⟨hA, hR, hI⟩ := hPl p hp (AlgebraicClosure F) f (by rw [hdeg]; omega) hpd Y₀ z₀ y₀ hz heq
    hP.2.2.2.1
  have hα : ((Multiplicative.toAdd h⁻¹.1).val : Y₀) =
      - algebraMap (AlgebraicClosure F) Y₀ ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) := by
    rw [map_natCast, ZMod.natCast_val, ZMod.natCast_val, Prod.fst_inv, toAdd_inv,
      ZMod.cast_neg dvd_rfl]
  have hζ : ((h.2 : F)) ≠ 0 := Units.ne_zero _
  have hσc := ArtinSchreierFrobeniusAction.act_const (κ := κ₀) hs m h
  have hσz := ArtinSchreierFrobeniusAction.act_z hP hs m h
  have hσy := ArtinSchreierFrobeniusAction.act_y hP hs m h
  set T := ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹)) with hT
  have hpt : ∀ (V : HPlace (AlgebraicClosure F) Y₀) (a b : AlgebraicClosure F),
      V.1.valuation (z₀ - algebraMap (AlgebraicClosure F) Y₀ a) < 1 →
      V.1.valuation (y₀ - algebraMap (AlgebraicClosure F) Y₀ b) < 1 →
      (HPlace.push T V).1.valuation (z₀ - algebraMap (AlgebraicClosure F) Y₀
        (algebraMap F (AlgebraicClosure F) (h.2 : F) * a ^ (Fintype.card F ^ m))) < 1 ∧
      (HPlace.push T V).1.valuation (y₀ - algebraMap (AlgebraicClosure F) Y₀
        (b ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F))) < 1 := by
    intro V a b ha hb
    constructor
    · have h1 := (push_lt T V (z₀ - algebraMap (AlgebraicClosure F) Y₀ a)).2 ha
      have e0 : algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F)⁻¹)) *
          algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (h.2 : F) * a ^ (Fintype.card F ^ m)) =
          algebraMap (AlgebraicClosure F) Y₀ (a ^ (Fintype.card F ^ m)) := by
        rw [← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ, map_one, one_mul]
      have e : T.σ (z₀ - algebraMap (AlgebraicClosure F) Y₀ a) =
          algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) ((h.2 : F)⁻¹)) *
            (z₀ - algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (h.2 : F) * a ^ (Fintype.card F ^ m))) := by
        rw [map_sub, hσz, hσc, mul_sub, e0]
      rw [e, place_valuation_algebraMap_mul (HPlace.push T V) (by simp [hζ])] at h1
      exact h1
    · have h1 := (push_lt T V (y₀ - algebraMap (AlgebraicClosure F) Y₀ b)).2 hb
      have e : T.σ (y₀ - algebraMap (AlgebraicClosure F) Y₀ b) = y₀ - algebraMap (AlgebraicClosure F) Y₀
          (b ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F)) := by
        rw [map_sub, hσy, hα, hσc, map_add]; ring
      rw [e] at h1
      exact h1
  have hinf : ∀ V : HPlace (AlgebraicClosure F) Y₀, z₀ ∉ V.1 → z₀ ∉ (HPlace.push T V).1 := by
    intro V hV hT'
    apply hV
    have e : T.σ (algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (h.2 : F)) * z₀) = z₀ := by
      rw [map_mul, hσc, ArtinSchreierFrobeniusAction.constF, hσz, ← mul_assoc, ← map_mul, ← map_mul,
        mul_inv_cancel₀ hζ, map_one, map_one, one_mul]
    have h1 : (HPlace.push T V).1.valuation
        (T.σ (algebraMap (AlgebraicClosure F) Y₀ (algebraMap F (AlgebraicClosure F) (h.2 : F)) * z₀)) ≤ 1 := by
      rw [e]; exact ((HPlace.push T V).1.valuation_le_one_iff _).2 hT'
    rw [push_le, place_valuation_algebraMap_mul V (by simp [hζ])] at h1
    exact (V.1.valuation_le_one_iff _).1 h1
  obtain ⟨Vi, hVi, hVu⟩ := hI
  have hVifix : HPlace.push T Vi = Vi := hVu _ (hinf Vi hVi)
  set NF : Set (AlgebraicClosure F × AlgebraicClosure F) := {P | P.2 ^ p - P.2 = P.1 ^ (2 * (Fintype.card F - 1)) +
      algebraMap F (AlgebraicClosure F) t₀ * P.1 ^ (Fintype.card F - 1) ∧
    algebraMap F (AlgebraicClosure F) (h.2 : F) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
    P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2} with hNF
  have hNfix : QuadraticFixedPointCount p t₀ m h = NF.ncard := rfl
  set S : Set (HPlace (AlgebraicClosure F) Y₀) := {V | HPlace.push T V = V} with hS
  let r : HPlace (AlgebraicClosure F) Y₀ → AlgebraicClosure F × AlgebraicClosure F := fun V => (res V z₀, res V y₀)
  have hzS : ∀ V ∈ S \ {Vi}, z₀ ∈ V.1 := by
    intro V hV
    by_contra hz'
    exact hV.2 (Set.mem_singleton_iff.2 (hVu V hz'))
  have hrNF : ∀ V ∈ S \ {Vi}, r V ∈ NF := by
    intro V hV
    obtain ⟨a, b, hab, ha, hb⟩ := hR V (hzS V hV)
    obtain ⟨ha', hb'⟩ := hpt V a b ha hb
    have hVS : HPlace.push T V = V := hV.1
    rw [hVS] at ha' hb'
    have e1 := res_uniq V ha ha'
    have e2 := res_uniq V hb hb'
    simp only [r, res_eq V ha, res_eq V hb]
    refine ⟨?_, e1.symm, e2.symm⟩
    rw [hab]; simp [f]
  have hinj : Set.InjOn r (S \ {Vi}) := by
    intro V hV W hW hVW
    obtain ⟨a, b, hab, ha, hb⟩ := hR V (hzS V hV)
    obtain ⟨a', b', -, ha', hb'⟩ := hR W (hzS W hW)
    have e := hVW
    simp only [r, res_eq V ha, res_eq V hb, res_eq W ha', res_eq W hb', Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (hA a b hab).unique ⟨ha, hb⟩ ⟨ha', hb'⟩
  have himg : r '' (S \ {Vi}) = NF := by
    ext P
    constructor
    · rintro ⟨V, hV, rfl⟩; exact hrNF V hV
    · intro hPm
      obtain ⟨heqP, h1, h2⟩ := hPm
      have hab : P.2 ^ p - P.2 = f.eval P.1 := by rw [heqP]; simp [f]
      obtain ⟨V, ⟨ha, hb⟩, hu⟩ := hA P.1 P.2 hab
      refine ⟨V, ⟨?_, ?_⟩, ?_⟩
      · show HPlace.push T V = V
        obtain ⟨ha', hb'⟩ := hpt V _ _ ha hb
        rw [h1] at ha'
        rw [h2] at hb'
        exact hu _ ⟨ha', hb'⟩
      · intro hVi'
        rw [Set.mem_singleton_iff] at hVi'
        exact hVi (hVi' ▸ mem_of_lt V ha)
      · simp only [r, res_eq V ha, res_eq V hb]
  have hqm : 2 ≤ Fintype.card F ^ m :=
    le_trans (by omega) (Nat.le_self_pow (by omega) (Fintype.card F))
  have hg1 : (C (algebraMap F (AlgebraicClosure F) (h.2 : F)) * X ^ (Fintype.card F ^ m) - X :
      (AlgebraicClosure F)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun g => g.coeff 1) h0
    have hne : (1 : ℕ) ≠ Fintype.card F ^ m := by omega
    simp [coeff_X, hne] at this
  have hg2 : (X ^ (Fintype.card F ^ m) - X + C ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) :
      (AlgebraicClosure F)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun g => g.coeff 1) h0
    have hne : (1 : ℕ) ≠ Fintype.card F ^ m := by omega
    simp [coeff_X, coeff_X_pow, hne] at this
  have hNFfin : NF.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hg1).prod (Polynomial.finite_setOfPred_isRoot hg2)).subset ?_
    rintro P ⟨-, h1, h2⟩
    constructor
    · show IsRoot _ _
      simp [IsRoot, h1]
    · show IsRoot _ _
      simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C]
      rw [sub_add_eq_add_sub, h2, sub_self]
  have hSd : (S \ {Vi}).Finite := Set.Finite.of_finite_image (himg ▸ hNFfin) hinj
  have hSfin : S.Finite :=
    (hSd.insert Vi).subset (by rw [Set.insert_sdiff_singleton]; exact Set.subset_insert _ _)
  refine ⟨hSfin, ?_⟩
  change Nat.card S = _
  rw [Nat.card_coe_set_eq, ← Set.ncard_sdiff_singleton_add_one (show Vi ∈ S from hVifix) hSfin,
    hNfix, ← himg, Set.InjOn.ncard_image hinj]

end ArtinSchreierFixedPlaceCount
end G
end PadicSections

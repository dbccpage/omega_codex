import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2StabF_of (hTriv : NonReductionDecompositionTrivial) (hCnt : LayerQuotientCardinality)
    (hUp : LayerInPositiveGenusLayer) (hFun : LayerReductionGood) (hK2a : ReductionRestrictsToReduction)
    (hR1 : DecompositionImageCardLe) (hD2 : GoodReductionGenusSumLe) : StableRingGoodOnFiniteLayers := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt N hN gN hgen
  have hD : grdOneD W = ⊤ := eq_top_iff.2 fun σ _ => hSt σ
  have hl2 : 2 ≤ l := hl.two_le
  have hredPos : ∀ N' : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N' →
      ∀ g' : ℤ, 1 ≤ g' → grdOneGen (k₁ := k₁) N' g' →
      isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) := by
    intro N' hN' g' hg' hgen'
    by_contra hnr
    have h1 := hTriv hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N' hN' hnr
    rw [hD, top_inf_eq] at h1
    have h2 := hCnt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N' hN' g' hgen'
    rw [h1] at h2
    have h3 : 1 < l ^ (2 * g'.toNat) := Nat.one_lt_pow (by omega) (by omega)
    omega
  obtain ⟨N', hN', hle, g', hg', hgen'⟩ := hUp hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN
  have hred := hK2a hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N N' hN' hle (hredPos N' hN' g' hg' hgen')
  obtain ⟨gW, hgW0, hgood⟩ := hFun hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN hred
  have hle2 : gW ≤ gN := by
    have h := hD2 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen 1 (fun _ => W.comap N.val.toRingHom)
      (fun a b _ => Subsingleton.elim a b) (fun _ => gW) (fun _ => hgood)
    simpa using h
  have hr1 := hR1 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN gW hgood
  rw [hD, top_inf_eq, hCnt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen] at hr1
  have hnat : 2 * gN.toNat ≤ 2 * gW.toNat := (Nat.pow_le_pow_iff_right (by omega)).1 hr1
  have hEq : gN = gW := by omega
  rw [hEq]
  exact hgood

end G
end PadicSections

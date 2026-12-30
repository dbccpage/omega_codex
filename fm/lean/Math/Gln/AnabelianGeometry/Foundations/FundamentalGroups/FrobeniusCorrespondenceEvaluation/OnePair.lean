import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.EvaluationTransport

noncomputable section

namespace PadicSections
namespace G

theorem two_le_Qb {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    (D : HE.Datum K) [CharP D.Om p] (b : ℕ) : 2 ≤ HE.Qb l D b := by
  have hFb := HE.rootsField_finite p l (Fact.out : p.Prime) hl hpl b (F := D.Om)
  haveI : Finite (HE.rootsField D.Om l b) := hFb.to_subtype
  unfold HE.Qb
  exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance

theorem cLStarC1_of (hA2 : KummerQuotientIsRootOfUnity) (hC1a : RootsFieldUnitsOrderDvdAtFrobenius) (hC1b : KummerValueAtFrobenius) : KummerIdentityAtOnePartnerPair := by
  intro p l _ hl hpl K _ _ D _ e1 he1 hE t m b i0 u hu htR P Q hPQ hPi hQi hP hQ hFR g' n x' hx'
    hpart w hw hwe z hz hzw
  have hp : p.Prime := Fact.out
  obtain ⟨-, i, hti, hk0i, W, hFx, c, hc, hcv, j, hjb, hj, hje, hjc⟩ := hpart
  have hag : ∀ y, y ∈ D.R i → y ∈ D.R i0 → D.ev i u y = D.ev i0 u y := by
    intro y hyi hy0
    rcases le_total i i0 with h | h
    · exact ((hu i h).2.2.2.1 i0 h y hyi).symm
    · exact (hu i0 le_rfl).2.2.2.1 i h y hy0
  have G := hu i0 le_rfl
  have hjc' : j c = D.ev i0 u t := by rw [hjc, hag t hti htR]
  have hk0 : ∀ y ∈ HE.LevelConstants p l D m b, y ∈ D.R i0 → j (e1 y) = D.ev i0 u y := fun y hy hy0 => by
    rw [hje y hy, hag y (hk0i y hy) hy0]
  have hcP : ∀ k, P.coeff k ∈ D.R i0 ∧ e1 (P.coeff k) ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      j (e1 (P.coeff k)) = D.ev i0 u (P.coeff k) :=
    fun k => ⟨(hPQ k).2.2.1, he1.2.1 (hPQ k).1.2, hk0 _ (hPQ k).1 (hPQ k).2.2.1⟩
  have hcQ : ∀ k, Q.coeff k ∈ D.R i0 ∧ e1 (Q.coeff k) ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      j (e1 (Q.coeff k)) = D.ev i0 u (Q.coeff k) :=
    fun k => ⟨(hPQ k).2.2.2, he1.2.1 (hPQ k).2.1.2, hk0 _ (hPQ k).2.1 (hPQ k).2.2.2⟩
  obtain ⟨haK, hPtR, hja⟩ := evaluation_transport_eval j hjb hj e1 G htR hc hjc' P hcP
  obtain ⟨hbK, hQtR, hjq⟩ := evaluation_transport_eval j hjb hj e1 G htR hc hjc' Q hcQ
  have ha0 : (HE.cMapE1 p D e1 P).eval c ≠ 0 := fun h =>
    HE.evaluationClauseAt_ev_ne_zero G hPtR hPi hP (by rw [← hja, h, constantsTransport_map_zero j hj])
  have hb0 : (HE.cMapE1 p D e1 Q).eval c ≠ 0 := fun h =>
    HE.evaluationClauseAt_ev_ne_zero G hQtR hQi hQ (by rw [← hjq, h, constantsTransport_map_zero j hj])
  have hq := hC1a p l hl hpl K D e1 he1 m b n x' W hx' hFx
  have hQb2 := two_le_Qb p l hl hpl D b
  have hroot := hA2 p l K D e1 m b x' hx' P Q (fun n => ⟨(hPQ n).1, (hPQ n).2.1⟩) w hw hwe
  have hcoA : ∀ k, (HE.cMapE1 p D e1 P).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun k => by
    rw [coeff_map_constantsEmbedding (constantsEmbedding_map_zero he1)]; exact (hcP k).2.1
  have hcoB : ∀ k, (HE.cMapE1 p D e1 Q).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun k => by
    rw [coeff_map_constantsEmbedding (constantsEmbedding_map_zero he1)]; exact (hcQ k).2.1
  have hkum := hC1b p x' W n (HE.Qb l D b - 1) hFx c hc hcv _ _ hcoA hcoB ha0 hb0 (by omega) hq
    w hw hwe hroot
  have hzk : z ∈ HE.LevelConstants p l D m b :=
    ⟨(le_sup_right : HE.rootsField D.Om l b ≤ HE.LevelCompositumField l D m b) hz, HE.rootsField_mem_constants p D l hp hl hpl b z hz⟩
  rw [← hk0 z hzk (hFR z hz), hzw, hkum, constantsTransport_map_pow j hjb hj (kSet_closed_under_ring_operations haK hbK).2.2,
    constantsTransport_map_div j hjb hj haK hbK, hja, hjq]
  congr 1
  have hinv : D.ev i0 u (Q.eval t) * D.ev i0 u (Q.eval t)⁻¹ = 1 := by
    rw [← (G.2.1 _ hQtR _ hQi).2, mul_inv_cancel₀ hQ, G.1]
  rw [div_eq_mul_inv (P.eval t), (G.2.1 _ hPtR _ hQi).2, eq_inv_of_mul_eq_one_right hinv,
    div_eq_mul_inv]

end G
end PadicSections

end

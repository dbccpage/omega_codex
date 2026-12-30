import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.TwoDiscs

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open scoped Classical
def valuationStabilizerSubgroup {E L : Type} [Field E] [Field L] [Algebra E L] (R : ValuationSubring L) : Subgroup (L ≃ₐ[E] L) where
  carrier := {γ | PreservesValuationSubring₃ γ R}
  one_mem' _ := Iff.rfl
  mul_mem' {a b} ha hb z := (ha (b z)).trans (hb z)
  inv_mem' {a} ha z := by rw [← ha (a⁻¹ z)]; simp
theorem le_V2 : ProPGrothendieck.SurfaceActionWeightCriterion.G0 → ProPGrothendieck.SurfaceActionWeightCriterion.V0 → ProPGrothendieck.SurfaceActionWeightCriterion.V2 := by
  rintro ⟨hN, h0, -, -, hR, hC, hK, hO⟩ hV K _ _ _ k _ _ _ O π hπ M B R hG ⟨hB, a, ha, a', ha', n, e, hi⟩ hE h2 hR' H hH hc
  have hT := twoDiscTree_spec hπ hB ha ha' n e hi
  obtain ⟨Φ⟩ := h0 K k O π hπ M _ (twoDiscTree a a').c (twoDiscTree a a').ρ fun j => (hT.ne j).1
  have V := fun v => (hV K k O π hπ M _ _ _ Φ (fun j => (hT.ne j).1) v).2 hG
  obtain ⟨v, ⟨hv, rfl⟩, -⟩ := Φ.all false R ⟨hR'.1, fun b hb => by
    simpa [sub_sub] using hR'.2 _ (add_mem (hB a ha) hb)⟩
  have c : ∀ v, Nat.card (valuationStabilizerSubgroup (E := RatFunc K) (Φ.R v)) = (Φ.F v).deg := fun v => (V v).1
  obtain rfl : H = valuationStabilizerSubgroup (Φ.R v) := Subgroup.ext hH
  obtain ⟨w, x, y⟩ := exists_vertex_deg_dvd_four_sup_eq_top hπ hB ha ha' n e hi Φ hN hR hC hK hO hE h2 (fun v => valuationStabilizerSubgroup (Φ.R v)) (fun _ _ h => h) (fun v => (V v).2.2) v hv (c v ▸ hc)
  exact ⟨_, c w ▸ x, y⟩
end ProPGrothendieck.SurfaceActionWeightCriterion

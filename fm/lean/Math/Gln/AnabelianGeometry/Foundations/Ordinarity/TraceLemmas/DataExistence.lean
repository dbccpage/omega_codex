import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem push_inv_push_hDiv {k F : Type u} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (D : HDiv k F) : HDiv.push s.inv (HDiv.push s D) = D := by
  ext V
  conv_lhs => rw [← HPlace.inv_push s V]
  rw [HDiv.push_apply, HDiv.push_apply]

theorem frobeniusDatumExistsOfPrincipalDegree_holds (q : ℕ) : FrobeniusDatumExistsOfPrincipalDegree.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hPD _ hMv hFin M hM
  classical
  let T : Set (HPlace k F) := ⋃ i ∈ Finset.range g.toNat, {V | (HPlace.push m.pi)^[i+1] V = V}
  have hT : T.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun i _ =>
    hFin k F hq hk hF g hg hg2 hgq m (i+1) (Nat.succ_pos i)
  obtain ⟨D, hDM, hDT⟩ := hMv k F hq hk hF g hg hg2 hgq m M T hT
  have hoff : ∀ (i : ℕ) (V : HPlace k F), 0 < i → (i : ℤ) < g → (HPlace.push m.pi)^[i] V = V →
      D V = 0 := by
    intro i V hi hig hV
    apply hDT
    simp only [T, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range]
    refine ⟨i - 1, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hi]
  have h1 : HDiv.push m.pi D - m.Q • D ∈ Prin k F := by
    have e : HDiv.push m.pi D - m.Q • D =
        (HDiv.push m.pi M - m.Q • M) + (HDiv.push m.pi (D - M) - m.Q • (D - M)) := by
      simp only [map_sub, smul_sub]; abel
    rw [e]
    exact add_mem hM (sub_mem (push_mem_Prin _ hDM) (AddSubgroup.nsmul_mem _ hDM _))
  have h2 := push_mem_Prin m.pi.inv h1
  rw [map_sub, map_nsmul, push_inv_push_hDiv] at h2
  obtain ⟨f, hf0, hf⟩ := h2
  have hP0 : D m.P0 = 0 := hoff 1 m.P0 one_pos (by omega) (by simpa using m.P0_rat)
  have hP0i : HPlace.push m.pi.inv m.P0 = m.P0 := by
    conv_lhs => rw [← m.P0_rat]
    exact HPlace.inv_push m.pi m.P0
  have hP0' : (D - m.Q • HDiv.push m.pi.inv D) m.P0 = 0 := by
    have e : HDiv.push m.pi.inv D m.P0 = D m.P0 := by
      conv_lhs => rw [← hP0i]
      exact HDiv.push_apply _ _ _
    simp [e, hP0]
  have hU := exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m m.P0
  have hv : m.P0.1.valuation f = 1 := valuation_eq_one_of_isDivOf_eq_zero hU hf hP0'
  have hc : PlaceValue₂ m.P0 f ≠ 0 := placeValue_ne_zero_of_valuation_eq_one hF m.P0 hv
  refine ⟨D, f * algebraMap k F (PlaceValue₂ m.P0 f)⁻¹, ⟨hDM, ?_, ?_, hoff, ?_⟩⟩
  · exact mul_ne_zero hf0 (by simpa using hc)
  · have := isDivOf_mul_add₁₇ hf (isDivOf_algebraMap_zero₉ (F := F) (inv_ne_zero hc))
    rwa [add_zero] at this
  · rw [placeValue_mul₄ hF m.P0 ((m.P0.1.valuation_le_one_iff _).1 hv.le) (m.P0.2.1 _),
      placeValue_algebraMap₃, mul_inv_cancel₀ hc]

end O
end PadicSections

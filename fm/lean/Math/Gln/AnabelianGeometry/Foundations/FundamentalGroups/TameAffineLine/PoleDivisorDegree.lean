import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.HurwitzLocal
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.DegreeOfPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O PadicSections.V

variable {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E]

theorem ord_X_eq_neg_one_and_nonneg (V : HPlace k (RatFunc k)) :
    (1 < V.1.valuation (RatFunc.X : RatFunc k) → PlaceOrder₂ V (RatFunc.X : RatFunc k) = -1) ∧
    (¬ 1 < V.1.valuation (RatFunc.X : RatFunc k) → 0 ≤ PlaceOrder₂ V (RatFunc.X : RatFunc k)) := by
  have hK := ratFunc_isFunField k
  obtain ⟨-, hUK, hDK, -, -, -, -⟩ := PadicSections.V.CBaseT_base k (RatFunc k) hK
  refine ⟨fun hinf => ?_, fun hle => ?_⟩
  · have ht := isUnif_inv_X_of_one_lt_valuation V hinf
    have h1 := placeOrder_of_isUnif hUK hDK ht
    have hX0 : (RatFunc.X : RatFunc k)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
    have h2 := placeOrder_zpow hUK hDK hX0 (-1) V
    rw [zpow_neg_one, inv_inv, h1] at h2
    rw [h2]; ring
  · have hm : (RatFunc.X : RatFunc k) ∈ V.1 := (V.1.valuation_le_one_iff _).1 (not_lt.1 hle)
    exact (placeOrder_nonneg_iff_mem hUK hDK RatFunc.X_ne_zero V).2 hm

theorem divisorNegPart_X_apply_eq_ite (hE : IsFunField k E) {W : HPlace k E} {V : HPlace k (RatFunc k)}
    {e : ℕ} (hr : LiesOverWithRamificationIndex W V e) {Dz : HDiv k E}
    (hDz : IsDivOf k E (algebraMap (RatFunc k) E RatFunc.X) Dz) :
    DivisorNegPart Dz W = if 1 < V.1.valuation (RatFunc.X : RatFunc k) then (e : ℤ) else 0 := by
  have hK := ratFunc_isFunField k
  obtain ⟨-, hUK, hDK, -, -, -, -⟩ := PadicSections.V.CBaseT_base k (RatFunc k) hK
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  have h1 : Dz W = e * PlaceOrder₂ V (RatFunc.X : RatFunc k) := by
    rw [← placeOrder_eq_of_isDivOf hUE hDz W, ord_algebraMap_eq_ramificationIndex_mul hUK hDK hUE hDE hr RatFunc.X_ne_zero]
  rw [divisorNegPart_apply, h1]
  split_ifs with hinf
  · rw [(ord_X_eq_neg_one_and_nonneg V).1 hinf]; omega
  · have := (ord_X_eq_neg_one_and_nonneg V).2 hinf
    have : 0 ≤ (e : ℤ) * PlaceOrder₂ V (RatFunc.X : RatFunc k) := mul_nonneg (by omega) this
    omega

theorem divisorNegPart_X_ne_zero (hE : IsFunField k E) {Dz : HDiv k E}
    (hDz : IsDivOf k E (algebraMap (RatFunc k) E RatFunc.X) Dz) : DivisorNegPart Dz ≠ 0 := by
  intro hP
  obtain ⟨-, hUE, hDE, h0, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  set z := algebraMap (RatFunc k) E RatFunc.X
  have hz0 : z ≠ 0 := (map_ne_zero _).2 RatFunc.X_ne_zero
  have h1m : (1 : E) ∈ LSp (0 : HDiv k E) := by
    rw [mem_riemannRochSpace_iff_inL₂, inL_iff_neg_le_placeOrder hUE hDE _ one_ne_zero]
    intro V
    have := placeOrder_algebraMap_const hUE hDE (one_ne_zero (α := k)) V
    rw [map_one] at this
    rw [this]; simp
  have hzm : z ∈ LSp (0 : HDiv k E) := by
    rw [mem_riemannRochSpace_iff_inL₂, inL_iff_neg_le_placeOrder hUE hDE _ hz0]
    intro V
    have hv := congrArg (fun D => D V) hP
    simp only [divisorNegPart_apply, Finsupp.coe_zero, Pi.zero_apply] at hv
    rw [placeOrder_eq_of_isDivOf hUE hDz V]
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    omega
  have hone : (⟨1, h1m⟩ : LSp (0 : HDiv k E)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hone).1 h0 ⟨z, hzm⟩
  have hc2 : algebraMap k E c = z := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [Algebra.algebraMap_eq_smul_one]; exact this
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) E] at hc2
  have hX := (algebraMap (RatFunc k) E).injective hc2
  exact (RatFunc.transcendental_X (K := k)) (hX ▸ isAlgebraic_algebraMap c)

theorem deg_divisorNegPart_X_eq_finrank (hE : IsFunField k E) [FiniteDimensional (RatFunc k) E] {Dz : HDiv k E}
    (hDz : IsDivOf k E (algebraMap (RatFunc k) E RatFunc.X) Dz) :
    HDiv.deg (DivisorNegPart Dz) = Module.finrank (RatFunc k) E := by
  obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k E hE
  set P := DivisorNegPart Dz
  have hP0 := divisorNegPart_X_ne_zero hE hDz
  have hdeg := deg_eq_sum_support_of_deg_one₂ hd1 P
  have hpos : 1 ≤ HDiv.deg P := by
    obtain ⟨W, hW⟩ := Finsupp.ne_iff.1 hP0
    have hWs : W ∈ P.support := Finsupp.mem_support_iff.2 hW
    have hnn : ∀ W' ∈ P.support, 0 ≤ P W' := fun W' _ => divisorNegPart_nonneg Dz W'
    have h1 := Finset.single_le_sum hnn hWs
    have h2 : 0 ≤ P W := divisorNegPart_nonneg Dz W
    have h3 : P W ≠ 0 := hW
    rw [hdeg]; omega
  have hsplit : IsDivOf k E (algebraMap (RatFunc k) E RatFunc.X) (DivisorPosPart₂ Dz - P) := by
    rw [← eq_divisorPosPart_sub_divisorNegPart]; exact hDz
  have hm := degreeEqPoleDegree_holds k E hE _ (DivisorPosPart₂ Dz) P (HDiv.deg P).toNat
    (divisorPosPart₂_nonneg Dz) (divisorNegPart_nonneg Dz) (divisorPosPart_eq_zero_or_divisorNegPart_eq_zero Dz) (by omega) (by omega) hsplit
  have hf := functionDegree_algebraMap_eq_finrank_mul (k := k) (F := RatFunc k) (E := E) (RatFunc.X : RatFunc k)
  have h1 : FunctionFieldElementDegree k (RatFunc k) (RatFunc.X : RatFunc k) = 1 := by
    unfold FunctionFieldElementDegree
    exact IntermediateField.finrank_eq_one_iff_eq_top.2 RatFunc.adjoin_X
  rw [hm, h1, mul_one] at hf
  omega

end G
end PadicSections

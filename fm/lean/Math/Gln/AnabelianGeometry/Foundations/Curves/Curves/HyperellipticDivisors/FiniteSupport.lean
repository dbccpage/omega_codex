import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.RamifiedPoints
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem unif_ex (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) [IsAlgClosed K] (C : KCurve K F f)
    (g : ℕ) (hsm : KSmooth f g) (V : B.HPlace K F) : ∃ t : F, B.IsUnif V t := by
  have hU := hUnif K F f g C hsm V
  rcases hPt K F f g C hsm V with ⟨a, b, h⟩ | ⟨w, h⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨_, hU.2.1 a h⟩
    · exact ⟨_, hU.1 a b h hb⟩
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨_, hU.2.2.2 h⟩
    · exact ⟨_, hU.2.2.1 w h hw0⟩

theorem sq_finite (c : K) : {b : K | b ^ 2 = c}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot (X_pow_sub_C_ne_zero (by norm_num : 0 < 2) c)).subset ?_
  intro b hb
  simp only [Set.mem_ofPred_eq] at hb ⊢
  simp [IsRoot, hb]

theorem fin_supp [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hUniq : CurvePointPlaceUnique.{u}) (C : KCurve K F f)
    (g : ℕ) (hsm : KSmooth f g) {p q : K[X]} (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    {V : B.HPlace K F | V.1.valuation (aeval C.x p + aeval C.x q * C.y) ≠ 1}.Finite := by
  have hf := hsm.2.2.1
  have hd : 1 ≤ f.natDegree := by rcases hsm.2.2.2 with h | h <;> omega
  have hfd : f.natDegree ≤ 2 * g + 2 := by rcases hsm.2.2.2 with h | h <;> omega
  have hN : p ^ 2 - q ^ 2 * f ≠ 0 := fun h0 => norm_ne_zero C hf hd hs (by rw [h0, map_zero])
  have hA := Polynomial.finite_setOfPred_isRoot hN
  have hS1 : (⋃ a ∈ {a : K | (p ^ 2 - q ^ 2 * f).IsRoot a}, ⋃ b ∈ {b : K | b ^ 2 = f.eval a},
      {V : B.HPlace K F | C.IsFirstChartPoint V a b}).Finite := by
    refine hA.biUnion fun a _ => (sq_finite _).biUnion fun b _ => ?_
    exact Set.Subsingleton.finite fun V hV V' hV' => (hUniq K F f g C hsm V V').1 a b hV hV'
  have hS2 : (⋃ w ∈ {w : K | w ^ 2 = f.coeff (2 * g + 2)},
      {V : B.HPlace K F | C.IsSecondChartPoint g V 0 w}).Finite :=
    (sq_finite _).biUnion fun w _ =>
      Set.Subsingleton.finite fun V hV V' hV' => (hUniq K F f g C hsm V V').2 w hV hV'
  refine (hS1.union hS2).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  rcases hPt K F f g C hsm V with ⟨a, b, h⟩ | ⟨w, h⟩
  · left
    have hx := mem_of_sub V h.1
    have hy := y_mem C V hx
    have m1 : aeval C.x p + aeval C.x q * C.y ∈ V.1 :=
      V.1.add_mem _ _ (aeval_mem V hx p) (V.1.mul_mem _ _ (aeval_mem V hx q) hy)
    have hlt := lt_of_le_of_ne ((V.1.valuation_le_one_iff _).2 m1) hV
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨a, root_of_lt C hf hd V h hs hlt, b, on_aff C V h, h⟩
  · right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨w, on_inf C g hfd V h, h⟩

theorem div_s [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hUniq : CurvePointPlaceUnique.{u})
    (C : KCurve K F f) (g : ℕ) (hsm : KSmooth f g) {p q : K[X]}
    (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    ∃ D : B.HDiv K F, B.IsDivOf K F (aeval C.x p + aeval C.x q * C.y) D :=
  div_of_local (fun V => ord_all hPt hUnif C g hsm V hs) (fin_supp hPt hUniq C g hsm hs)

end HyperellipticPrincipalDivisors
end K
end PadicSections

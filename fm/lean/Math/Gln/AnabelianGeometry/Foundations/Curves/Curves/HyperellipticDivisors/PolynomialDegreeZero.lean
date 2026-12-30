import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.LinearFactorValuation

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem div_lin [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hEx : CurvePointHasPlace.{u}) (hUnif : HyperellipticUniformizers.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g : ℕ)
    (hsm : KSmooth f g) (a : K) :
    ∃ D : B.HDiv K F, B.IsDivOf K F (C.x - algebraMap K F a) D ∧ B.HDiv.deg D = 0 := by
  have hf := hsm.2.2.1
  have h2 := hsm.2.1
  have hfd : f.natDegree ≤ 2 * g + 2 := by rcases hsm.2.2.2 with h | h <;> omega
  obtain ⟨Z, hZd, hZ0, hZ⟩ := fibre_div hD1 (fun V b => C.IsFirstChartPoint V a b) (C.x - algebraMap K F a)
    (f.eval a) (fun b hb => (hEx K F f g C hsm).1 a b hb)
    (fun V V' b h h' => (hUniq K F f g C hsm V V').1 a b h h') (fun V b h => on_aff C V h)
    (fun V b h h' => dist_pt V h2 h.2 h'.2)
    (fun V b t h hb ht => unif_val V ((hUnif K F f g C hsm V).1 a b h hb) ht)
    (fun V t h ht => by rw [ram_fin C hf V h, unif_val V ((hUnif K F f g C hsm V).2.1 a h) ht])
  obtain ⟨I, hId, hI0, hI⟩ := fibre_div hD1 (fun V w => C.IsSecondChartPoint g V 0 w) C.x⁻¹
    (f.coeff (2 * g + 2)) (fun w hw => (hEx K F f g C hsm).2 w hw)
    (fun V V' w h h' => (hUniq K F f g C hsm V V').2 w h h') (fun V w h => on_inf C g hfd V h)
    (fun V w h h' => dist_pt V h2 h.2 h'.2)
    (fun V w t h hw ht => unif_val V ((hUnif K F f g C hsm V).2.2.1 w h hw) ht)
    (fun V t h ht => by
      rw [ram_inf C g hsm V h, unif_val V ((hUnif K F f g C hsm V).2.2.2 h) ht])
  refine ⟨Z + -I, fun V t ht => ?_, by rw [deg_add, deg_neg, hZd, hId]; rfl⟩
  rw [Finsupp.add_apply, Finsupp.neg_apply]
  rcases hPt K F f g C hsm V with ⟨a', b', h⟩ | ⟨w, h⟩
  · rw [hI0 V (fun ⟨w, h'⟩ => not_both C g V h h'), neg_zero, add_zero]
    by_cases ha : a' = a
    · subst ha; exact hZ V b' t h ht
    · rw [hZ0 V (fun ⟨b, h'⟩ => ha (same_a C V h' h)), zpow_zero]
      exact val_lin_aff C V h ha
  · rw [hZ0 V (fun ⟨b, h'⟩ => not_both C g V h' h), zero_add, zpow_neg,
      val_lin_inf C V a (by simpa using h.1), hI V w t h ht]

theorem exists_isDivOf_aeval_deg_zero [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hEx : CurvePointHasPlace.{u}) (hUnif : HyperellipticUniformizers.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g : ℕ)
    (hsm : KSmooth f g) : ∀ (n : ℕ) (r : K[X]), r.natDegree = n → r ≠ 0 →
    ∃ D : B.HDiv K F, B.IsDivOf K F (aeval C.x r) D ∧ B.HDiv.deg D = 0 := by
  intro n
  induction n with
  | zero =>
    intro r hn hr
    refine ⟨0, fun V t ht => ?_, (B.degHom K F).map_zero⟩
    rw [eq_C_of_natDegree_eq_zero hn, aeval_C, Finsupp.zero_apply, zpow_zero]
    have hc : r.coeff 0 ≠ 0 := by
      intro h0; apply hr; rw [eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    exact const_val V hc
  | succ n ih =>
    intro r hn hr
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r (by
      rw [degree_eq_natDegree hr, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have e := mul_divByMonic_eq_iff_isRoot.2 ha
    have hq0 : r /ₘ (X - Polynomial.C a) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e; exact hr e.symm
    have hqn : (r /ₘ (X - Polynomial.C a)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C, hn]; rfl
    obtain ⟨D1, hD1', hd1⟩ := div_lin hPt hEx hUnif hUniq hD1 C g hsm a
    obtain ⟨D2, hD2, hd2⟩ := ih _ hqn hq0
    refine ⟨D1 + D2, ?_, by rw [deg_add, hd1, hd2, add_zero]⟩
    rw [← e, map_mul, map_sub, aeval_X, aeval_C]
    exact div_mul hD1' hD2

end HyperellipticPrincipalDivisors
end K
end PadicSections

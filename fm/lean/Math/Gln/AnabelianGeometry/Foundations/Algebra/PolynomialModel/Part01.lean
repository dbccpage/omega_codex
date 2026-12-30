import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem padicInt_coe_mem_W0 (X : Src K) (om : TeichmullerMapData X.k p) (z : ℤ_[p]) :
    ((z : ℚ_[p]) : PadicAlgCl p) ∈ W0 X om :=
  Subring.subset_closure (Or.inl ⟨z, Set.mem_univ _, rfl⟩)

theorem mk_padicInt_eq_natCast_appr (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (z : ℤ_[p]) :
    (Ideal.Quotient.mk _ (⟨_, padicInt_coe_mem_W0 X om z⟩ : W0 X om) : BaseWittLevelRing X om κ) =
      ((PadicInt.appr z κ : ℕ) : BaseWittLevelRing X om κ) := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec κ z)
  have hz : z = (PadicInt.appr z κ : ℤ_[p]) + y * (p : ℤ_[p]) ^ κ := by rw [hy]; ring
  have e : (⟨_, padicInt_coe_mem_W0 X om z⟩ : W0 X om) =
      ((PadicInt.appr z κ : ℕ) : W0 X om) + ⟨_, padicInt_coe_mem_W0 X om y⟩ * (p : W0 X om) ^ κ := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
    conv_lhs => rw [hz]
    push_cast
    rfl
  rw [e, map_add, map_mul, map_natCast]
  have : (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ κ})) ((p : W0 X om) ^ κ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [this, mul_zero, add_zero]

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem finite_baseWittLevelRing (X : Src K) (om : TeichmullerMapData X.k p) (hc : X.c ≠ 0) (κ : ℕ) :
    Finite (BaseWittLevelRing X om κ) := by
  have hp := (Fact.out : p.Prime)
  have hx0 : algebraMap X.k (AlgebraicClosure X.k) X.c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap X.k (AlgebraicClosure X.k)).injective).mpr hc
  obtain ⟨n, hn, hroot⟩ := om.root _ hx0
  set N := p ^ n - 1 with hN
  have hN0 : N ≠ 0 := by
    have : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have : NeZero (p ^ κ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set g : (ZMod (p ^ κ))[X] := Polynomial.X ^ N - C 1
  have hg : g.Monic := monic_X_pow_sub_C _ hN0
  have h0 : Int.castRingHom (BaseWittLevelRing X om κ) ((p ^ κ : ℕ) : ℤ) = 0 := by
    rw [eq_intCast, Int.cast_natCast, Nat.cast_pow,
      ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ κ})) p, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let φ0 : ZMod (p ^ κ) →+* BaseWittLevelRing X om κ :=
    (Ideal.Quotient.lift (Ideal.span {((p ^ κ : ℕ) : ℤ)}) (Int.castRingHom (BaseWittLevelRing X om κ)) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, h0, mul_zero])).comp (Int.quotientSpanNatEquivZMod (p ^ κ)).symm.toRingHom
  have hω : (cT X om) ^ N = 1 := Subtype.ext (by simpa [cT] using hroot)
  let ψ : AdjoinRoot g →+* BaseWittLevelRing X om κ := AdjoinRoot.lift φ0 (cK X om κ) (by
    simp [g, cK, ← map_pow, hω])
  have key : ∀ x (hx : x ∈ Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
        {om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)})), Ideal.Quotient.mk _ (⟨x, hx⟩ : W0 X om) ∈ ψ.range := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hxs =>
      rcases hxs with ⟨z, -, rfl⟩ | h
      · rw [mk_padicInt_eq_natCast_appr]; exact ⟨(PadicInt.appr z κ : ℕ), map_natCast ψ _⟩
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨AdjoinRoot.root g, AdjoinRoot.lift_root _⟩
    | zero =>
      have : (⟨0, Subring.zero_mem _⟩ : W0 X om) = 0 := rfl
      rw [this, map_zero]; exact Subring.zero_mem _
    | one =>
      have : (⟨1, Subring.one_mem _⟩ : W0 X om) = 1 := rfl
      rw [this, map_one]; exact Subring.one_mem _
    | add x y hx1 hy1 ihx ihy =>
      have : (⟨x + y, Subring.add_mem _ hx1 hy1⟩ : W0 X om) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      rw [this, map_add]; exact add_mem ihx ihy
    | neg x hx1 ih =>
      have : (⟨-x, Subring.neg_mem _ hx1⟩ : W0 X om) = -⟨x, hx1⟩ := rfl
      rw [this, map_neg]; exact neg_mem ih
    | mul x y hx1 hy1 ihx ihy =>
      have : (⟨x * y, Subring.mul_mem _ hx1 hy1⟩ : W0 X om) = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
      rw [this, map_mul]; exact mul_mem ihx ihy
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact key w.1 w.2
  have : Module.Finite (ZMod (p ^ κ)) (AdjoinRoot g) := (AdjoinRoot.powerBasis' hg).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod (p ^ κ))
  exact Finite.of_surjective ψ hsurj

end Hzk
end G
end PadicSections

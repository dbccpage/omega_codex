import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.UltrametricStatements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

def DiscCoordinateMemMaximalIdeal : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
    W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
    ∀ (Q : HPlace E F) (x : E), Q.deg = 1 → G.RedAt Q W → IsValueAtPlace Q t x →
      O.valuation x < 1

theorem small_ofG (h : Api_Disc5G.{0}) : DiscCoordinateMemMaximalIdeal := by
  intro E _ O F _ _ Fb _ _ hR hc G hG W hW t ht hu Q x hQ hQW hx
  obtain ⟨io, hio, -⟩ := h E O F Fb hc hR G hG W hW t ht hu
  exact (hio.2.2.2.1 Q hQ hQW x hx).2.1

theorem sq_ltG {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) : a ^ 2 < a := by
  rw [sq]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 h0) h1

theorem valuation_disc_coordinate_lt_one (hs : DiscCoordinateMemMaximalIdeal) {E : Type} [Field E] {O : ValuationSubring E} {F : Type}
    [Field F] [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hR : PerfectField (IsLocalRing.ResidueField O)) (hc : ClosedRk1G E O) (G : GoodRed E O F Fb)
    (hG : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (P0 : HPlace E F) (hP0 : P0.deg = 1) (t : F)
    (ht : t ∈ G.discRing2 (G.redPt2 h P0 hP0)) (hu : IsUnif (G.redPt2 h P0 hP0) (G.red t))
    (Q : HPlace E F) (x : E)
    (hQ : Q.deg = 1 ∧ G.RedAt Q (G.redPt2 h P0 hP0) ∧ IsValueAtPlace Q t x) : O.valuation x < 1 :=
  hs E O F Fb hR hc G hG _ (h P0 hP0).1.choose_spec.2 t ht hu Q x hQ.1 hQ.2.1 hQ.2.2

theorem reductionKernelUltrametric_of_linearEstimate (hs : DiscCoordinateMemMaximalIdeal) (hL : ReductionKernelLinearEstAlgClosed) : ReductionKernelUltrametric := by
  intro E _ O F _ _ Fb _ _ hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 Qx Qy Qz x y z rh hx hy
    hz hprin hxr hyr
  have hlt : ∀ i, O.valuation (z i) < 1 := fun i =>
    valuation_disc_coordinate_lt_one hs hR hc G hG h (P0 i) (hP0 i) (t i) (ht i) (hu i) _ _ (hz i)
  by_contra hne
  push_neg at hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (z i))
    ⟨j, Finset.mem_univ _⟩
  have hkj : O.valuation rh < O.valuation (z k) := lt_of_lt_of_le hj (hk j (Finset.mem_univ _))
  have hk0 : z k ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hkj
    exact absurd hkj (not_lt.2 zero_le)
  have hv0 : O.valuation (z k) ≠ 0 := (Valuation.ne_zero_iff _).2 hk0
  have key := hL E O F Fb hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 3 ![1, -1, -1]
    ![Qz, Qx, Qy] ![z, x, y] 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (z k)
    (by intro a i; fin_cases a; exacts [(hz i).1, (hx i).1, (hy i).1])
    (by intro a i; fin_cases a; exacts [(hz i).2.1, (hx i).2.1, (hy i).2.1])
    (by intro a i; fin_cases a; exacts [(hz i).2.2, (hx i).2.2, (hy i).2.2])
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hk0 (hlt k)
    (by
      intro a i
      fin_cases a
      exacts [hk i (Finset.mem_univ _), (hxr i).trans hkj.le, (hyr i).trans hkj.le])
    (fun j => j.elim0) (fun j => j.elim0)
    (by
      convert hprin using 1
      simp [Fin.sum_univ_three, sub_eq_add_neg]) k
  have e : ∑ a, ((![1, -1, -1] : Fin 3 → ℤ) a : E) * (![z, x, y] a k) = z k - x k - y k := by
    simp [Fin.sum_univ_three]
    ring
  rw [e] at key
  have h1 : O.valuation ((z k - x k - y k) + x k + y k) ≤
      max (max (O.valuation (z k - x k - y k)) (O.valuation (x k))) (O.valuation (y k)) :=
    (O.valuation.map_add _ _).trans (max_le_max (O.valuation.map_add _ _) le_rfl)
  have hzk : (z k - x k - y k) + x k + y k = z k := by ring
  rw [hzk] at h1
  have hsq := sq_ltG hv0 (hlt k)
  exact lt_irrefl _ (h1.trans_lt (max_lt (max_lt (key.trans_lt hsq) ((hxr k).trans_lt hkj))
    ((hyr k).trans_lt hkj)))

theorem reductionKernelNoPrimeToTorsion_of_linearEstimate (hs : DiscCoordinateMemMaximalIdeal) (hL : ReductionKernelLinearEstAlgClosed) : ReductionKernelNoPrimeToTorsion := by
  intro E _ O F _ _ Fb _ _ hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 Qx x N hx hN hprin
  have hlt : ∀ i, O.valuation (x i) < 1 := fun i =>
    valuation_disc_coordinate_lt_one hs hR hc G hG h (P0 i) (hP0 i) (t i) (ht i) (hu i) _ _ (hx i)
  by_contra hne
  push_neg at hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i))
    ⟨j, Finset.mem_univ _⟩
  have hk0 : x k ≠ 0 := by
    intro h0
    have h2 := hk j (Finset.mem_univ _)
    rw [h0, map_zero] at h2
    exact hj ((Valuation.zero_iff _).1 (le_antisymm h2 zero_le))
  have hv0 : O.valuation (x k) ≠ 0 := (Valuation.ne_zero_iff _).2 hk0
  have key := hL E O F Fb hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 1 ![N]
    ![Qx] ![x] 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (x k)
    (by intro a i; fin_cases a; exact (hx i).1)
    (by intro a i; fin_cases a; exact (hx i).2.1)
    (by intro a i; fin_cases a; exact (hx i).2.2)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hk0 (hlt k)
    (by intro a i; fin_cases a; exact hk i (Finset.mem_univ _))
    (fun j => j.elim0) (fun j => j.elim0)
    (by
      convert hprin using 1
      simp) k
  have e : ∑ a, ((![N] : Fin 1 → ℤ) a : E) * (![x] a k) = (N : E) * x k := by
    simp
  rw [e, map_mul, hN, one_mul] at key
  exact lt_irrefl _ (key.trans_lt (sq_ltG hv0 (hlt k)))

theorem reductionKernelMultipleBound_of_linearEstimate (hs : DiscCoordinateMemMaximalIdeal) (hL : ReductionKernelLinearEstAlgClosed) : ReductionKernelMultipleBound := by
  intro E _ O F _ _ Fb _ _ hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 Qx Qz x z m rh hx hz
    hprin hxr i
  have hlt : ∀ i, O.valuation (z i) < 1 := fun i =>
    valuation_disc_coordinate_lt_one hs hR hc G hG h (P0 i) (hP0 i) (t i) (ht i) (hu i) _ _ (hz i)
  by_cases hr1 : 1 ≤ O.valuation rh
  · refine le_max_of_le_right ((hlt i).le.trans ?_)
    rw [sq]
    exact hr1.trans (le_mul_of_one_le_right' hr1)
  push_neg at hr1
  by_cases hz0 : ∀ i, z i = 0
  · rw [hz0 i, map_zero]
    exact zero_le
  push_neg at hz0
  obtain ⟨j, hj⟩ := hz0
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (z i))
    ⟨j, Finset.mem_univ _⟩
  have hk0 : z k ≠ 0 := by
    intro h0
    have h2 := hk j (Finset.mem_univ _)
    rw [h0, map_zero] at h2
    exact hj ((Valuation.zero_iff _).1 (le_antisymm h2 zero_le))
  have hv0 : O.valuation (z k) ≠ 0 := (Valuation.ne_zero_iff _).2 hk0
  have hmx : ∀ i, O.valuation ((m : E) * x i) ≤ O.valuation ((m : E) * rh) := fun i => by
    rw [map_mul, map_mul]
    gcongr
    exact hxr i
  have hsplit : ∀ i, O.valuation (z i) ≤
      max (O.valuation (z i - (m : E) * x i)) (O.valuation ((m : E) * x i)) := fun i => by
    have h1 := O.valuation.map_add (z i - (m : E) * x i) ((m : E) * x i)
    rwa [sub_add_cancel] at h1
  have e : ∀ i, ∑ a, ((![1, -m] : Fin 2 → ℤ) a : E) * (![z, x] a i) = z i - (m : E) * x i := by
    intro i
    simp [Fin.sum_univ_two]
    ring
  by_cases hkr : O.valuation (z k) ≤ O.valuation rh
  · have hr0 : rh ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hkr
      exact hv0 (le_antisymm hkr zero_le)
    have key := hL E O F Fb hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 2 ![1, -m]
      ![Qz, Qx] ![z, x] 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rh
      (by intro a i; fin_cases a; exacts [(hz i).1, (hx i).1])
      (by intro a i; fin_cases a; exacts [(hz i).2.1, (hx i).2.1])
      (by intro a i; fin_cases a; exacts [(hz i).2.2, (hx i).2.2])
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hr0 hr1
      (by intro a i; fin_cases a; exacts [(hk i (Finset.mem_univ _)).trans hkr, hxr i])
      (fun j => j.elim0) (fun j => j.elim0)
      (by
        convert hprin using 1
        simp [Fin.sum_univ_two, sub_eq_add_neg]) i
    rw [e] at key
    exact (hsplit i).trans (max_le (key.trans (le_max_right _ _)) ((hmx i).trans (le_max_left _ _)))
  · push_neg at hkr
    have key := hL E O F Fb hE hR hc G hG h g P0 hP0 t hinj hfin ht hu h0 2 ![1, -m]
      ![Qz, Qx] ![z, x] 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (z k)
      (by intro a i; fin_cases a; exacts [(hz i).1, (hx i).1])
      (by intro a i; fin_cases a; exacts [(hz i).2.1, (hx i).2.1])
      (by intro a i; fin_cases a; exacts [(hz i).2.2, (hx i).2.2])
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hk0 (hlt k)
      (by intro a i; fin_cases a; exacts [hk i (Finset.mem_univ _), (hxr i).trans hkr.le])
      (fun j => j.elim0) (fun j => j.elim0)
      (by
        convert hprin using 1
        simp [Fin.sum_univ_two, sub_eq_add_neg]) k
    rw [e] at key
    have hsq := sq_ltG hv0 (hlt k)
    rcases le_max_iff.1 (hsplit k) with h2 | h2
    · exact absurd (h2.trans_lt (key.trans_lt hsq)) (lt_irrefl _)
    · exact le_max_of_le_left ((hk i (Finset.mem_univ _)).trans (h2.trans (hmx k)))

theorem coordBoundsOfLinearEstimate_of_discCoordinate (hs : DiscCoordinateMemMaximalIdeal) : CoordBoundsOfLinearEstimate := fun hL =>
  ⟨reductionKernelUltrametric_of_linearEstimate hs hL, reductionKernelNoPrimeToTorsion_of_linearEstimate hs hL, reductionKernelMultipleBound_of_linearEstimate hs hL⟩

end V
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Uniqueness
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.ReductionTranscendental
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PushforwardSum
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.ValueZeroIffPole
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.LegendreEquation
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
section U0Lf
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K}

theorem mem_place_of_has_value {k' L : Type} [Field k'] [Field L] [Algebra k' L] {W : HPlace k' L} {f : L} {c : k'}
    (h : Val W f c) : f ∈ W.1 := by
  have h' : W.1.valuation (f - algebraMap k' L c) < 1 := h
  have hc : algebraMap k' L c ∈ W.1 := W.2.1 c
  have h1 : f - algebraMap k' L c ∈ W.1 := (W.1.valuation_le_one_iff _).1 (le_of_lt h')
  simpa using add_mem h1 hc

theorem place_valuation_algebraMap_eq_one₁₇ {k' L : Type} [Field k'] [Field L] [Algebra k' L] (W : HPlace k' L) {c : k'} (hc : c ≠ 0) :
    W.1.valuation (algebraMap k' L c) = 1 := by
  have h1 := W.2.1 c
  have h2 := W.2.1 c⁻¹
  have hne : algebraMap k' L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have e : algebraMap k' L c⁻¹ = (algebraMap k' L c)⁻¹ := map_inv₀ _ _
  rw [e] at h2
  have a1 := (W.1.valuation_le_one_iff _).2 h1
  have a2 := (W.1.valuation_le_one_iff _).2 h2
  refine le_antisymm a1 ?_
  have : W.1.valuation (algebraMap k' L c) * W.1.valuation (algebraMap k' L c)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  calc (1 : _) = W.1.valuation (algebraMap k' L c) * W.1.valuation (algebraMap k' L c)⁻¹ := this.symm
    _ ≤ W.1.valuation (algebraMap k' L c) * 1 := by gcongr
    _ = _ := mul_one _

theorem prod_mem_and_reduction_prod (i : Fin M.n) {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ w, f w ∈ M.V i) :
    (∏ w ∈ s, f w) ∈ M.V i ∧ M.red i (∏ w ∈ s, f w) = ∏ w ∈ s, M.red i (f w) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨one_mem _, IntegralClosureSubalgebra.red_one i⟩
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.prod_insert hw]
    exact ⟨mul_mem (hf w) ih.1, by rw [IntegralClosureSubalgebra.red_mul (hf w) ih.1, ih.2]⟩

theorem mem_place_of_isUniformizer {k' L : Type} [Field k'] [Field L] [Algebra k' L] {W : HPlace k' L} {s : L} (hs : IsUnif W s) : s ∈ W.1 :=
  (W.1.valuation_le_one_iff _).1 (le_of_lt hs.1)
end U0Lf
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
section U0Lf2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K}

theorem exists_reduction_eq_mul_prod_pow (hM3 : M3) (X : ModelInDiscsAtInfinity M τ C) (i : Fin M.n) (g : M.Fb i)
    (hg : ∀ j (W : HPlace κ (M.Fb i)), X.w j = ⟨i, W⟩ → g ∈ W.1) :
    ∃ (Zs : Finset (HPlace κ (M.Fb i))) (d : HPlace κ (M.Fb i) → κ) (N : ℕ) (a : F), a ∈ IntegralOverChart b M.t⁻¹ ∧
      (∀ W ∈ Zs, d W ≠ 0) ∧ M.red i a = g * ∏ W ∈ Zs, (M.red i M.t⁻¹ - algebraMap κ _ (d W)) ^ N := by
  have hκ : IsAlgClosed κ := ZeroSetFiniteness.residueField_isAlgClosed_of_constants b
  have hFF : IsFunField κ (M.Fb i) := (M.rd i).1
  set T := M.red i M.t⁻¹ with hT
  have htT : M.red i M.t * T = 1 := by
    rw [hT, ← IntegralClosureSubalgebra.red_mul (IntegralClosureSubalgebra.t_mem i) (IntegralClosureSubalgebra.u_mem i), mul_inv_cancel₀ (IntegralClosureSubalgebra.t_ne M), IntegralClosureSubalgebra.red_one]
  obtain ⟨hbadfin, m, hM3m⟩ := hM3 l Ω κ F b M
  set Z : Set (HPlace κ (M.Fb i)) := {W | T ∈ W.1 ∧ (g ∉ W.1 ∨ ¬ M.Gd ⟨i, W⟩)} with hZ
  have hZfin : Z.Finite := by
    have h1 : {W : HPlace κ (M.Fb i) | g ∉ W.1}.Finite := by
      by_cases hg0 : g = 0
      · have : {W : HPlace κ (M.Fb i) | g ∉ W.1} = ∅ := by
          ext W; simp [hg0]
        rw [this]; exact Set.finite_empty
      · refine (ZeroSetFiniteness.finite_valuation_ne_one₂ hFF hg0).subset fun W hW => ?_
        intro h1; apply hW; exact (W.1.valuation_le_one_iff _).1 (le_of_eq h1)
    have h2 : {W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}.Finite :=
      hbadfin.preimage (Set.injOn_of_injective sigma_mk_injective)
    exact (h1.union h2).subset fun W hW => hW.2
  set Zs := hZfin.toFinset with hZs
  let d : HPlace κ (M.Fb i) → κ := fun W => if h : ∃ c, Val W T c then h.choose else 0
  have hd : ∀ W ∈ Zs, Val W T (d W) := fun W hW => by
    have hW' : W ∈ Z := hZfin.mem_toFinset.1 hW
    have hex : ∃ c, Val W T c := ZeroSetFiniteness.val_ex hFF W hW'.1
    simp only [d, dif_pos hex]; exact hex.choose_spec
  have hd0 : ∀ W ∈ Zs, d W ≠ 0 := fun W hW h0 => by
    have hW' : W ∈ Z := hZfin.mem_toFinset.1 hW
    have hv : W.1.valuation T < 1 := by
      have := hd W hW; rw [h0] at this
      have h' : W.1.valuation (T - algebraMap κ _ 0) < 1 := this
      simpa using h'
    have ht : M.red i M.t ∉ W.1 := fun ht => by
      have h1 : W.1.valuation (M.red i M.t * T) = 1 := by rw [htT, map_one]
      rw [map_mul] at h1
      have h2 := (W.1.valuation_le_one_iff _).2 ht
      have : W.1.valuation (M.red i M.t) * W.1.valuation T < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' h2) hv
      rw [h1] at this; exact lt_irrefl _ this
    obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 ⟨i, W⟩).1 ht
    have hG := (X.pl.2.2.2.2 j).1
    rw [hj] at hG
    rcases hW'.2 with h | h
    · exact h (hg j W hj)
    · exact h hG
  let Kf : HPlace κ (M.Fb i) → ℕ := fun W => if h : ∃ K : ℕ, ∀ s, IsUnif W s → g * s ^ K ∈ W.1 then h.choose else 0
  have hKf : ∀ W : HPlace κ (M.Fb i), ∀ s, IsUnif W s → g * s ^ Kf W ∈ W.1 := fun W => by
    have hex : ∃ K : ℕ, ∀ s, IsUnif W s → g * s ^ K ∈ W.1 := by
      by_cases hg0 : g = 0
      · exact ⟨0, fun s _ => by rw [hg0, zero_mul]; exact zero_mem _⟩
      obtain ⟨k0, hk0⟩ := ZeroSetFiniteness.disc hFF W hg0
      refine ⟨(-k0).toNat, fun s hs => ?_⟩
      have hs0 : W.1.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 (ne_zero_of_isUnif hs)
      rw [← W.1.valuation_le_one_iff, map_mul, map_pow, hk0 s hs, ← zpow_natCast, ← zpow_add₀ hs0]
      have hnn : 0 ≤ k0 + ((-k0).toNat : ℤ) := by omega
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      exact pow_le_one₀ zero_le ((W.1.valuation_le_one_iff _).2 (mem_place_of_isUniformizer hs))
    simp only [Kf, dif_pos hex]; exact hex.choose_spec
  set N := m + ∑ W ∈ Zs, Kf W with hN
  set eb := ∏ W ∈ Zs, (T - algebraMap κ _ (d W)) ^ N with heb
  have hTW : ∀ W : HPlace κ (M.Fb i), T ∈ W.1 → ∀ W' , T - algebraMap κ (M.Fb i) (d W') ∈ W.1 := fun W hW W' =>
    sub_mem hW (W.2.1 _)
  have hebW : ∀ W : HPlace κ (M.Fb i), T ∈ W.1 → eb ∈ W.1 := fun W hW =>
    prod_mem fun W' _ => pow_mem (hTW W hW W') _
  have hZv : ∀ W ∈ Zs, ∀ s, IsUnif W s → W.1.valuation (g * eb) ≤ W.1.valuation s ^ m := fun W hW s hs => by
    have hW' : W ∈ Z := hZfin.mem_toFinset.1 hW
    have hv1 : W.1.valuation (T - algebraMap κ _ (d W)) ≤ W.1.valuation s := hs.2 _ (hd W hW)
    have hsl : W.1.valuation s ≤ 1 := (W.1.valuation_le_one_iff _).2 (mem_place_of_isUniformizer hs)
    have hsplit : eb = (T - algebraMap κ _ (d W)) ^ N * ∏ W' ∈ Zs.erase W, (T - algebraMap κ _ (d W')) ^ N := by
      rw [heb, ← Finset.mul_prod_erase Zs _ hW]
    have hrest : W.1.valuation (∏ W' ∈ Zs.erase W, (T - algebraMap κ _ (d W')) ^ N) ≤ 1 :=
      (W.1.valuation_le_one_iff _).2 (prod_mem fun W' _ => pow_mem (hTW W hW'.1 W') _)
    have hKle : Kf W ≤ ∑ W ∈ Zs, Kf W := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hW
    have hNs : N = Kf W + (N - Kf W) := by omega
    have hmle : m ≤ N - Kf W := by omega
    have hgK := (W.1.valuation_le_one_iff _).2 (hKf W s hs)
    rw [map_mul, map_pow] at hgK
    calc W.1.valuation (g * eb) = W.1.valuation g * (W.1.valuation (T - algebraMap κ _ (d W)) ^ N *
          W.1.valuation (∏ W' ∈ Zs.erase W, (T - algebraMap κ _ (d W')) ^ N)) := by
          rw [map_mul, hsplit, map_mul, map_pow]
      _ ≤ W.1.valuation g * (W.1.valuation s ^ N * 1) := by gcongr
      _ = (W.1.valuation g * W.1.valuation s ^ Kf W) * W.1.valuation s ^ (N - Kf W) := by
          rw [mul_one, mul_assoc, ← pow_add, ← hNs]
      _ ≤ 1 * W.1.valuation s ^ (N - Kf W) := by gcongr
      _ ≤ W.1.valuation s ^ m := by rw [one_mul]; exact pow_le_pow_right_of_le_one' hsl hmle
  obtain ⟨a, haI, hared⟩ := hM3m M.t⁻¹ (Or.inr rfl) (Pi.single i (g * eb)) (by
    rintro ⟨i', W⟩ hW
    by_cases hi : i' = i
    · subst hi
      simp only [Pi.single_eq_same]
      have hTW' : T ∈ W.1 := hW
      by_cases hWZ : W ∈ Zs
      · obtain ⟨s, hs⟩ := ZeroSetFiniteness.unif_ex hFF W
        refine ⟨(W.1.valuation_le_one_iff _).1 (le_trans (hZv W hWZ s hs) (pow_le_one₀ zero_le
          ((W.1.valuation_le_one_iff _).2 (mem_place_of_isUniformizer hs)))), fun _ s hs => hZv W hWZ s hs⟩
      · have hnot : ¬ (T ∈ W.1 ∧ (g ∉ W.1 ∨ ¬ M.Gd ⟨i', W⟩)) := fun h => hWZ (hZfin.mem_toFinset.2 h)
        push Not at hnot
        obtain ⟨hgW, hGW⟩ := hnot hTW'
        exact ⟨mul_mem hgW (hebW W hTW'), fun h => absurd hGW h⟩
    · simp only [Pi.single_eq_of_ne hi]
      exact ⟨zero_mem _, fun _ s _ => by rw [map_zero]; exact zero_le⟩)
  refine ⟨Zs, d, N, a, haI, hd0, ?_⟩
  have := hared i
  rw [Pi.single_eq_same] at this
  exact this

theorem exists_lift_regular_over_discs (hM1 : M1) (hM3 : M3) (X : ModelInDiscsAtInfinity M τ C) (i : Fin M.n) (g : M.Fb i)
    (hg : ∀ j (W : HPlace κ (M.Fb i)), X.w j = ⟨i, W⟩ → g ∈ W.1) :
    ∃ x ∈ M.V i, M.red i x = g ∧ ∀ j, (X.w j).1 = i → ∀ P, M.PlaceReducesTo₂ P (X.w j) → x ∈ P.1 := by
  obtain ⟨Zs, d, N, a, haI, hd0, hared⟩ := exists_reduction_eq_mul_prod_pow hM3 X i g hg
  set T := M.red i M.t⁻¹ with hT
  have htT : M.red i M.t * T = 1 := by
    rw [hT, ← IntegralClosureSubalgebra.red_mul (IntegralClosureSubalgebra.t_mem i) (IntegralClosureSubalgebra.u_mem i), mul_inv_cancel₀ (IntegralClosureSubalgebra.t_ne M), IntegralClosureSubalgebra.red_one]
  have hsur : Function.Surjective b.r := b.ok.2.1
  let cf : HPlace κ (M.Fb i) → b.O := fun W => (hsur (d W)).choose
  have hcf : ∀ W, b.r (cf W) = d W := fun W => (hsur (d W)).choose_spec
  set e : F := ∏ W ∈ Zs, (M.t⁻¹ - algebraMap Ω F (cf W : Ω)) ^ N with he
  have hfac : ∀ W, (M.t⁻¹ - algebraMap Ω F (cf W : Ω)) ^ N ∈ M.V i := fun W =>
    pow_mem (sub_mem (IntegralClosureSubalgebra.u_mem i) (IntegralClosureSubalgebra.alg_mem i (cf W))) _
  obtain ⟨heV, hered⟩ := prod_mem_and_reduction_prod (M := M) i Zs (fun W => (M.t⁻¹ - algebraMap Ω F (cf W : Ω)) ^ N) hfac
  have hredf : ∀ W, M.red i ((M.t⁻¹ - algebraMap Ω F (cf W : Ω)) ^ N) = (T - algebraMap κ _ (d W)) ^ N := fun W => by
    rw [IntegralClosureSubalgebra.red_pow (sub_mem (IntegralClosureSubalgebra.u_mem i) (IntegralClosureSubalgebra.alg_mem i (cf W))),
      IntegralClosureSubalgebra.red_sub (IntegralClosureSubalgebra.u_mem i) (IntegralClosureSubalgebra.alg_mem i (cf W)), ZeroSetFiniteness.red_alg M i (cf W), hcf]
  set eb := ∏ W ∈ Zs, (T - algebraMap κ (M.Fb i) (d W)) ^ N with heb
  have hre : M.red i e = eb := by rw [he, hered]; exact Finset.prod_congr rfl fun W _ => hredf W
  have hfac0 : ∀ W, T - algebraMap κ (M.Fb i) (d W) ≠ 0 := fun W => by
    have h := ZeroSetFiniteness.aeval_red_ne_zero M (Or.inr rfl) i (Polynomial.X_sub_C_ne_zero (d W))
    simpa [Polynomial.aeval_X, Polynomial.aeval_C] using h
  have heb0 : eb ≠ 0 := Finset.prod_ne_zero_iff.2 fun W _ => pow_ne_zero _ (hfac0 W)
  have he0 : e ≠ 0 := fun h0 => heb0 (by rw [← hre, h0, ZeroSetFiniteness.red_zero])
  have heU : IsUnit (⟨e, heV⟩ : M.V i) := by
    have := (M.rd i).2.1
    refine isUnit_of_map_unit (M.R i) _ ?_
    rw [← IntegralClosureSubalgebra.red_of heV, hre]; exact Ne.isUnit heb0
  have hinvV : e⁻¹ ∈ M.V i := by
    have h1 := ((M.V i).valuation_eq_one_iff _).1 heU
    refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
    rw [map_inv₀]; simp only at h1; rw [h1, inv_one]
  have hinvred : M.red i e⁻¹ = eb⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hre, ← IntegralClosureSubalgebra.red_mul heV hinvV, mul_inv_cancel₀ he0, IntegralClosureSubalgebra.red_one]
  have haV : a ∈ M.V i := ZeroSetFiniteness.itV M hM1 (Or.inr rfl) haI i
  refine ⟨a * e⁻¹, mul_mem haV hinvV, ?_, ?_⟩
  · rw [IntegralClosureSubalgebra.red_mul haV hinvV, hinvred, hared, mul_inv_cancel_right₀ heb0]
  intro j hj P hOv
  have hnt : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 _).2 ⟨j, rfl⟩
  have hch : M.ch (X.w j) = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hnt]
  have haP : a ∈ P.1 := by
    obtain ⟨c, hc, -⟩ := hOv a (by rw [hch]; exact haI)
    exact mem_place_of_has_value hc
  have heI : e ∈ IntegralOverChart b M.t⁻¹ := (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.prod_mem _ fun W _ =>
    Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (IntegralClosureSubalgebra.mem_u _) (IntegralClosureSubalgebra.mem_c _ (cf W))) _)
  obtain ⟨c', hc'P, hc'W⟩ := hOv e (by rw [hch]; exact heI)
  have hc'0 : b.r c' ≠ 0 := by
    have key : ∀ w : M.SpecialFibrePlace, w = X.w j → w.1 = i → Val w.2 (M.red w.1 e) (b.r c') → b.r c' ≠ 0 := by
      rintro ⟨i', W⟩ hw hi hv
      simp only at hi
      subst hi
      have hntW : M.red i' M.t ∉ W.1 := (X.pl.2.2.2.1 ⟨i', W⟩).2 ⟨j, hw.symm⟩
      have hgt : 1 < W.1.valuation (M.red i' M.t) := by
        by_contra h; push Not at h; exact hntW ((W.1.valuation_le_one_iff _).1 h)
      have hvT : W.1.valuation T < 1 := by
        have h1 : W.1.valuation (M.red i' M.t) * W.1.valuation T = 1 := by rw [← map_mul, htT, map_one]
        by_contra h; push Not at h
        have : 1 < W.1.valuation (M.red i' M.t) * W.1.valuation T :=
          calc (1 : _) < W.1.valuation (M.red i' M.t) := hgt
            _ = W.1.valuation (M.red i' M.t) * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
        rw [h1] at this; exact lt_irrefl _ this
      have hv1 : W.1.valuation eb = 1 := by
        rw [heb, map_prod]
        refine Finset.prod_eq_one fun W' hW' => ?_
        rw [map_pow, Valuation.map_sub_eq_of_lt_right _ (by rw [place_valuation_algebraMap_eq_one₁₇ W (hd0 W' hW')]; exact hvT),
          place_valuation_algebraMap_eq_one₁₇ W (hd0 W' hW'), one_pow]
      intro h0
      have hv' : W.1.valuation (M.red i' e - algebraMap κ _ (b.r c')) < 1 := hv
      rw [h0, map_zero, sub_zero, hre, hv1] at hv'
      exact lt_irrefl _ hv'
    exact key _ rfl hj hc'W
  have hc'0' : (c' : Ω) ≠ 0 := fun h => hc'0 (by rw [show c' = 0 from Subtype.ext h, map_zero])
  have hvP : P.1.valuation e = 1 := by
    have h1 : P.1.valuation (e - algebraMap Ω F c') < 1 := hc'P
    have h2 := place_valuation_algebraMap_eq_one₁₇ P hc'0'
    have : e = (e - algebraMap Ω F c') + algebraMap Ω F c' := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h2]; exact h1), h2]
  have heinvP : e⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hvP, inv_one])
  exact mul_mem haP heinvP

theorem exists_translate_regular_at_discs (hE1 : E1) (X : ModelInDiscsAtInfinity M τ C) (i : Fin M.n) {a : κ} (ha : IsLegendreParameter a) (u : PtL a (M.Fb i)) :
    ∃ (c : Pt a) (x y : M.Fb i) (h : (LegendreAffineCurve (algebraMap κ (M.Fb i) a)).Nonsingular x y), u + ct a c = .some x y h ∧
      ∀ j (W : HPlace κ (M.Fb i)), X.w j = ⟨i, W⟩ → x ∈ W.1 ∧ y ∈ W.1 := by
  have hκ : IsAlgClosed κ := ZeroSetFiniteness.residueField_isAlgClosed_of_constants b
  have hFF : IsFunField κ (M.Fb i) := (M.rd i).1
  have hinf : Infinite (Pt a) := PadicSections.G.LtL_T0_A.pt_infinite ha
  have hctinj : Function.Injective (fun c : Pt a => (ct a c : PtL a (M.Fb i))) := by
    intro c c' hcc
    simp only at hcc
    rcases c with _ | ⟨x, y, hxy⟩ <;> rcases c' with _ | ⟨x', y', hxy'⟩
    · rfl
    · exfalso
      obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hxy'
      have e0 := LtL_existsEquivariantCorrespondence_im_zero (algebraMap κ (M.Fb i)) (a := a) (algebraMap κ (M.Fb i) a)
      unfold ct at hcc; change im _ _ (0 : Pt a) = _ at hcc; rw [e0, e'] at hcc; cases hcc
    · exfalso
      obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hxy
      have e0 := LtL_existsEquivariantCorrespondence_im_zero (algebraMap κ (M.Fb i)) (a := a) (algebraMap κ (M.Fb i) a)
      unfold ct at hcc; change _ = im _ _ (0 : Pt a) at hcc; rw [e0, e'] at hcc; cases hcc
    · obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hxy
      obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) rfl hxy'
      unfold ct at hcc; rw [e1, e2] at hcc
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hcc
      obtain ⟨hx, hy⟩ := hcc
      have hx' := (algebraMap κ (M.Fb i)).injective hx
      have hy' := (algebraMap κ (M.Fb i)).injective hy
      subst hx' hy'; rfl
  set bad : Set (Pt a) := {c | u + ct a c = 0} ∪ ⋃ j, {c | ∃ W : HPlace κ (M.Fb i), X.w j = ⟨i, W⟩ ∧ c = -vp a u W}
    with hbad
  have hbadfin : bad.Finite := by
    refine Set.Finite.union ?_ (Set.finite_iUnion fun j => ?_)
    · refine Set.Subsingleton.finite fun c hc c' hc' => hctinj ?_
      simp only [Set.mem_ofPred_eq] at hc hc'
      exact add_left_cancel (hc.trans hc'.symm)
    · refine Set.Subsingleton.finite fun c hc c' hc' => ?_
      obtain ⟨W, hW, rfl⟩ := hc
      obtain ⟨W', hW', rfl⟩ := hc'
      rw [hW] at hW'
      have : W = W' := eq_of_heq (Sigma.mk.inj hW').2
      rw [this]
  obtain ⟨c, hc⟩ := hbadfin.exists_notMem
  have hc1 : u + ct a c ≠ 0 := fun h => hc (Or.inl h)
  have hc2 : ∀ j (W : HPlace κ (M.Fb i)), X.w j = ⟨i, W⟩ → vp a (u + ct a c) W ≠ 0 := fun j W hW h0 => by
    rw [LtL_E2_A.pointValue_add a hFF hE1 ha W, LtL_E2_A.pointValue_constPoint] at h0
    exact hc (Or.inr (Set.mem_iUnion.2 ⟨j, W, hW, eq_neg_of_add_eq_zero_right h0⟩))
  revert hc1 hc2
  generalize hP : u + ct a c = P
  intro hc1 hc2
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd rfl hc1
  refine ⟨c, x, y, hxy, hP, fun j W hW => ?_⟩
  have hx : x ∈ W.1 := by
    by_contra hx
    exact hc2 j W hW ((LtL_E3_A.pointValue_eq_zero_iff_pole hFF ha hxy W).2 hx)
  exact ⟨hx, LtL_E3_A.y_mem hFF W (LtL_E2_E.legendre_equation_of_nonsingular₂ hxy) hx⟩
end U0Lf2
end PadicSections.G.LocalCurveModels

import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.RegularTranslate
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
section U7L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem exists_integral_red_eq_mul_prod_pow (hM3 : M3) (i : Fin M.n) (g : M.Fb i) (hGd : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → M.Gd ⟨i, W⟩)
    (hg : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → g ∈ W.1) :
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
    rcases hW'.2 with h | h
    · exact h (hg W ht)
    · exact h (hGd W ht)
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

theorem exists_lift_regular_over_places (hM1 : M1) (hM3 : M3) (i : Fin M.n) (g : M.Fb i) (hGd : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → M.Gd ⟨i, W⟩)
    (hg : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → g ∈ W.1) :
    ∃ x ∈ M.V i, M.red i x = g ∧ ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → ∀ P, M.PlaceReducesTo₂ P ⟨i, W⟩ → x ∈ P.1 := by
  obtain ⟨Zs, d, N, a, haI, hd0, hared⟩ := exists_integral_red_eq_mul_prod_pow hM3 i g hGd hg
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
  intro W hnt P hOv
  have hch : M.ch ⟨i, W⟩ = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hnt]
  have haP : a ∈ P.1 := by
    obtain ⟨c, hc, -⟩ := hOv a (by rw [hch]; exact haI)
    exact mem_place_of_has_value hc
  have heI : e ∈ IntegralOverChart b M.t⁻¹ := (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.prod_mem _ fun W _ =>
    Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (IntegralClosureSubalgebra.mem_u _) (IntegralClosureSubalgebra.mem_c _ (cf W))) _)
  obtain ⟨c', hc'P, hc'W⟩ := hOv e (by rw [hch]; exact heI)
  have hc'0 : b.r c' ≠ 0 := by
    have key : Val W (M.red i e) (b.r c') → b.r c' ≠ 0 := by
      intro hv
      have hgt : 1 < W.1.valuation (M.red i M.t) := by
        by_contra h; push Not at h; exact hnt ((W.1.valuation_le_one_iff _).1 h)
      have hvT : W.1.valuation T < 1 := by
        have h1 : W.1.valuation (M.red i M.t) * W.1.valuation T = 1 := by rw [← map_mul, htT, map_one]
        by_contra h; push Not at h
        have : 1 < W.1.valuation (M.red i M.t) * W.1.valuation T :=
          calc (1 : _) < W.1.valuation (M.red i M.t) := hgt
            _ = W.1.valuation (M.red i M.t) * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
        rw [h1] at this; exact lt_irrefl _ this
      have hv1 : W.1.valuation eb = 1 := by
        rw [heb, map_prod]
        refine Finset.prod_eq_one fun W' hW' => ?_
        rw [map_pow, Valuation.map_sub_eq_of_lt_right _ (by rw [place_valuation_algebraMap_eq_one₁₇ W (hd0 W' hW')]; exact hvT),
          place_valuation_algebraMap_eq_one₁₇ W (hd0 W' hW'), one_pow]
      intro h0
      have hv' : W.1.valuation (M.red i e - algebraMap κ _ (b.r c')) < 1 := hv
      rw [h0, map_zero, sub_zero, hre, hv1] at hv'
      exact lt_irrefl _ hv'
    exact key hc'W
  have hc'0' : (c' : Ω) ≠ 0 := fun h => hc'0 (by rw [show c' = 0 from Subtype.ext h, map_zero])
  have hvP : P.1.valuation e = 1 := by
    have h1 : P.1.valuation (e - algebraMap Ω F c') < 1 := hc'P
    have h2 := place_valuation_algebraMap_eq_one₁₇ P hc'0'
    have : e = (e - algebraMap Ω F c') + algebraMap Ω F c' := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h2]; exact h1), h2]
  have heinvP : e⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hvP, inv_one])
  exact mul_mem haP heinvP


end U7L
end PadicSections.G.LocalCurveModels

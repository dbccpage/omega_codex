import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.ChangeOfCentre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OneSide.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {e b : X.Au → ℤ_[p]} {d d₁ d₂ : SheetWithZero 2 X} {μ : ℕ} {φ φ₁ : ℕ → ℂ_[p]} {r : ℝ} {z : ℂ_[p]}
theorem formCoeff_smul (c : ℂ_[p]) (n : ℕ) : dv (c • φ) z n = c * dv φ z n := by
  unfold dv ser
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem lm_sz (B : CurvesOverTowers.Bd φ r) (n : ‖z‖ ≤ r) : IsSimpleZeroOfDlogForm 0 φ z ↔ z ≠ 0 ∧ dv φ z 0 = 0 ∧ dv φ z 1 ≠ 0 := by
  have a := series_theta_eq_mul_derivCoeff B n
  have c := series_theta_theta_sub_eq_sq_mul_derivCoeff B n
  unfold IsSimpleZeroOfDlogForm
  rw [map_zero, zero_add]
  refine and_congr_right fun z0 => ⟨?_, ?_⟩
  · rintro ⟨u, v⟩
    rw [u] at a c
    refine ⟨(mul_eq_zero.1 a.symm).resolve_left z0, fun q => v ?_⟩
    rw [q, mul_zero, sub_zero] at c
    exact c
  · rintro ⟨u, v⟩
    rw [u, mul_zero] at a
    rw [a, sub_zero] at c
    exact ⟨a, c ▸ mul_ne_zero (pow_ne_zero 2 z0) v⟩
theorem exists_isFormSeriesOnSheet (h : IsPointOnSheet A d) (k : A.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨c, φ, l⟩ := h.2.2.2.2.2.1.2 b k
  obtain rfl := (l1_z X.ep l.2).1.2 (fun s j q => t3_k k s (Subgroup.mem_sInf.2 fun H o => o.2.2 _ l.2.1.2.2.2.1.2.1.1.1 h.2.2.2.2.1 s j q))
  exact ⟨φ, l⟩
theorem lm_sub (sh : A.IsDiscSheet₂ (d.τ 1) d.V d.ρ d.b) (y : LiesOverPoint₃ A d d₁) :
    ∃ a : Qb p, d₁.τ 1 = d.τ 1 - X.c a ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (d₁.τ 1) d₁.V d₁.ρ d₁.b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b ∧ d₁.z + a = d.z := by
  obtain ⟨s, j, a, y1, y2, y3⟩ := y
  refine ⟨a, y1, fun W w => ?_, y3⟩
  have := smul_mem_Sp sh (mem_Fx_singleton_iff.1 (sh.2.1 (inv_mem j))) (y2 (Set.smul_mem_smul_set w))
  rwa [inv_smul_smul, sh.2.2.2.1.2.2.1 _ (inv_mem j)] at this
variable (hp : p ≠ 2)
include hp
theorem formCoeff_eq_of_liesOverPoint (h : IsPointOnSheet A d) (k : A.IsCoveringWithSameCusps A₁) (h₁ : IsPointOnSheet A₁ d₁) (y : LiesOverPoint₃ A d d₁) (l : IsFormSeriesOnSheet A b d φ) (l₁ : IsFormSeriesOnSheet A₁ (Set.indicator A₁.J b) d₁ φ₁) : dv φ₁ d₁.z = dv φ d.z := by
  obtain ⟨a, t1, i1, q1⟩ := lm_sub h.2.2.2.2.2.1.1 y
  exact q1 ▸ changeCentre_key hp l k (t1 ▸ (show A₁.Lo (d₁.τ 1) _ _ _ _ _ _ from l₁) :) (t1 ▸ i1 :) h₁.2.2.2.2.2.2.1
theorem formVanishesToOrder_iff_of_liesOverPoint (h : IsPointOnSheet A d) (k : A.IsCoveringWithSameCusps A₁) (h₁ : IsPointOnSheet A₁ d₁) (y : LiesOverPoint₃ A d d₁) (hb : A.IsPadicClass p b) : FormVanishesToOrder A b d μ ↔ FormVanishesToOrder A₁ (Set.indicator A₁.J b) d₁ μ := by
  obtain ⟨φ, l⟩ := exists_isFormSeriesOnSheet h hb
  obtain ⟨φ₁, l₁⟩ := exists_isFormSeriesOnSheet h₁ (hom_indicator_of_le hb k)
  rw [Vo_iff_forall_dv_eq_zero hp l, Vo_iff_forall_dv_eq_zero hp l₁, formCoeff_eq_of_liesOverPoint hp h k h₁ y l l₁]
theorem lm_sc (h : IsPointOnSheet A d) (hb : A.IsPadicClass p b) (j : ℕ) : FormVanishesToOrder A (p ^ j • b) d μ ↔ FormVanishesToOrder A b d μ := by
  obtain ⟨φ, l⟩ := exists_isFormSeriesOnSheet h hb
  have o := l2_add hp (localExpansion_zero_of_sheet l.2.1) l ((p ^ j : ℕ) : ℤ_[p])
  rw [zero_add, zero_add, zero_add, Nat.cast_smul_eq_nsmul, mul_zero] at o
  have n0 : zC p ((p ^ j : ℕ) : ℤ_[p]) ≠ 0 := by rw [map_natCast]; exact Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [Vo_iff_forall_dv_eq_zero hp (show IsFormSeriesOnSheet A (p ^ j • b) d _ from o), Vo_iff_forall_dv_eq_zero hp l]
  simp only [formCoeff_smul, mul_eq_zero, n0, false_or]
theorem zero_order_one_iff_isSimpleZeroOffCusps : HasZerosOfExactOrders A e ![d] ![1] ↔ IsSimpleZeroOffCusps A e d := by
  constructor
  · intro h
    obtain ⟨⟨t2, t0, c0, cl0, v, al, n, z0⟩, L, -⟩ : IsPointOnSheet A d ∧ IsFormSeriesOnSheet A e d d.φ ∧ _ := (h 0).1
    obtain ⟨a, c⟩ := dv_eq_zero_and_ne_zero_of_Zm hp h
    refine ⟨fun η _ => ⟨t2, t0, by rw [c0]; exact L, ?_, n, by rw [c0]; exact (lm_sz L.1 n).2 ⟨z0, a 0 one_pos, c⟩⟩, c0, cl0, v, al⟩
    rw [cl0]
    exact ⟨al.1, l2_h0 (pure_le_nhds 0), fun m => ⟨1, 1, by simp [l1_ap], placeValue_one al.1.2.2.2.1.2.1.1.1, fun s _ => by simp [l1_ap],
      fun W w => ⟨one_mem _, by simp [placeValue_one w.1.1]⟩⟩⟩
  · intro h
    obtain ⟨L, n, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp h
    obtain ⟨z0, a, c⟩ := (lm_sz L.1 n).1 sz
    obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p hp 2).1
    have o := h.1 η hη
    intro i
    obtain rfl := Subsingleton.elim i 0
    refine ⟨⟨⟨o.1, o.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, n, z0⟩, L, one_ne_zero, (Vo_iff_forall_dv_eq_zero hp L).2 fun j l => ?_, fun q => c (q _ L 1 (by norm_num))⟩,
      fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.1 l
    exact a
theorem exists_conj_formVanishesToOrder_of_liesOverPoint (h : IsPointOnSheet A d) (h₁ : IsPointOnSheet A₁ d₁) (y₁ : LiesOverPoint₃ A d d₁) (nm : ∀ s ∈ A.J, A₁.NormalisesGroupAndCusps s) (h₂ : IsPointOnSheet A₁ d₂) (y₂ : LiesOverPoint₃ A d d₂) :
    ∃ δ ∈ A.J, ∀ b μ, FormVanishesToOrder A₁ b d₁ μ → FormVanishesToOrder A₁ (cj ℤ_[p] δ b) d₂ μ := by
  have sh := h.2.2.2.2.2.1.1
  obtain ⟨a₁, t1, i1, q1⟩ := lm_sub sh y₁
  obtain ⟨a₂, t2, i2, q2⟩ := lm_sub sh y₂
  have n1 := h₁.2.2.2.2.2.2.1
  have n2 := h₂.2.2.2.2.2.2.1
  have s1 := h₁.2.2.2.2.2.1.1
  have s2 := h₂.2.2.2.2.2.1.1
  have q3 : d₂.z + a₂ = d₁.z + a₁ := q2.trans q1.symm
  obtain ⟨x, x1, x2⟩ : ∃ x, ‖x - a₁‖ ≤ ‖d₁.ρ‖ ∧ ‖x - a₂‖ ≤ ‖d₂.ρ‖ := by
    have : ‖a₂ - a₁‖ = ‖d₁.z - d₂.z‖ := by
      rw [← norm_algebraMap' ℂ_[p], map_sub]
      simp only [PadicComplex.coe_eq] at q3
      exact congrArg _ (by linear_combination q3)
    rcases le_total ‖d₂.ρ‖ ‖d₁.ρ‖ with l | l
    · exact ⟨a₂, this ▸ ultrametric_norm_sub_le₂ n1 (n2.trans l), by simp⟩
    · exact ⟨a₁, by simp, by rw [norm_sub_rev, this]; exact ultrametric_norm_sub_le₂ (n1.trans l) n2⟩
  obtain ⟨W, w, o⟩ := (s1.2.2.2.1.2.2.2.1 (x - a₁) (by rwa [s1.2.2.1, mem_closedBall_zero_iff])).2.1
  obtain ⟨W', w', o'⟩ := (s2.2.2.2.1.2.2.2.1 (x - a₂) (by rwa [s2.2.2.1, mem_closedBall_zero_iff])).2.1
  rw [t1, (sub_const_mem_iff_and_ev_sub_const w.1.1).2 (i1 w).1.2.1, sub_left_inj] at o
  rw [t2, (sub_const_mem_iff_and_ev_sub_const w'.1.1).2 (i2 w').1.2.1, sub_left_inj] at o'
  obtain ⟨δ, j, rfl⟩ := exists_smul_eq_of_ev_eq sh.1 sh.2.2.2.1 (i1 w) (i2 w') (o.trans o'.symm)
  refine ⟨δ, j, fun b μ vo φ₂ l₂ => ?_⟩
  have c := (l1_cs A).1 j
  have hb : A₁.IsPadicClass p b := by
    have := (l2_nat hp l₂ (nm δ⁻¹ (inv_mem j))).2.2.1
    rwa [chi_eq_one_of_mem_Fx_Cs ((l1_cs A).1 (inv_mem j)), Units.val_one, one_smul, ← cj_mul₂, inv_mul_cancel,
      show cj ℤ_[p] 1 b = b from funext fun s => congrArg b (by group)] at this
  obtain ⟨φ, l⟩ := exists_isFormSeriesOnSheet h₁ hb
  have N := l2_nat hp l (nm δ j)
  have S := (smul_mem_sheet_places_iff s1.2.2.2.1 δ).2 w
  rw [chi_eq_one_of_mem_Fx_Cs c, Units.val_one, one_smul] at N
  rw [t1, map_sub, mem_Fx_singleton_iff.1 (sh.2.1 j), mem_Fx_Cs_iff.1 c] at N S
  have E := derivCoeff_eq_of_common_place hp sh.1 N (t2 ▸ (show A₁.Lo (d₂.τ 1) _ _ _ _ _ _ from l₂) :) S (t2 ▸ w' :) (by rwa [norm_padicAbsGaloisGroup_apply]) n2 q3
  rw [show (fun k => X.res δ • φ k) = φ from funext fun k => by rw [res_eq_one_of_mem_J j]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul _] at E
  rw [E]
  exact vo φ l
end ProPGrothendieck.CurvesOverTowers

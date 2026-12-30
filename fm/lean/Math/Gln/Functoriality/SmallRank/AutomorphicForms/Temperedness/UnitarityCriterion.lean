import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem uni_bd (I : In) {X Z B : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (S : Finset (AutomorphicTensorProduct.Pl k))
    (g : ∀ v ∉ S, satI B v = tens (satI X v) (satI Z v) ∧ Tp X v ∧ SphI Z v) (s₁ : ℝ) (h1 : 1 < s₁) :
    ∃ C : ℝ, ∀ s : ℝ, s₁ ≤ s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C := by
  have hG := I.glob
  have mZ : ∀ i : Z.toEnumFinset, i.1.1 ∈ Z := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sZ : ∀ i : Z.toEnumFinset, RankinSelbergTheory.Sat i.1.1.f S (sa hG i.1.1) := fun i w hw =>
    (sa_spec hG i.1.1 w ((g w hw).2.2 _ (mZ i))).1
  have J := fun i : Z.toEnumFinset => (I.js k i.1.1.rk i.1.1.f S _ i.1.1.2 (uZ _ (mZ i)) (sZ i)).2 s₁ h1
  let c : ℝ := Fintype.card Z.toEnumFinset
  let n : ℝ := rank X
  let D : {v // v ∉ S} × ℕ → ℝ := fun x => n ^ 2 * (c * ∑ i : Z.toEnumFinset,
    ‖∑ j, sa hG i.1.1 x.1.1 j ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s₁)) / (x.2 + 1))
  have hD : Summable D := ((summable_sum fun i _ => J i).mul_left c).mul_left (n ^ 2)
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  have D0 : ∀ x, 0 ≤ D x := fun x => by
    have := qp x.1.1
    simp only [D, c, n]
    positivity
  refine ⟨Real.exp (∑' x, D x), fun s hs L hL => ?_⟩
  have s1 : 1 < s := by linarith
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw (satI B v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    obtain ⟨x, hx, x0, xq⟩ := qx v.1 s1
    have ex : SymplecticTransfer.qv v.1 ^ (-s) = x := by
      have := (qc v.1).symm.trans hx
      exact_mod_cast this
    refine eul_norm _ _ (by rw [ex]; exact x0.le) fun a ha => ?_
    rw [ex]
    obtain ⟨e1, e2, e3⟩ := g v.1 v.2
    rw [e1] at ha
    obtain ⟨t, ht, h2⟩ := Multiset.mem_bind.1 ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h2
    have := satake_normSq_lt I uZ e3 z hz
    rw [norm_mul, e2.2 t ht, one_mul]
    nlinarith
  choose ρ r1 r2 using ex
  refine prod_le_of D hD D0 _ _ ρ r1 r2 (fun v m => ?_) hL
  obtain ⟨e1, e2, e3⟩ := g v.1 v.2
  have b := bound_v hG Z (satI X v.1) e2.2 v.1 e3 (m + 1)
  rw [card_isobaricSatake_of_spherical I e2.1] at b
  have hy : (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (qp v.1).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  rw [e1]
  have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₁)) := (Real.rpow_pos_of_pos (qp v.1) _).le
  have x0 : 0 ≤ (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) := pow_nonneg (Real.rpow_pos_of_pos (qp v.1) _).le _
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have st : D (v, m) = (n ^ 2 * (c * ∑ i : Z.toEnumFinset, ‖∑ j, sa hG i.1.1 v.1 j ^ (m + 1)‖ ^ 2)) *
      SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₁)) / ((m : ℝ) + 1) := by
    simp only [D]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  rw [st]
  refine div_le_div_of_nonneg_right ?_ m0.le
  exact mul_le_mul b hy x0 (by simp only [n, c]; positivity)
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
set_option maxHeartbeats 1000000 in
theorem uni (I : In) : Uni := by
  intro k _ X Z B uX uZ tX W
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  by_contra hne
  have gB : ∀ᶠ w in cofinite, ∀ π ∈ B, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset B.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have gZ : ∀ᶠ w in cofinite, SphI Z w := by
    have := (Filter.eventually_all_finset Z.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := W.and (tX.and (gZ.and gB))
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (AutomorphicTensorProduct.Pl k) := fin.toFinset
  have hS : ∀ v ∉ S, satI B v = tens (satI X v) (satI Z v) ∧ Tp X v ∧ SphI Z v ∧ ∀ π ∈ B, ((uu π).loc v).Sph := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  obtain ⟨w0, e0, t0, z0, b0⟩ := G.exists
  have hsum := BaseChangeAndInduction.UnitarityOfLifts.sum_y hG hE B w0 b0 (by
    rw [e0]
    exact norm_tens _ _ t0.2 (nprod _ (satake_map_conj_eq_map_inv I uZ z0) (satake_ne_zero₂ I z0)))
  have hneg : ∃ i : B.toEnumFinset, yy i.1.1 < 0 := by
    by_contra hc
    push Not at hc
    apply hne
    intro π hπ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _))).1 hsum
      ⟨(π, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum B π hπ⟩ (Finset.mem_univ _)
    have hy : yy π = 0 := by
      rcases mul_eq_zero.1 hz with e | e
      · exact e
      · exact absurd (by exact_mod_cast e) π.2.ne'
    rw [f_eq π, hy, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary π
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : B.toEnumFinset => yy i.1.1) ⟨i0, Finset.mem_univ _⟩
  have hm : yy is.1.1 < 0 := lt_of_le_of_lt (hmin i0 (Finset.mem_univ _)) hi0
  have hy : ∀ i : B.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  set s0 : ℝ := 1 - 2 * yy is.1.1 with hs0
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.2.2 _ (mB i))).1
  have sD : ∀ j : B.toEnumFinset, RankinSelbergTheory.Sat (uu j.1.1).dual S (sa hG (NormalisedDualForm j.1.1)) := fun j w hw =>
    (sa_spec hG (NormalisedDualForm j.1.1) w (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE _ j.1.1.2 (unitaryNormalisation_unitary _) w ((hS w hw).2.2.2 _ (mB j))).1).1
  let a : B.toEnumFinset × B.toEnumFinset → ℂ := fun p => ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : B.toEnumFinset × B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1.1) (uu p.2.1.1).dual S _ _ p.1.1.1.2 p.2.1.1.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p.1) (sD p.2) ((s0 : ℂ) + a p)
  let Φ : ℂ → ℂ := fun z => ∏ p, F p (z + a p) / R p (z + a p)
  let N : ℕ := ∑ p : B.toEnumFinset × B.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p)
  have N1 : 1 ≤ N := by
    have e : (s0 : ℂ) + a (is, is) = ((1 : ℝ) : ℂ) := by
      simp only [a, hs0]; push_cast; ring
    have := Finset.single_le_sum (f := fun p : B.toEnumFinset × B.toEnumFinset => od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (is, is))
    simp only [e, BaseChangeAndInduction.UnitarityOfLifts.od_uu_dual_one_eq_one] at this
    exact this
  have a1 : ∀ p, 1 ≤ ((s0 : ℂ) + a p).re := fun p => by
    simp only [a, Complex.add_re, Complex.ofReal_re]
    linarith [hy p.1, hy p.2]
  have hs1 : 1 < s0 := by rw [hs0]; linarith
  obtain ⟨C, hC⟩ := uni_bd I uZ S (fun v hv => ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.1⟩) ((1 + s0) / 2) (by linarith)
  have C0 : ∀ s : ℝ, s0 < s → s < s0 + 1 → ‖Φ s‖ ≤ C * (s - s0) := fun s h1 h2 => by
    have ha : ∀ p, 1 < ((s : ℂ) + a p).re := fun p => by
      have := a1 p
      simp only [Complex.add_re, Complex.ofReal_re] at this ⊢
      linarith
    have L := hasProd_prod (s := Finset.univ) fun p _ => H p _ (ha p)
    have E : (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) =
        fun v : {v // v ∉ S} => ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [Finset.prod_inv_distrib, BaseChangeAndInduction.UnitarityOfLifts.eval_eulerFactor_isobaric_conj hG hE B v.1 (hS v.1 v.2).2.2.2 s, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have e : (s : ℂ) + a (i, j) = s + yy i.1.1 + yy j.1.1 := by
        simp only [a]; push_cast; ring
      rw [e]
    have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) _ := L
    rw [E] at L'
    have bd := hC s (by linarith) _ L'
    have d0 : (0 : ℝ) < s - s0 := by linarith
    have d1 : ((s : ℂ) - s0) ≠ 0 := by exact_mod_cast d0.ne'
    have e : Φ s = (∏ p, F p (s + a p) / (((s : ℂ) + a p - ((s0 : ℂ) + a p)) ^ od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p) * R p (s + a p))) *
        ((s : ℂ) - s0) ^ N := by
      simp only [N, Φ]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have r0 := pR p _ (ha p)
      rw [add_sub_add_right_eq_sub]
      field_simp
    rw [e, norm_mul, norm_pow]
    have n1 : ‖(s : ℂ) - s0‖ = s - s0 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg d0.le]
    rw [n1]
    have C1 : 0 ≤ C := (norm_nonneg _).trans bd
    have p1 : (s - s0) ^ N ≤ s - s0 := by
      calc (s - s0) ^ N ≤ (s - s0) ^ 1 := pow_le_pow_of_le_one d0.le (by linarith) N1
        _ = s - s0 := pow_one _
    exact mul_le_mul bd p1 (by positivity) C1
  have cont : ContinuousAt Φ (s0 : ℂ) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    exact ContinuousAt.div ((dF p).continuous.comp (continuous_id.add continuous_const)).continuousAt
      ((dR p).continuous.comp (continuous_id.add continuous_const)).continuousAt (nR p)
  have z := zero_of_bd Φ s0 C cont C0
  exact (Finset.prod_ne_zero_iff.2 fun p _ => div_ne_zero (nF p (a1 p)) (nR p)) z
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
set_option maxHeartbeats 1000000 in
theorem unit_of_partial_lFunction_bounded (I : In) (B : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ v ∉ S, ∀ π ∈ B, ((uu π).loc v).Sph)
    (w0 : AutomorphicTensorProduct.Pl k) (hw0 : w0 ∉ S) (n0 : ‖(satI B w0).prod‖ = 1)
    (bd : ∀ s₁ : ℝ, 1 < s₁ → ∃ C : ℝ, ∀ s : ℝ, s₁ ≤ s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C) :
    AutomorphicTensorProduct.Unit B := by
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  by_contra hne
  have hsum := BaseChangeAndInduction.UnitarityOfLifts.sum_y hG hE B w0 (hS w0 hw0) n0
  have hneg : ∃ i : B.toEnumFinset, yy i.1.1 < 0 := by
    by_contra hc
    push Not at hc
    apply hne
    intro π hπ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _))).1 hsum
      ⟨(π, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum B π hπ⟩ (Finset.mem_univ _)
    have hy : yy π = 0 := by
      rcases mul_eq_zero.1 hz with e | e
      · exact e
      · exact absurd (by exact_mod_cast e) π.2.ne'
    rw [f_eq π, hy, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary π
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : B.toEnumFinset => yy i.1.1) ⟨i0, Finset.mem_univ _⟩
  have hm : yy is.1.1 < 0 := lt_of_le_of_lt (hmin i0 (Finset.mem_univ _)) hi0
  have hy : ∀ i : B.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  set s0 : ℝ := 1 - 2 * yy is.1.1 with hs0
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w (hS w hw _ (mB i))).1
  have sD : ∀ j : B.toEnumFinset, RankinSelbergTheory.Sat (uu j.1.1).dual S (sa hG (NormalisedDualForm j.1.1)) := fun j w hw =>
    (sa_spec hG (NormalisedDualForm j.1.1) w (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE _ j.1.1.2 (unitaryNormalisation_unitary _) w (hS w hw _ (mB j))).1).1
  let a : B.toEnumFinset × B.toEnumFinset → ℂ := fun p => ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : B.toEnumFinset × B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1.1) (uu p.2.1.1).dual S _ _ p.1.1.1.2 p.2.1.1.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p.1) (sD p.2) ((s0 : ℂ) + a p)
  let Φ : ℂ → ℂ := fun z => ∏ p, F p (z + a p) / R p (z + a p)
  let N : ℕ := ∑ p : B.toEnumFinset × B.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p)
  have N1 : 1 ≤ N := by
    have e : (s0 : ℂ) + a (is, is) = ((1 : ℝ) : ℂ) := by
      simp only [a, hs0]; push_cast; ring
    have := Finset.single_le_sum (f := fun p : B.toEnumFinset × B.toEnumFinset => od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (is, is))
    simp only [e, BaseChangeAndInduction.UnitarityOfLifts.od_uu_dual_one_eq_one] at this
    exact this
  have a1 : ∀ p, 1 ≤ ((s0 : ℂ) + a p).re := fun p => by
    simp only [a, Complex.add_re, Complex.ofReal_re]
    linarith [hy p.1, hy p.2]
  have hs1 : 1 < s0 := by rw [hs0]; linarith
  obtain ⟨C, hC⟩ := bd ((1 + s0) / 2) (by linarith)
  have C0 : ∀ s : ℝ, s0 < s → s < s0 + 1 → ‖Φ s‖ ≤ C * (s - s0) := fun s h1 h2 => by
    have ha : ∀ p, 1 < ((s : ℂ) + a p).re := fun p => by
      have := a1 p
      simp only [Complex.add_re, Complex.ofReal_re] at this ⊢
      linarith
    have L := hasProd_prod (s := Finset.univ) fun p _ => H p _ (ha p)
    have E : (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) =
        fun v : {v // v ∉ S} => ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [Finset.prod_inv_distrib, BaseChangeAndInduction.UnitarityOfLifts.eval_eulerFactor_isobaric_conj hG hE B v.1 (hS v.1 v.2) s, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have e : (s : ℂ) + a (i, j) = s + yy i.1.1 + yy j.1.1 := by
        simp only [a]; push_cast; ring
      rw [e]
    have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) _ := L
    rw [E] at L'
    have bd := hC s (by linarith) _ L'
    have d0 : (0 : ℝ) < s - s0 := by linarith
    have d1 : ((s : ℂ) - s0) ≠ 0 := by exact_mod_cast d0.ne'
    have e : Φ s = (∏ p, F p (s + a p) / (((s : ℂ) + a p - ((s0 : ℂ) + a p)) ^ od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p) * R p (s + a p))) *
        ((s : ℂ) - s0) ^ N := by
      simp only [N, Φ]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have r0 := pR p _ (ha p)
      rw [add_sub_add_right_eq_sub]
      field_simp
    rw [e, norm_mul, norm_pow]
    have n1 : ‖(s : ℂ) - s0‖ = s - s0 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg d0.le]
    rw [n1]
    have C1 : 0 ≤ C := (norm_nonneg _).trans bd
    have p1 : (s - s0) ^ N ≤ s - s0 := by
      calc (s - s0) ^ N ≤ (s - s0) ^ 1 := pow_le_pow_of_le_one d0.le (by linarith) N1
        _ = s - s0 := pow_one _
    exact mul_le_mul bd p1 (by positivity) C1
  have cont : ContinuousAt Φ (s0 : ℂ) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    exact ContinuousAt.div ((dF p).continuous.comp (continuous_id.add continuous_const)).continuousAt
      ((dR p).continuous.comp (continuous_id.add continuous_const)).continuousAt (nR p)
  have z := zero_of_bd Φ s0 C cont C0
  exact (Finset.prod_ne_zero_iff.2 fun p _ => div_ne_zero (nF p (a1 p)) (nR p)) z
end CMBaseChange
end
end

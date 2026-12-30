import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.OuterIntegral
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem norm_sh {B : Places} (a : B.P → ℂ) (u : ℂ) (p : B.P) (hp : 1 ≤ nm p) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh, norm_mul]
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem J_cons {B : Base} (W : TowerWithFamilies B) (ξ : Ptc B) (l : List (Ptc B)) : W.J (ξ :: l) = W.chg ξ + W.J l := by
  simp [TowerWithFamilies.J]

theorem J_nil {B : Base} (W : TowerWithFamilies B) : W.J [] = 0 := by simp [TowerWithFamilies.J]

theorem configuration_data_bound_and_summable {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ (i : W.Fam) (y' x : ℝ) (cf : List (Ptc B)), 0 ≤ y' → y' ≤ c.y → y' < x →
      (∀ ξ ∈ cf, B.rank ξ.1 ≤ c.R ∧ ξ.2.re = y') →
      (∀ p, ‖W.J cf p‖ ≤ 2 * Kb * cf.length * (nm p : ℝ) ^ (-c.ϑ / 2)) ∧
      Summable (fun p => ‖sh (W.J cf) (x : ℂ) p‖ ^ 2) := by
  obtain ⟨Kb0, hb0, -⟩ := hW.a4.b41
  set Kb := max Kb0 0
  have hb : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ Kb * (nm p : ℝ) ^ (-c.ϑ) := fun π hπ p =>
    (hb0 π hπ p).trans (by gcongr; exact le_max_left _ _)
  have hnm : ∀ p : B.P, (2 : ℝ) ≤ nm p := fun p => by exact_mod_cast ((hM B.toPlaces hW.pl).1 p).2.2.2
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hoff : ∀ π p, ‖W.dat π p‖ ≤ ‖B.dat π p‖ := fun π p => by
    simp only [TowerWithFamilies.dat, off]; split_ifs <;> simp
  have hsumm := hW.a4.summ
  have hstar := hW.a4.star
  refine ⟨Kb, le_max_right _ _, fun i y' x cf hy0 hy hx hcf => ?_⟩
  have hyϑ : y' ≤ c.ϑ / 2 := by unfold Consts.y at hy; linarith
  have one : ∀ ξ : Ptc B, B.rank ξ.1 ≤ c.R → ξ.2.re = y' →
      (∀ p, ‖W.chg ξ p‖ ≤ 2 * Kb * (nm p : ℝ) ^ (-c.ϑ / 2)) ∧ Summable (fun p => ‖sh (W.chg ξ) (x : ℂ) p‖ ^ 2) := by
    intro ξ hr hre
    have hr' : B.rank (B.star ξ.1) ≤ c.R := by rw [(hstar ξ.1).2.1]; exact hr
    constructor
    · intro p
      have h1 : (1 : ℝ) ≤ nm p := by linarith [hnm p]
      simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      have h1' : 1 ≤ nm p := by have := hnm p; exact_mod_cast (by linarith : (1:ℝ) ≤ nm p)
      rw [norm_sh _ _ _ h1', norm_sh _ _ _ h1']
      simp only [neg_re, neg_neg, hre]
      have a1 : ‖W.dat (B.star ξ.1) p‖ * (nm p : ℝ) ^ y' ≤ Kb * (nm p : ℝ) ^ (-c.ϑ / 2) := by
        calc ‖W.dat (B.star ξ.1) p‖ * (nm p : ℝ) ^ y' ≤ Kb * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ y' := by
              gcongr; exact (hoff _ p).trans (hb _ hr' p)
          _ = Kb * (nm p : ℝ) ^ (-c.ϑ + y') := by rw [Real.rpow_add (by linarith)]; ring
          _ ≤ Kb * (nm p : ℝ) ^ (-c.ϑ / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (le_max_right _ _)
      have a2 : ‖W.dat ξ.1 p‖ * (nm p : ℝ) ^ (-y') ≤ Kb * (nm p : ℝ) ^ (-c.ϑ / 2) := by
        calc ‖W.dat ξ.1 p‖ * (nm p : ℝ) ^ (-y') ≤ Kb * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (-y') := by
              gcongr; exact (hoff _ p).trans (hb _ hr p)
          _ = Kb * (nm p : ℝ) ^ (-c.ϑ + -y') := by rw [Real.rpow_add (by linarith)]; ring
          _ ≤ Kb * (nm p : ℝ) ^ (-c.ϑ / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (le_max_right _ _)
      linarith
    · have s1 := hsumm (B.star ξ.1) hr' (x - y') (by linarith)
      have s2 := hsumm ξ.1 hr (x + y') (by linarith)
      refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((s1.add s2).mul_left 2)
      have h1 : 1 ≤ nm p := by have := hnm p; exact_mod_cast (by linarith : (1:ℝ) ≤ nm p)
      have e : sh (W.chg ξ) (x : ℂ) p = sh (W.hm ξ) (x : ℂ) p - sh (W.hp ξ) (x : ℂ) p := by
        simp only [sh, TowerWithFamilies.chg, Pi.sub_apply]; ring
      rw [e]
      have n1 : ‖sh (W.hm ξ) (x : ℂ) p‖ = ‖sh (W.dat (B.star ξ.1)) ((x - y' : ℝ) : ℂ) p‖ := by
        simp only [TowerWithFamilies.hm]
        rw [norm_sh _ _ _ h1, norm_sh _ _ _ h1, norm_sh _ _ _ h1, mul_assoc, ← Real.rpow_add (by
          have := hnm p; linarith)]
        congr 2; simp [hre]; ring
      have n2 : ‖sh (W.hp ξ) (x : ℂ) p‖ = ‖sh (W.dat ξ.1) ((x + y' : ℝ) : ℂ) p‖ := by
        simp only [TowerWithFamilies.hp]
        rw [norm_sh _ _ _ h1, norm_sh _ _ _ h1, norm_sh _ _ _ h1, mul_assoc, ← Real.rpow_add (by
          have := hnm p; linarith)]
        congr 2; simp [hre]
      have := norm_sub_le (sh (W.hm ξ) (x : ℂ) p) (sh (W.hp ξ) (x : ℂ) p)
      rw [n1, n2] at this
      have hsq : ‖sh (W.hm ξ) (x : ℂ) p - sh (W.hp ξ) (x : ℂ) p‖ ^ 2 ≤
          (‖sh (W.dat (B.star ξ.1)) ((x - y' : ℝ) : ℂ) p‖ + ‖sh (W.dat ξ.1) ((x + y' : ℝ) : ℂ) p‖) ^ 2 := by
        gcongr
      nlinarith [sq_nonneg (‖sh (W.dat (B.star ξ.1)) ((x - y' : ℝ) : ℂ) p‖ - ‖sh (W.dat ξ.1) ((x + y' : ℝ) : ℂ) p‖)]
  induction cf with
  | nil =>
    refine ⟨fun p => by simp [J_nil], ?_⟩
    simp [J_nil, sh]
  | cons ξ l ih =>
    have hξ := hcf ξ (List.mem_cons_self)
    obtain ⟨o1, o2⟩ := one ξ hξ.1 hξ.2
    obtain ⟨i1, i2⟩ := ih (fun η hη => hcf η (List.mem_cons_of_mem _ hη))
    refine ⟨fun p => ?_, ?_⟩
    · rw [J_cons, Pi.add_apply]
      refine (norm_add_le _ _).trans ?_
      have := o1 p; have := i1 p
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
    · have e : ∀ p, sh (W.J (ξ :: l)) (x : ℂ) p = sh (W.chg ξ) (x : ℂ) p + sh (W.J l) (x : ℂ) p := fun p => by
        rw [J_cons]; simp only [sh, Pi.add_apply]; ring
      refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((o2.add i2).mul_left 2)
      rw [e]
      have := norm_add_le (sh (W.chg ξ) (x : ℂ) p) (sh (W.J l) (x : ℂ) p)
      have hsq : ‖sh (W.chg ξ) (x : ℂ) p + sh (W.J l) (x : ℂ) p‖ ^ 2 ≤
          (‖sh (W.chg ξ) (x : ℂ) p‖ + ‖sh (W.J l) (x : ℂ) p‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖sh (W.chg ξ) (x : ℂ) p‖ - ‖sh (W.J l) (x : ℂ) p‖)]

end ArtinGaloisProofs.NonemptyConfigurationTerms

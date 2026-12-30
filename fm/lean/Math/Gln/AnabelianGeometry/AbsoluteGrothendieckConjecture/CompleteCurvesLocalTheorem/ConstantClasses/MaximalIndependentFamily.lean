import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Wedge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.All

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel Matrix
noncomputable section

theorem exists_maximal_linearIndependent_subfamily {A V : Type} [CommRing A] [IsDomain A] [AddCommGroup V] [Module A V] {n : ℕ} (u : Fin n → V) :
    ∃ (N : ℕ) (e : Fin N → Fin n), LinearIndependent A (fun j => u (e j)) ∧
      ∀ f : Fin n → A, ∃ (c : A) (g : Fin N → A), c ≠ 0 ∧ c • ∑ i, f i • u i = ∑ j, g j • u (e j) := by
  classical
  obtain ⟨s, h1, h2⟩ := exists_maximal_linearIndepOn A u
  let E := Fintype.equivFin s
  have hs : u '' s = Set.range fun j => u (E.symm j) := by
    ext v
    exact ⟨fun ⟨i, hi, e⟩ => ⟨E ⟨i, hi⟩, by simpa using e⟩, fun ⟨j, e⟩ => ⟨_, (E.symm j).2, e⟩⟩
  have h3 : ∀ i, ∃ a : A, a ≠ 0 ∧ a • u i ∈ Submodule.span A (u '' s) := fun i => by
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, hi, rfl⟩⟩
    · exact h2 i hi
  choose a ha hb using h3
  refine ⟨_, fun j => E.symm j, LinearIndependent.comp h1 E.symm E.symm.injective, fun f => ?_⟩
  have h4 : (∏ i, a i) • ∑ i, f i • u i ∈ Submodule.span A (u '' s) := by
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hb i))
  rw [hs, Submodule.mem_span_range_iff_exists_fun] at h4
  obtain ⟨g, hg⟩ := h4
  exact ⟨_, g, Finset.prod_ne_zero_iff.mpr fun i _ => ha i, hg.symm⟩

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PB p h)

theorem A_sum_and_sp_sum_le {n : ℕ} {ι : Type} (s : Finset ι) (u : ι → IteratedPowerSeries D.K) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i, D.A n ⊤ (u i) ∧ D.sp n (u i) ≤ C) : D.A n ⊤ (∑ i ∈ s, u i) ∧ D.sp n (∑ i ∈ s, u i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨D.lp_A_zero, (D.levelSpectralNorm_le_levelNorm D.lp_A_zero).trans (((D.componentNorm_eq_zero_iff D.lp_A_zero).2 rfl).trans_le hC)⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ⟨D.lp_A_add le_top (hu a).1 ih.1, (D.levelSpectralNorm_add_le_max (hu a).1 ih.1).trans (max_le (hu a).2 ih.2)⟩

theorem exists_cycle_combination_wedge_eq_zero_sp_le {n N : ℕ} {ι : Type} [Fintype ι] (cu : Fin R → IteratedPowerSeries D.K) (k : ι → Fin R → IteratedPowerSeries D.K)
    (w : Fin N → Fin R → IteratedPowerSeries D.K) (S : Finset (Fin N)) {C : ℝ} (hC : 0 ≤ C) (hcu : ∀ r, D.A n ⊤ (cu r))
    (hw : ∀ j r, D.A n ⊤ (w j r))
    (hk : ∀ i, ∃ f : Fin N → IteratedPowerSeries D.K, (∀ j, D.A n ⊤ (f j)) ∧
      wg cu ((PowerSeries.X : IteratedPowerSeries D.K) • k i - ∑ j, f j • w j) = 0 ∧ ∀ q, D.sp n (wg cu (∑ j ∈ S, f j • w j) q) ≤ C)
    (a : ι → IteratedPowerSeries D.K) (ha : ∀ i, D.A n ⊤ (a i) ∧ D.gn n (a i) ≤ 1) :
    ∃ f : Fin N → IteratedPowerSeries D.K, (∀ j, D.A n ⊤ (f j)) ∧
      wg cu ((PowerSeries.X : IteratedPowerSeries D.K) • (∑ i, a i • k i) - ∑ j, f j • w j) = 0 ∧
      ∀ q, D.sp n (wg cu (∑ j ∈ S, f j • w j) q) ≤ C := by
  choose f h1 h2 h3 using hk
  obtain ⟨A, hA⟩ := D.A_ring n (F' := ⊤) le_top
  have e : ∀ S : Finset (Fin N), ∑ j ∈ S, (∑ i, a i * f i j) • w j = ∑ i, a i • ∑ j ∈ S, f i j • w j := fun S => by
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  refine ⟨fun j => ∑ i, a i * f i j, fun j => (hA _).1 (sum_mem fun i _ =>
    mul_mem ((hA _).2 (ha i).1) ((hA _).2 (h1 i j))), ?_, fun q => ?_⟩
  · rw [e, Finset.smul_sum, ← Finset.sum_sub_distrib, wedge_sum_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_comm, ← smul_sub, wedge_smul_right, h2, smul_zero]
  · rw [e, wedge_sum_right, Finset.sum_apply]
    refine (A_sum_and_sp_sum_le D _ _ hC fun i => ?_).2
    have h4 : ∀ r, (∑ j ∈ S, f i j • w j) r ∈ A := fun r => by
      rw [Finset.sum_apply]
      exact sum_mem fun j _ => mul_mem ((hA _).2 (h1 i j)) ((hA _).2 (hw j r))
    have h5 : D.A n ⊤ (wg cu (∑ j ∈ S, f i j • w j) q) :=
      (hA _).1 (sub_mem (mul_mem (h4 _) ((hA _).2 (hcu _))) (mul_mem (h4 _) ((hA _).2 (hcu _))))
    rw [wedge_smul_right, Pi.smul_apply, smul_eq_mul]
    refine ⟨D.lp_A_mul le_top (ha i).1 h5, (D.levelSpectralNorm_mul_le (ha i).1 h5).trans ?_⟩
    exact (mul_le_mul ((D.levelSpectralNorm_le_levelNorm (ha i).1).trans (ha i).2) (h3 i q) (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2 zero_le_one).trans_eq
      (one_mul C)

theorem A_y (n : ℕ) {la : D.K} (hla : la ∈ D.F) : D.A n D.F (kC la * PowerSeries.C PowerSeries.X) := by
  have h : D.lpP n D.F (kC la * PowerSeries.C PowerSeries.X) :=
    D.lp_P_mul (D.levelComponent_planeConst hla) ⟨T2_C_X (D.r_pos n) (D.ρ_pos n), fun i j => by
      rw [planeCoeff_C, PowerSeries.coeff_X]
      split_ifs
      exacts [one_mem _, zero_mem _, zero_mem _]⟩
  exact D.A_T2 n h.1 h.2

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem act2_kC_mul_C_X [IsUltrametricDist K] (σ : K →+* K) (c : K) {la : K} (h : σ la = la) :
    coeffMapRescale σ c (kC la * PowerSeries.C PowerSeries.X) = kC la * PowerSeries.C PowerSeries.X := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_coeffMapRescale, doubleCoeff_const_mul, planeCoeff_C, PowerSeries.coeff_X]
  split_ifs <;> simp [*]

theorem ThP_add (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (μ : IteratedPowerSeries K) (v : Fin R → IteratedPowerSeries K) :
    ThP (T + Matrix.diagonal fun _ => μ) v = ThP T v + μ • v := by
  funext i
  simp only [ThP, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, add_assoc]

theorem dP_sum_smul {B ι : Type} (β γ : B → K) (δ : Fin R → B) (s : Finset ι) (a : ι → IteratedPowerSeries K) (v : ι → Fin R → IteratedPowerSeries K) :
    dP β γ δ (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i * dP β γ δ (v i) := by
  simp only [dP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem dP_add {B : Type} (β γ : B → K) (δ : Fin R → B) (μ : IteratedPowerSeries K) (u v : Fin R → IteratedPowerSeries K) :
    dP β γ δ (u + μ • v) = dP β γ δ u + μ * dP β γ δ v := by
  simp only [dP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dP_kos {B : Type} (β γ : B → K) (δ : Fin R → B) (r l : Fin R) :
    dP β γ δ ((ex (β (δ r)) (γ (δ r)) - 1) • (Pi.single l 1 : Fin R → IteratedPowerSeries K) -
      (ex (β (δ l)) (γ (δ l)) - 1) • (Pi.single r 1 : Fin R → IteratedPowerSeries K)) = 0 := by
  show _ ⬝ᵥ (fun r => ex (β (δ r)) (γ (δ r)) - 1) = 0
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct, smul_eq_mul,
    smul_eq_mul, mul_comm, sub_self]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses

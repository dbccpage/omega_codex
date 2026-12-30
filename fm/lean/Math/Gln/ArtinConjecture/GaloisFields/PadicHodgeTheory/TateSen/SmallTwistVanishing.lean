import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.OpenSubgroupDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.Closedness

set_option autoImplicit false

open PadicHodge hiding io
open Matrix Filter Topology
open PhiModuleTheory.T PhiModuleTheory.T.GaloisActionContinuity PhiModuleTheory.T.CyclotomicGenerator PhiModuleTheory.T.SenOperatorIntertwining PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.CharacterPowerDensity PhiModuleTheory.Y.TateTwistCocycles PhiModuleTheory.Y.TateTwistVanishing

namespace ArtinGaloisProofs.it1
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section tw
variable {U : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C c : ℝ} {R : ℂ_[p] → ℂ_[p]} {a : ℂ_[p]}

theorem sml_scal_sub_one (sa : ‖a - 1‖ ≤ c) : EntriesNormLe₃ c (scal a - 1) := by
  intro i j; rw [Subsingleton.elim i j]; simpa [scal] using sa

theorem twFix' (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC U m γ C R) (hC : 1 ≤ C) (hc : 0 ≤ c) (hcC : c * C < 1)
    (fa : Fxd σC (Hmm U m) a) (sa : ‖a - 1‖ ≤ c) (y : ℂ_[p]) (hy : Fxd σC (CyclotomicKernelSubgroup₃ U) y)
    (hz : Fxd σC (Hmm U m) (a * σC γ y - y)) : Fxd σC (Hmm U m) y := by
  have h := (twistPerturbation_holds p ℂ_[p] σC U m γ C c R 1 1 (scal a) 1 (isSemilinearAction_padicComplex p) hT hC
    hc hcC (fun _ _ => fa) (one_fix m) (sml_scal_sub_one sa) (small_one_sub_one _ hc)).1
    (scal y) (fun _ _ => hy) (fun i j => by rw [mat_eq]; exact hz) 0 0
  exact h

theorem twSol' (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC U m γ C R) (hC : 1 ≤ C) (hc : 0 ≤ c) (hcC : c * C < 1)
    (fa : Fxd σC (Hmm U m) a) (sa : ‖a - 1‖ ≤ c) (X : ℂ_[p]) (hX : Fxd σC (CyclotomicKernelSubgroup₃ U) X) (hR : R X = 0) :
    ∃ Y, Fxd σC (CyclotomicKernelSubgroup₃ U) Y ∧ a * σC γ Y - Y = X := by
  obtain ⟨Y, hY, e, -⟩ := (twistPerturbation_holds p ℂ_[p] σC U m γ C c R 1 1 (scal a) 1 (isSemilinearAction_padicComplex p) hT
    hC hc hcC (fun _ _ => fa) (one_fix m) (sml_scal_sub_one sa) (small_one_sub_one _ hc)).2
    (scal X) ‖X‖ (fun _ _ => ⟨hX, hR⟩) (fun _ _ => le_rfl)
  refine ⟨Y 0 0, (hY 0 0).1, ?_⟩
  have e1 := congrFun (congrFun e 0) 0
  change _ = X at e1
  have e2 : Y = scal (Y 0 0) := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  rw [e2, mat_eq] at e1
  exact e1

end tw

theorem inf_mem {V : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ V) : h ∈ V :=
  Hmm_le V 0 (PhiModuleTheory.T.CyclotomicGenerator.cyclotomicKernelSubgroup_le_level V 0 hh)

theorem cocycle_value_fixed {V : Subgroup (Γ p)} {χ w : Γ p → ℂ_[p]} (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ V, χ h = 1) (hw : Cyc V χ w)
    (h0 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w h = 0) : ∀ g ∈ V, Fxd σC (CyclotomicKernelSubgroup₃ V) (w g) := by
  intro g hg h hh
  have hc : g⁻¹ * h * g ∈ CyclotomicKernelSubgroup₃ V := PhiModuleTheory.T.CharacterPowerDensity.mem_cyclotomicKernelSubgroup_of_chi_eq_one (V.mul_mem (V.mul_mem (V.inv_mem hg) (inf_mem hh)) hg)
    (by rw [chi_mul, chi_mul, PhiModuleTheory.T.CharacterPowerDensity.chi_eq_one hh]; linear_combination PhiModuleTheory.T.CyclotomicGenerator.chi_inv_mul g)
  have e1 := hw h (inf_mem hh) g hg
  have e2 := hw g hg _ (inf_mem hc)
  rw [h0 h hh, hinf h hh, one_mul, zero_add] at e1
  rw [h0 _ hc, map_zero, mul_zero, add_zero, show g * (g⁻¹ * h * g) = h * g by group] at e2
  rw [← e1, e2]

theorem cocycle_comm {V : Subgroup (Γ p)} {χ w : Γ p → ℂ_[p]} (hw : Cyc V χ w) (h0 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w h = 0)
    {γ g : Γ p} (hγ : γ ∈ V) (hg : g ∈ V) :
    w γ + χ γ * σC γ (w g) = w g + χ g * σC g (w γ) := by
  have hh : γ⁻¹ * g⁻¹ * γ * g ∈ CyclotomicKernelSubgroup₃ V := PhiModuleTheory.T.CharacterPowerDensity.mem_cyclotomicKernelSubgroup_of_chi_eq_one
    (V.mul_mem (V.mul_mem (V.mul_mem (V.inv_mem hγ) (V.inv_mem hg)) hγ) hg) PhiModuleTheory.T.CyclotomicGenerator.chi_comm
  have e1 := hw γ hγ g hg
  have e2 := hw g hg γ hγ
  have e3 := hw (g * γ) (V.mul_mem hg hγ) _ (inf_mem hh)
  rw [h0 _ hh, map_zero, mul_zero, add_zero, show g * γ * (γ⁻¹ * g⁻¹ * γ * g) = γ * g by group] at e3
  rw [← e1, ← e2, e3]

theorem van {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p))) {χ : Γ p → ℂ_[p]} (hχ : IsFixedMultiplicativeTwist V χ)
    (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ V, χ h = 1) {A : ℝ} (hA : 0 < A) (hn : ∀ g ∈ V, ‖χ g - 1‖ = A * ‖chC g - 1‖)
    {w : Γ p → ℂ_[p]} (hw : Cyc V χ w) (hcont : ContinuousOn w (CyclotomicKernelSubgroup₃ V)) :
    ∃ b, ∀ g ∈ V, w g = cb χ b g := by
  obtain ⟨b0, hb0⟩ := PhiModuleTheory.T.additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC V w (isSemilinearAction_padicComplex p) hV hcont (fun g hg h hh => by
    rw [hw g (inf_mem hg) h (inf_mem hh), hinf g hg, one_mul])
  set w1 : Γ p → ℂ_[p] := fun g => w g - cb χ b0 g with hw1d
  have hw1 : Cyc V χ w1 := cocycle_sub_coboundary hχ hw b0
  have h1 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w1 h = 0 := fun h hh => by
    rw [hw1d]; simp only [cb, hb0 h hh, hinf h hh, one_mul, sub_self]
  obtain ⟨C, hC1, hTS⟩ := normalisedTracesExist_holds p
  obtain ⟨m₀, hm₀⟩ := hTS V hV
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  obtain ⟨N1, hN1⟩ := small (p := p) (inv_pos.2 (mul_pos hA hC0))
  obtain ⟨γ, R, hT⟩ := hm₀ (max m₀ N1) (le_max_left _ _)
  set m := max m₀ N1 with hm
  have hgen : ‖chC γ - 1‖ = (p : ℝ) ^ (-m : ℤ) := (norm_cyclotomicComplex_sub_one γ).trans hT.gen
  have hγV : γ ∈ V := Hmm_le V m hT.mem
  obtain ⟨a, ha⟩ : ∃ a, a = χ γ := ⟨_, rfl⟩
  have sa : ‖a - 1‖ = A * (p : ℝ) ^ (-m : ℤ) := by rw [ha, hn γ hγV, hgen]
  have hcC : A * (p : ℝ) ^ (-m : ℤ) * C < 1 := by
    calc _ = (p : ℝ) ^ (-m : ℤ) * (A * C) := by ring
      _ < (A * C)⁻¹ * (A * C) := mul_lt_mul_of_pos_right (hN1 m (le_max_right _ _)) (mul_pos hA hC0)
      _ = 1 := inv_mul_cancel₀ (mul_pos hA hC0).ne'
  have hc0 : 0 < A * (p : ℝ) ^ (-m : ℤ) :=
    mul_pos hA (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
  have ha1 : a ≠ 1 := fun e => by rw [e, sub_self, norm_zero] at sa; exact hc0.ne sa
  have fa : Fxd σC (Hmm V m) a := fun g hg => by rw [ha, hχ.fix g (Hmm_le V m hg) γ hγV]
  have hinf' : ∀ {x : ℂ_[p]}, Fxd σC (Hmm V m) x → Fxd σC (CyclotomicKernelSubgroup₃ V) x :=
    fun hx g hg => hx g (PhiModuleTheory.T.CyclotomicGenerator.cyclotomicKernelSubgroup_le_level V m hg)
  have hx : Fxd σC (CyclotomicKernelSubgroup₃ V) (w1 γ) := cocycle_value_fixed hinf hw1 h1 γ hγV
  have hRx : Fxd σC (Hmm V m) (R (w1 γ)) := hT.fix _ hx
  have hX : Fxd σC (CyclotomicKernelSubgroup₃ V) (w1 γ - R (w1 γ)) := fixed_padicComplex_sub hx (hinf' hRx)
  have hRX : R (w1 γ - R (w1 γ)) = 0 := by
    have hn' : Fxd σC (Hmm V m) (-R (w1 γ)) := fun g hg => by rw [map_neg, hRx g hg]
    rw [sub_eq_add_neg, hT.add _ _ hx (hinf' hn'), hT.id _ hn', add_neg_cancel]
  obtain ⟨Y, hY, hYe⟩ := twSol' hT hC1 hc0.le hcC fa sa.le _ hX hRX
  have hinv : Fxd σC (Hmm V m) ((a - 1)⁻¹ * R (w1 γ)) :=
    fixed_padicComplex_mul (fixed_inv_of_fixed (fixed_padicComplex_sub fa (fun g _ => map_one _))) hRx
  set b := Y + (a - 1)⁻¹ * R (w1 γ) with hbd
  have hb1 : Fxd σC (CyclotomicKernelSubgroup₃ V) b := fixed_padicComplex_add hY (hinf' hinv)
  have hcγ : cb χ b γ = w1 γ := by
    simp only [cb, ← ha, hbd, map_add, hinv γ hT.mem]
    have e : (a - 1) * (a - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 ha1)
    linear_combination hYe + R (w1 γ) * e
  set w2 : Γ p → ℂ_[p] := fun g => w1 g - cb χ b g with hw2d
  have hw2 : Cyc V χ w2 := cocycle_sub_coboundary hχ hw1 b
  have h2 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w2 h = 0 := fun h hh => by
    rw [hw2d]; simp only [cb, h1 h hh, hinf h hh, one_mul, hb1 h hh, sub_self]
  have hγ0 : w2 γ = 0 := by rw [hw2d]; simp only [hcγ, sub_self]
  refine ⟨b0 + b, fun g hg => ?_⟩
  have e2 := cocycle_comm hw2 h2 hγV hg
  rw [hγ0, zero_add, map_zero, mul_zero, add_zero, ← ha] at e2
  have hy := twFix' hT hC1 hc0.le hcC fa sa.le _ (cocycle_value_fixed hinf hw2 h2 g hg)
    (fun g' _ => by rw [e2, sub_self, map_zero])
  rw [hy γ hT.mem] at e2
  have e4 : (a - 1) * w2 g = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e4 with h | h
  · exact absurd (sub_eq_zero.1 h) ha1
  · rw [coboundary_add₃]
    rw [hw2d] at h
    simp only [hw1d] at h
    linear_combination h

end
end ArtinGaloisProofs.it1

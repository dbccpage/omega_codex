import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section U5Ug
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K) {s : ℂ_[l] → ℂ_[l]} {ρ : ℝ}

theorem exists_coeffwise_image (hct : IsNormContracting s) {u : K} (hu : ‖u‖ ≤ 1) :
    ∃ u' : K, C.co u' = fun jj i => s (C.co u jj i) := by
  refine ⟨C.of _, boundedLaurent_coeff_of₂ C.toLr _ ⟨1, fun jj i => (hct.2.1 _ ((boundedLaurent_norm_coeff_le _ u jj i).trans hu)).trans
    ((boundedLaurent_norm_coeff_le _ u jj i).trans hu)⟩ (fun jj => ?_)⟩
  refine squeeze_zero_norm (fun i => hct.2.1 _ ((boundedLaurent_norm_coeff_le _ u jj i).trans hu)) ?_
  simpa using (boundedLaurent_tendsto_coeff_atBot C.toLr u jj).norm

theorem norm_sub_one_le_max_of_coeff (hρ0 : 0 ≤ ρ) (hN : IsApproximateHom s ρ) (hct : IsNormContracting s) {z e : K} {δ : ℝ} (hz : ‖z‖ ≤ δ) (hδ1 : δ ≤ 1)
    (he : C.co e = fun jj i => s (C.co (1 + z) jj i)) : ‖e - 1‖ ≤ max ρ δ := by
  haveI : IsUltrametricDist ℂ_[l] := C.ul.1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hz
  refine boundedLaurent_norm_le_of_coeff C.toLr (le_max_of_le_left hρ0) fun jj i => ?_
  have hc : ‖C.co z jj i‖ ≤ δ := (boundedLaurent_norm_coeff_le _ z jj i).trans hz
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, he]
  simp only [map_add, Pi.add_apply]
  rw [boundedLaurent_coeff_one₂ C.toLr]
  split_ifs with hi
  · have h1 : ‖(1 : ℂ_[l])‖ ≤ 1 := by rw [norm_one]
    have e1 := (hN.2 1 (C.co z jj i) h1 (hc.trans hδ1)).2.1
    have : s (1 + C.co z jj i) - 1 = (s (1 + C.co z jj i) - s 1 - s (C.co z jj i)) + (s 1 - 1) + s (C.co z jj i) := by ring
    rw [this]
    exact ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (e1.trans (le_max_left _ _)) (hN.1.trans (le_max_left _ _)))
      (((hct.2.1 _ (hc.trans hδ1)).trans hc).trans (le_max_right _ _))
  · rw [zero_add, sub_zero]
    exact ((hct.2.1 _ (hc.trans hδ1)).trans hc).trans (le_max_right _ _)

theorem sum_toNat_smul_sub_sum_neg_toNat_smul {ι : Type} {A : Type} [AddCommGroup A] (F : Finset ι) (mm : ι → ℤ) (c : ι → A) :
    ∑ q ∈ F, (mm q).toNat • c q - ∑ q ∈ F, (-mm q).toNat • c q = ∑ q ∈ F, mm q • c q := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]

theorem map_sub_sum_cl_pt_mem_G_max (hN1 : N1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : IsApproximateHom s ρ) (hct : IsNormContracting s)
    (ψ : C.toCe.Z l →+ C.toCe.Z l) (hψ : C.LiftsCoefficientMap C s ρ ψ) (w : C.toCe.Z l) (n : ℕ) {ι : Type} (F : Finset ι)
    (mm : ι → ℤ) (j : ι → Fin (r + 1)) (t W : ι → ℂ_[l]) (ht : ∀ q ∈ F, ‖t q‖ < 1) (hW : ∀ q ∈ F, ‖W q‖ < 1)
    (hWt : ∀ q ∈ F, ‖W q - s (t q)‖ ≤ ρ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : C.toCe.at w n - ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (t q)) ∈ C.toCe.G δ) :
    C.toCe.at (ψ w) n - ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (W q)) ∈ C.toCe.G (max ρ δ) := by
  haveI : IsUltrametricDist K := C.toCe.um.1
  set pw : ι → K := fun q => C.pt (j q) (t q) with hpwd
  set pW : ι → K := fun q => C.pt (j q) (W q) with hpWd
  have hpw : ∀ q ∈ F, U1 (pw q) := fun q hq => principalUnit_pt C (j q) (ht q hq)
  have hpW : ∀ q ∈ F, U1 (pW q) := fun q hq => principalUnit_pt C (j q) (hW q hq)
  have hap : ∀ q ∈ F, IsCoeffLift C C s ρ (pw q) (pW q) := fun q hq =>
    approximateLift_discPoint (C := C) (C' := C) hN hρ0.le le_rfl (j q) (ht q hq).le (hWt q hq)
  have hfac : ∀ (e : ι → ℕ), ∀ q ∈ F, ‖pw q ^ e q‖ ≤ 1 ∧ IsCoeffLift C C s ρ (pw q ^ e q) (pW q ^ e q) := fun e q hq =>
    norm_le_one_and_isCoeffLift_pow C C hρ0 hρ1 hN (norm_le_one_of_oneUnit₂ C.toCe (hpw q hq)) (hap q hq) (e q)
  set Pp := ∏ q ∈ F, pw q ^ (mm q).toNat with hPp
  set Nn := ∏ q ∈ F, pw q ^ (-mm q).toNat with hNn
  set Pp' := ∏ q ∈ F, pW q ^ (mm q).toNat with hPp'
  set Nn' := ∏ q ∈ F, pW q ^ (-mm q).toNat with hNn'
  have hPpU : U1 Pp := oneUnit_prod C.toCe F _ fun q hq => oneUnit_pow₃ C.toCe (hpw q hq) _
  have hNnU : U1 Nn := oneUnit_prod C.toCe F _ fun q hq => oneUnit_pow₃ C.toCe (hpw q hq) _
  have hPp'U : U1 Pp' := oneUnit_prod C.toCe F _ fun q hq => oneUnit_pow₃ C.toCe (hpW q hq) _
  have hNn'U : U1 Nn' := oneUnit_prod C.toCe F _ fun q hq => oneUnit_pow₃ C.toCe (hpW q hq) _
  have hPpA := norm_le_one_and_isCoeffLift_prod C C hρ0 hρ1 hN F _ _ (hfac fun q => (mm q).toNat)
  have hNnA := norm_le_one_and_isCoeffLift_prod C C hρ0 hρ1 hN F _ _ (hfac fun q => (-mm q).toNat)
  have hcls : ∀ (p : ι → K), (∀ q ∈ F, U1 (p q)) → C.toCe.cl (∏ q ∈ F, p q ^ (mm q).toNat) - C.toCe.cl (∏ q ∈ F, p q ^ (-mm q).toNat)
      = ∑ q ∈ F, mm q • C.toCe.cl (p q) := by
    intro p hp
    rw [class_prod_eq_sum C.toCe hN1 F _ (fun q hq => oneUnit_pow₃ C.toCe (hp q hq) _),
      class_prod_eq_sum C.toCe hN1 F _ (fun q hq => oneUnit_pow₃ C.toCe (hp q hq) _), ← sum_toNat_smul_sub_sum_neg_toNat_smul F mm]
    congr 1 <;> refine Finset.sum_congr rfl fun q hq => class_pow_eq_smul C.toCe hN1 (principalUnit_isUnit C.toCe (hp q hq)) _
  have hsumw : ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (t q)) = C.toCe.cl Pp - C.toCe.cl Nn := (hcls pw hpw).symm
  have hsumW : ∑ q ∈ F, mm q • C.toCe.cl (C.pt (j q) (W q)) = C.toCe.cl Pp' - C.toCe.cl Nn' := (hcls pW hpW).symm
  rw [hsumw] at h
  rw [hsumW]
  obtain ⟨z, -, hz1, hzδ, hze⟩ := (((hN1 K C.toCe).2.2 δ hδ0).1 _).1 h
  have hzU : U1 (1 + z) := by show ‖1 + z - 1‖ < 1; rwa [add_sub_cancel_left]
  obtain ⟨v, hv1, hvN, -⟩ := (hN1 K C.toCe).1 Nn hNnU
  have hvU : U1 v := lt_of_le_of_lt hv1 hNnU
  set u := Pp * (1 + z) * v with hud
  have huU : U1 u := oneUnit_mul₃ C.toCe (oneUnit_mul₃ C.toCe hPpU hzU) hvU
  have hun : ∀ {x : K}, U1 x → IsUnit x := fun hx => principalUnit_isUnit C.toCe hx
  have hmul : ∀ {x y : K}, U1 x → U1 y → C.toCe.cl (x * y) = C.toCe.cl x + C.toCe.cl y := fun hx hy =>
    ((hN1 K C.toCe).2.1 _ _ (hun hx) (hun hy)).1
  have hcl1 : C.toCe.cl (1 : K) = 0 := class_eq_zero_of_mem_A_or_B hN1 C.toCe one_mem_one_units (Or.inl C.toCe.A.one_mem)
  have hclv : C.toCe.cl v = -C.toCe.cl Nn := by
    have := hmul hNnU hvU
    rw [hvN, hcl1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have limitVector_eventually : C.toCe.cl u = C.toCe.at w n := by
    rw [hud, hmul (oneUnit_mul₃ C.toCe hPpU hzU) hvU, hmul hPpU hzU, hclv, ← hze]; abel
  obtain ⟨u', hu'⟩ := exists_coeffwise_image C hct (norm_le_one_of_oneUnit₂ C.toCe huU)
  have hApu : IsCoeffLift C C s ρ u u' := fun jj i => by rw [hu', sub_self, norm_zero]; exact hρ0.le
  have hLf : C.toCe.at (ψ w) n - C.toCe.cl u' ∈ C.toCe.G ρ := hψ w n u u' huU limitVector_eventually.symm hApu
  obtain ⟨e', he'⟩ := exists_coeffwise_image C hct (norm_le_one_of_oneUnit₂ C.toCe hzU)
  have hApe : IsCoeffLift C C s ρ (1 + z) e' := fun jj i => by rw [he', sub_self, norm_zero]; exact hρ0.le
  have hM1 := isCoeffLift_mul C C hρ0 hρ1 hN (norm_le_one_of_oneUnit₂ C.toCe huU) hNnA.1 hApu hNnA.2
  have hM2 := isCoeffLift_mul C C hρ0 hρ1 hN hPpA.1 (norm_le_one_of_oneUnit₂ C.toCe hzU) hPpA.2 hApe
  have hprod : u * Nn = Pp * (1 + z) := by
    rw [hud, show Pp * (1 + z) * v * Nn = Pp * (1 + z) * (Nn * v) by ring, hvN, mul_one]
  rw [hprod] at hM1
  have hd : ‖u' * Nn' - Pp' * e'‖ ≤ ρ := norm_sub_le_of_approx_lift C C hρ0.le hM1 hM2
  have he1 : ‖e' - 1‖ ≤ max ρ δ := norm_sub_one_le_max_of_coeff C hρ0.le hN hct hzδ hδ1.le he'
  obtain ⟨v', hv'1, hPv', -⟩ := (hN1 K C.toCe).1 Pp' hPp'U
  have hv'U : U1 v' := lt_of_le_of_lt hv'1 hPp'U
  set X := u' * Nn' * v' with hXd
  have hX : X - 1 = (u' * Nn' - Pp' * e') * v' + (e' - 1) := by
    rw [hXd]; linear_combination e' * hPv'
  have hXn : ‖X - 1‖ ≤ max ρ δ := by
    rw [hX]
    refine ultrametric_norm_add_le₅ ?_ he1
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_oneUnit₂ C.toCe hv'U))).trans
      (hd.trans (le_max_left _ _))
  have hXU : U1 X := lt_of_le_of_lt hXn (max_lt hρ1 hδ1)
  have hXG : C.toCe.cl X ∈ C.toCe.G (max ρ δ) := AddSubgroup.subset_closure ⟨X, ⟨hXU, hXn⟩, rfl⟩
  have hu'un : IsUnit u' := by
    have : IsUnit (u' * (Nn' * v')) := by rw [← mul_assoc]; exact hun hXU
    exact isUnit_of_mul_isUnit_left this
  have hclX : C.toCe.cl X = C.toCe.cl u' + C.toCe.cl Nn' + C.toCe.cl v' := by
    rw [hXd, ((hN1 K C.toCe).2.1 _ _ (hu'un.mul (hun hNn'U)) (hun hv'U)).1, ((hN1 K C.toCe).2.1 _ _ hu'un (hun hNn'U)).1]
  have hclv' : C.toCe.cl v' = -C.toCe.cl Pp' := by
    have := hmul hPp'U hv'U
    rw [hPv', hcl1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have key : C.toCe.at (ψ w) n - (C.toCe.cl Pp' - C.toCe.cl Nn') = (C.toCe.at (ψ w) n - C.toCe.cl u') + C.toCe.cl X := by
    rw [hclX, hclv']; abel
  rw [key]
  exact add_mem (classFiltration_mono₂ C.toCe (le_max_left _ _) hLf) hXG

end U5Ug
end PadicSections.G.LocalCurveModels

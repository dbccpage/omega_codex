import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section PTdFG
variable {k F : Type} [Field k] [Field F] [Algebra k F]
theorem LSp_eq (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    {D D' : HDiv k F} (h : ∀ (s : F) (E : HDiv k F), s ≠ 0 → IsDivOf k F s E → (0 ≤ E + D ↔ 0 ≤ E + D')) : LSp D = LSp D' := by
  unfold LSp
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  by_cases hf : f = 0
  · subst hf
    constructor <;> intro _ V t _ <;> simp
  · obtain ⟨E, hE⟩ := hdiv f hf
    constructor
    · intro hL
      exact PadicSections.V.InL_of_le hE ((h f E hf hE).1 (PadicSections.V.le_of_InL hu hE hL))
    · intro hL
      exact PadicSections.V.InL_of_le hE ((h f E hf hE).2 (PadicSections.V.le_of_InL hu hE hL))
theorem deg_nsmul_divisor (D : HDiv k F) (n : ℕ) : HDiv.deg (n • D) = n * HDiv.deg D := by
  induction n with
  | zero => simp [HDiv.deg]
  | succ n ih => rw [succ_nsmul, deg_add_divisor, ih]; push_cast; ring
theorem deg_finset_sum_divisor₂ {ι : Type} (s : Finset ι) (D : ι → HDiv k F) : HDiv.deg (∑ i ∈ s, D i) = ∑ i ∈ s, HDiv.deg (D i) := by
  unfold HDiv.deg
  exact (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm
theorem deg_nonneg_of_effective₂ (h1 : ∀ V : HPlace k F, V.deg = 1) {P : HDiv k F} (hP : 0 ≤ P) : 0 ≤ HDiv.deg P := by
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => by
    show 0 ≤ P V * (V.deg : ℤ)
    rw [h1 V]; simpa using (Finsupp.le_def.1 hP) V
theorem eq_zero_of_effective_of_deg_eq_zero₂ (h1 : ∀ V : HPlace k F, V.deg = 1) {P : HDiv k F} (hP : 0 ≤ P) (h0 : HDiv.deg P = 0) : P = 0 := by
  unfold HDiv.deg Finsupp.sum at h0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => by
    show 0 ≤ P V * (V.deg : ℤ)
    rw [h1 V]; simpa using (Finsupp.le_def.1 hP) V)).1 h0
  ext V
  by_cases hV : V ∈ P.support
  · have := hz V hV
    change P V * (V.deg : ℤ) = 0 at this
    rw [h1 V] at this
    simpa using this
  · simpa using hV
theorem divisor_eq_of_effective_translates_iff [IsAlgClosed k] (hF : IsFunField k F) (D0' Δ Δ₁ : HDiv k F) (hD0 : 0 < HDiv.deg D0')
    (h : ∀ (s : F) (E : HDiv k F), s ≠ 0 → IsDivOf k F s E → ∀ n : ℕ, (0 ≤ E + Δ + n • D0' ↔ 0 ≤ E + Δ₁ + n • D0')) : Δ = Δ₁ := by
  obtain ⟨⟨g, hg⟩, hu, hdiv, -, -, h1, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨m, hm⟩ : ∃ m, m = Δ ⊓ Δ₁ := ⟨_, rfl⟩
  have key : ∀ D : HDiv k F, (D = Δ ∨ D = Δ₁) → D = m := by
    intro D hD
    have hmD : m ≤ D := by
      rcases hD with hD | hD
      · rw [hD, hm]; exact inf_le_left
      · rw [hD, hm]; exact inf_le_right
    have hiff : ∀ (s : F) (E : HDiv k F), s ≠ 0 → IsDivOf k F s E → ∀ n : ℕ, (0 ≤ E + m + n • D0' ↔ 0 ≤ E + D + n • D0') := by
      intro s E hs hE n
      have hh := h s E hs hE n
      constructor
      · intro h0
        refine Finsupp.le_def.2 fun V => ?_
        have a := (Finsupp.le_def.1 h0) V
        have c := (Finsupp.le_def.1 hmD) V
        simp only [Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at a ⊢
        linarith
      · intro h0
        have h0' : 0 ≤ E + Δ + n • D0' ∧ 0 ≤ E + Δ₁ + n • D0' := by
          rcases hD with hD | hD
          · rw [hD] at h0; exact ⟨h0, hh.1 h0⟩
          · rw [hD] at h0; exact ⟨hh.2 h0, h0⟩
        refine Finsupp.le_def.2 fun V => ?_
        have a := (Finsupp.le_def.1 h0'.1) V
        have b := (Finsupp.le_def.1 h0'.2) V
        simp only [Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at a b ⊢
        rw [hm, Finsupp.inf_apply]
        rcases le_total (Δ V) (Δ₁ V) with h2 | h2
        · rw [inf_of_le_left h2]; exact a
        · rw [inf_of_le_right h2]; exact b
    have hL : ∀ n : ℕ, LSp (m + n • D0') = LSp (D + n • D0') := fun n =>
      LSp_eq hu hdiv (fun s E hs hE => by rw [← add_assoc, ← add_assoc]; exact hiff s E hs hE n)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * (g : ℤ) - 1 ≤ HDiv.deg m + n * HDiv.deg D0' := by
      refine ⟨(2 * (g : ℤ) - 1 - HDiv.deg m).toNat, ?_⟩
      have e1 := Int.self_le_toNat (2 * (g : ℤ) - 1 - HDiv.deg m)
      have e2 : ((2 * (g : ℤ) - 1 - HDiv.deg m).toNat : ℤ) ≤ ((2 * (g : ℤ) - 1 - HDiv.deg m).toNat : ℤ) * HDiv.deg D0' :=
        le_mul_of_one_le_right (by positivity) (by omega)
      linarith
    have hDm : (0 : HDiv k F) ≤ D - m := Finsupp.le_def.2 fun V => by
      have c := (Finsupp.le_def.1 hmD) V
      simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
      linarith
    have hdd : HDiv.deg D = HDiv.deg m + HDiv.deg (D - m) := by
      rw [← deg_add_divisor]; congr 1; abel
    have hnn := deg_nonneg_of_effective₂ h1 hDm
    have r1 := PadicSections.K.riemann_roch_large_degree k F hF g hg (m + n • D0') (by rw [deg_add_divisor, deg_nsmul_divisor]; exact hn)
    have r2 := PadicSections.K.riemann_roch_large_degree k F hF g hg (D + n • D0') (by rw [deg_add_divisor, deg_nsmul_divisor]; linarith)
    rw [hL n] at r1
    rw [deg_add_divisor, deg_nsmul_divisor] at r1 r2
    have hdeq : HDiv.deg (D - m) = 0 := by linarith
    exact sub_eq_zero.1 (eq_zero_of_effective_of_deg_eq_zero₂ h1 hDm hdeq)
  exact (key Δ (Or.inl rfl)).trans (key Δ₁ (Or.inr rfl)).symm
end PTdFG
theorem discDivisorUnique_holds : DiscDivisorUnique := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d t u Δ Δ₁ hD hD₁
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨-, -, -, -, -, h1, -⟩ := PadicSections.V.CBaseT_base Ω F' M'.ff.1
  refine divisor_eq_of_effective_translates_iff M'.ff.1 (D0 X') Δ Δ₁ ?_ ?_
  · have hs : ∀ j, HDiv.deg (Finsupp.single (X'.Q j 0) (1 : ℤ)) = 1 := fun j => by
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp), h1]
      simp
    unfold D0
    rw [deg_finset_sum_divisor₂]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  · intro s E hs hE n
    exact ((hD s E ⟨hs, hE⟩).1 n).symm.trans ((hD₁ s E ⟨hs, hE⟩).1 n)
end PadicSections.G.LocalCurveModels.Q

import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.DigitNormBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3cC
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_term_le_of_norm_sum_wittLift_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O)
    (ht : sh t = ϖ) (e' : ℕ) (hl : ‖(ϖ : ℂ_[l])‖ ^ (e' + 1) = (l : ℝ)⁻¹) (om : WittVector l O →+* R)
    (hom : IsWittLiftOfTeichmuller D te om) (m : ℕ) :
    ∀ (x : Fin (e' + 1) → WittVector l O) (c : Fin (e' + 1) → k.1), (∀ j, ‖(c j : ℂ_[l])‖ = 1) →
    ‖∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * (D.al (c j) * om (x j))‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m →
    ∀ i : Fin (e' + 1), ‖D.al ϖ ^ (i : ℕ) * (D.al (c i) * om (x i))‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
  have := D.uf.2.2.2
  have memT : ∀ (c : k.1), ‖(c : ℂ_[l])‖ = 1 → ∀ x (j : ℕ), D.al ϖ ^ j * (D.al c * om x) ∈ D.A := by
    intro c hc x j
    exact D.A.mul_mem (D.A.pow_mem (HilbertFormsHodgeTate.PeriodRingUniformizer D).2 j) (D.A.mul_mem (D.cst c hc.le).1 (hom.1 x))
  have hϖ0 : ϖ ≠ 0 := D.uf.1.1
  set cl : k.1 := (l : k.1) / ϖ ^ (e' + 1) with hcl
  have hcl1 : ‖(cl : ℂ_[l])‖ = 1 := by
    have e1 : ((cl : k.1) : ℂ_[l]) = ((l : ℕ) : ℂ_[l]) / (ϖ : ℂ_[l]) ^ (e' + 1) := by simp [hcl]
    have e2 : ‖((l : ℕ) : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
      have e : ((l : ℕ) : ℂ_[l]) = (((l : ℕ) : ℚ_[l]) : ℂ_[l]) := by simp
      rw [e, PadicComplex.norm_extends]
      erw [PadicAlgCl.norm_extends, Padic.norm_p]
    rw [e1, norm_div, norm_pow, e2, hl]
    exact div_self (inv_ne_zero (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
  have hlR : (l : R) = D.al ϖ ^ (e' + 1) * D.al cl := by
    rw [← map_pow, ← map_mul, hcl, mul_div_cancel₀ _ (pow_ne_zero _ hϖ0)]; simp
  induction m with
  | zero =>
    intro x c hc _ i
    have h := HilbertFormsHodgeTate.periodRing_norm_coe_le_one D ⟨_, memT (c i) (hc i) (x i) i⟩
    simpa using h
  | succ m ih =>
    intro x c hc hS i
    obtain ⟨y, hy⟩ := witt_eq_teichmuller_digit_add_mul_prime D (x 0)
    set b := (x 0).coeff 0 with hb
    have hom0 : om (x 0) = (te b : R) + D.al ϖ ^ (e' + 1) * (D.al cl * om y) := by
      rw [hy, map_add, map_mul, map_natCast, hom.2.1, hlR]; ring
    set x' : Fin (e' + 1) → WittVector l O := Fin.snoc (α := fun _ => WittVector l O) (fun j : Fin e' => x j.succ) y with hx'
    set c' : Fin (e' + 1) → k.1 := Fin.snoc (α := fun _ => k.1) (fun j : Fin e' => c j.succ) (c 0 * cl) with hc'
    have hc'1 : ∀ j, ‖(c' j : ℂ_[l])‖ = 1 := by
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [hc', Fin.snoc_last]
        rw [IntermediateField.coe_mul, norm_mul, hc 0, hcl1, one_mul]
      · simp only [hc', Fin.snoc_castSucc]; exact hc j.succ
    set S' := ∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * (D.al (c' j) * om (x' j)) with hS'
    have hsplit : ∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * (D.al (c j) * om (x j)) = D.al (c 0) * (te b : R) + D.al ϖ * S' := by
      rw [Fin.sum_univ_succ, hS', Fin.sum_univ_castSucc]
      simp only [hx', hc', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero, pow_zero, one_mul]
      rw [hom0, map_mul, mul_add, mul_add (D.al ϖ), Finset.mul_sum]
      have hj : ∀ j : Fin e', D.al ϖ ^ ((j : ℕ) + 1) * (D.al (c j.succ) * om (x j.succ)) =
          D.al ϖ * (D.al ϖ ^ (j : ℕ) * (D.al (c j.succ) * om (x j.succ))) := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => hj j)]
      ring
    have hSA : S' ∈ D.A := D.A.sum_mem (fun j _ => memT (c' j) (hc'1 j) (x' j) j)
    have hallA : (∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * (D.al (c j) * om (x j))) ∈ D.A :=
      D.A.sum_mem (fun j _ => memT (c j) (hc j) (x j) j)
    obtain ⟨h1, h2⟩ := LtL_P3c_key D te θ hB t ht (c 0) (hc 0) b _ S' hallA hSA hsplit m hS
    have ih' := ih x' c' hc'1 h2
    refine Fin.cases ?_ (fun j => ?_) i
    · have e0 : D.al ϖ ^ ((0 : Fin (e' + 1)) : ℕ) * (D.al (c 0) * om (x 0)) = D.al (c 0) * (te b : R) +
          D.al ϖ * (D.al ϖ ^ ((Fin.last e' : Fin (e' + 1)) : ℕ) * (D.al (c' (Fin.last e')) * om (x' (Fin.last e')))) := by
        simp only [hx', hc', Fin.snoc_last, Fin.val_last, Fin.val_zero, pow_zero, one_mul]
        rw [hom0, map_mul]; ring
      rw [e0]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
      rw [HilbertFormsHodgeTate.norm_scalar_mul_periodRing D, pow_succ, mul_comm (‖(ϖ : ℂ_[l])‖ ^ m)]
      exact mul_le_mul_of_nonneg_left (ih' (Fin.last e')) (norm_nonneg _)
    · have e1 : D.al ϖ ^ ((j.succ : Fin (e' + 1)) : ℕ) * (D.al (c j.succ) * om (x j.succ)) =
          D.al ϖ * (D.al ϖ ^ ((Fin.castSucc j : Fin (e' + 1)) : ℕ) * (D.al (c' (Fin.castSucc j)) * om (x' (Fin.castSucc j)))) := by
        simp only [hx', hc', Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]; ring
      rw [e1, HilbertFormsHodgeTate.norm_scalar_mul_periodRing D, pow_succ, mul_comm (‖(ϖ : ℂ_[l])‖ ^ m)]
      exact mul_le_mul_of_nonneg_left (ih' _) (norm_nonneg _)

theorem wittLiftTranslatesOrthogonal_holds : WittLiftTranslatesOrthogonal := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB e he om hom x i
  have := D.uf.2.2.2
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hv := HilbertFormsHodgeTate.norm_uniformizer_pos_and_lt_one D
  obtain ⟨t0, ht0⟩ := HilbertFormsHodgeTate.sharp_surjective_of_bmaxPeriodRing D (ϖ : ℂ_[l])
  have htO : t0 ∈ O := (T.mem t0).2 (by rw [ht0]; exact hv.2.le)
  cases e with
  | zero => exact i.elim0
  | succ e' =>
    have key := norm_term_le_of_norm_sum_wittLift_le D te θ hB ⟨t0, htO⟩ ht0 e' he om hom
    have hfam : ∀ m, ‖∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * om (x j)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m →
        ‖D.al ϖ ^ (i : ℕ) * om (x i)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
      intro m hm
      have h := key m x (fun _ => 1) (fun _ => by simp) (by simpa using hm) i
      simpa using h
    have hSA : (∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * om (x j)) ∈ D.A :=
      D.A.sum_mem (fun j _ => D.A.mul_mem (D.A.pow_mem (HilbertFormsHodgeTate.PeriodRingUniformizer D).2 _) (hom.1 _))
    by_cases h0 : (∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * om (x j)) = 0
    · rw [h0, norm_zero]
      have hall : ∀ m, ‖D.al ϖ ^ (i : ℕ) * om (x i)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m :=
        fun m => hfam m (by rw [h0, norm_zero]; positivity)
      exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hv.2) hall
    · obtain ⟨n, hn⟩ := HilbertFormsHodgeTate.exists_norm_eq_norm_uniformizer_pow D ⟨_, hSA⟩ h0
      have hn' : ‖∑ j : Fin (e' + 1), D.al ϖ ^ (j : ℕ) * om (x j)‖ = ‖(ϖ : ℂ_[l])‖ ^ n := hn
      rw [hn']; exact hfam n hn'.le

end P3cC
end PadicSections.G.LocalCurveModels

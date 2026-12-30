import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.RemainderFamily
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def okE {B : Base} {h : ℕ} (e : B.P × ElementaryTermShape h × Fin 3) : Prop :=
  match e.2.1 with
  | .inl _ => e.2.2 ≠ 0
  | .inr (.inl _) => e.2.2 = 1
  | .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr (.inl _))) => e.2.2 ≠ 0
  | .inr (.inr (.inr (.inr _))) => True

section fr
variable {B : Base} {h : ℕ}

theorem fr_z_nonneg (e : B.P × ElementaryTermShape h × Fin 3) (hL : 0 ≤ Real.log (nm e.1)) (k : Fin h) : 0 ≤ (fr e).2.1 k := by
  obtain ⟨p, q, j⟩ := e
  simp only [fr]
  refine mul_nonneg ?_ hL
  rcases q with k' | _ | k' | _ | x <;> simp only [vc, Pi.zero_apply, Pi.add_apply, le_refl]
  · by_cases hk : k = k' <;> simp [Pi.single_apply, hk]
  · by_cases hk : k = k' <;> simp [Pi.single_apply, hk]
  · exact add_nonneg (by by_cases hk : k = x.1 <;> simp [Pi.single_apply, hk])
      (by by_cases hk : k = x.2 <;> simp [Pi.single_apply, hk])

theorem fr_a_nonneg (e : B.P × ElementaryTermShape h × Fin 3) (hL : 0 ≤ Real.log (nm e.1)) : 0 ≤ (fr e).2.2 := by
  simp only [fr]; exact mul_nonneg (Nat.cast_nonneg _) hL

theorem sum_vc (q : ElementaryTermShape h) : ∑ k, vc q k = match q with
    | .inl _ => 1 | .inr (.inl _) => 0 | .inr (.inr (.inl _)) => 1 | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr _))) => 2 := by
  rcases q with k | _ | k | _ | x <;> simp [vc, Finset.sum_add_distrib] <;> norm_num

theorem elementaryTerm_frequency_bounds (e : B.P × ElementaryTermShape h × Fin 3) (hL : 0 ≤ Real.log (nm e.1)) (he : okE e) :
    0 ≤ (fr e).1 + ∑ k, (fr e).2.1 k ∧ (fr e).1 + ∑ k, (fr e).2.1 k ≤ 2 * (fr e).2.2 ∧
      Real.log (nm e.1) ≤ ∑ k, (fr e).2.1 k + (fr e).2.2 ∧
      ((∃ k, Real.log (nm e.1) ≤ (fr e).2.1 k) ∨ Real.log (nm e.1) ≤ (fr e).2.2) := by
  obtain ⟨p, q, j⟩ := e
  have hs : ∑ k, (fr (p, q, j)).2.1 k = (∑ k, vc q k) * Real.log (nm p) := by
    simp only [fr, Finset.sum_mul]
  rw [hs, sum_vc]
  simp only [fr]
  set L := Real.log (nm p)
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rcases q with k | _ | k | _ | x
  · have hj1 : (1 : ℝ) ≤ (j : ℕ) := by
      have : (j : ℕ) ≠ 0 := fun h0 => he (Fin.ext h0)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    simp only [rm]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, Or.inl ⟨k, by simp [vc]⟩⟩
  · have hj1 : ((j : ℕ) : ℝ) = 1 := by
      have : j = 1 := he
      subst this; simp
    simp only [rm, hj1]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, Or.inr (by nlinarith)⟩
  · simp only [rm]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, Or.inl ⟨k, by simp [vc]⟩⟩
  · have hj1 : (1 : ℝ) ≤ (j : ℕ) := by
      have : (j : ℕ) ≠ 0 := fun h0 => he (Fin.ext h0)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    simp only [rm]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, Or.inr (by nlinarith)⟩
  · simp only [rm]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, Or.inl ⟨x.1, ?_⟩⟩
    have h2 : (0 : ℝ) ≤ (Pi.single x.2 (1 : ℝ) : Fin h → ℝ) x.1 := by
      by_cases hk : x.1 = x.2 <;> simp [Pi.single_apply, hk]
    simp only [vc, Pi.add_apply, Pi.single_eq_same]
    nlinarith
end fr


section survivor_permitted_and_log_norm_le
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (vdm : Bool)
  (j : ℤ) (e₂ e₄ : ℝ) (z : W.Pt i)

theorem cc_ne (s : ℝ) (e : B.P × ElementaryTermShape h × Fin 3) (hne : cc W c i ψ e₂ s z e ≠ 0) :
    ((nm e.1 : ℝ) ≤ s → okE e) ∧ (¬ (nm e.1 : ℝ) ≤ s → (∃ k, e.2.1 = Sum.inl k) ∧ e.2.2 = 0) := by
  obtain ⟨p, q, j⟩ := e
  constructor
  · intro hs
    rcases q with k | u' | k | u' | x <;> fin_cases j <;> simp_all [cc, ind, pc, okE, not_lt.2 hs]
  · intro hs
    rcases q with k | u' | k | u' | x <;> fin_cases j <;> simp_all [cc, ind, pc, lt_of_not_ge hs]

theorem Fq_fst_eq_sum (n : RemainderFamilyIndex B h) : (RemainderMemberFrequency W i vdm j e₄ n).1 = n.2.sum fun e m => (m : ℝ) * (fr e).1 := by
  simp [RemainderMemberFrequency, ArtinGaloisProofs.WeightFamilyTotal.ew, Finsupp.sum, Prod.fst_sum, nsmul_eq_mul]

theorem Fq_snd_fst_eq_neg_add_sum (n : RemainderFamilyIndex B h) (k : Fin h) : (RemainderMemberFrequency W i vdm j e₄ n).2.1 k =
    -((j : ℝ) + (ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k : ℝ)) + n.2.sum fun e m => (m : ℝ) * (fr e).2.1 k := by
  simp only [RemainderMemberFrequency, Prod.snd_add, Prod.fst_add, Pi.add_apply, Finsupp.sum, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply,
    ArtinGaloisProofs.WeightFamilyTotal.ew]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  simp

theorem Fq_snd_snd_eq_neg_log_add_sum (n : RemainderFamilyIndex B h) : (RemainderMemberFrequency W i vdm j e₄ n).2.2 =
    -(e₄ * Real.log (W.T i)) + n.2.sum fun e m => (m : ℝ) * (fr e).2.2 := by
  simp [RemainderMemberFrequency, ArtinGaloisProofs.WeightFamilyTotal.ew, Finsupp.sum, Prod.snd_sum, nsmul_eq_mul]

theorem single_le {E : Type} (μ : E →₀ ℕ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (e : E) (he : e ∈ μ.support) :
    x e ≤ μ.sum fun e' m => (m : ℝ) * x e' := by
  have h1 : (1 : ℝ) ≤ μ e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
  exact le_trans (le_mul_of_one_le_left (hx e) h1)
    (Finset.single_le_sum (f := fun e' => (μ e' : ℝ) * x e') (fun e' _ => mul_nonneg (Nat.cast_nonneg _) (hx e')) he)

theorem cc_ne_zero_of_truncatedMemberCoefficient_ne_zero (s : ℝ) (n : RemainderFamilyIndex B h) (hn : truncatedMemberCoefficient W c i ψ vdm e₂ z s n ≠ 0) :
    ∀ e ∈ n.2.support, cc W c i ψ e₂ s z e ≠ 0 := by
  intro e he h0
  apply hn
  simp only [truncatedMemberCoefficient, exponentialMultiplicityTerm, gm, Finsupp.prod]
  rw [Finset.prod_eq_zero he (by rw [h0]; exact zero_pow (Finsupp.mem_support_iff.1 he))]
  simp

theorem survivor_permitted_and_log_norm_le (hL : ∀ p : B.P, 0 ≤ Real.log (nm p)) {H s : ℝ} (n : RemainderFamilyIndex B h) (hn : truncatedMemberCoefficient W c i ψ vdm e₂ z s n ≠ 0)
    (hm : ∀ k, (RemainderMemberFrequency W i vdm j e₄ n).2.1 k ≤ H) (ha : (RemainderMemberFrequency W i vdm j e₄ n).2.2 < 1)
    (hsb : H + j + h < Real.log s) (hs0 : 0 < s) :
    ∀ e ∈ n.2.support, (nm e.1 : ℝ) ≤ s ∧ okE e ∧
      Real.log (nm e.1) ≤ max (H + j + h) (1 + e₄ * Real.log (W.T i)) := by
  intro e he
  have hcc := cc_ne_zero_of_truncatedMemberCoefficient_ne_zero W c i ψ vdm e₂ z s n hn e he
  obtain ⟨h1, h2⟩ := cc_ne W c i ψ e₂ z s e hcc
  have hz : ∀ k, (fr e).2.1 k ≤ H + j + h := fun k => by
    have h3 := single_le n.2 (fun e => (fr e).2.1 k) (fun e => fr_z_nonneg e (hL _) k) e he
    have hk := hm k
    rw [Fq_snd_fst_eq_neg_add_sum] at hk
    have hes : (ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k : ℝ) ≤ h := by exact_mod_cast ArtinGaloisProofs.WeightFamilyTotal.es_le_card vdm n.1 k
    linarith
  have ha' : (fr e).2.2 ≤ 1 + e₄ * Real.log (W.T i) := by
    have h3 := single_le n.2 (fun e => (fr e).2.2) (fun e => fr_a_nonneg e (hL _)) e he
    rw [Fq_snd_snd_eq_neg_log_add_sum] at ha
    linarith
  by_cases hs : (nm e.1 : ℝ) ≤ s
  · refine ⟨hs, h1 hs, ?_⟩
    rcases (elementaryTerm_frequency_bounds e (hL _) (h1 hs)).2.2.2 with ⟨k, hk⟩ | hk
    · exact le_max_of_le_left (hk.trans (hz k))
    · exact le_max_of_le_right (hk.trans ha')
  · exfalso
    obtain ⟨⟨k, hk⟩, -⟩ := h2 hs
    have hfr : (fr e).2.1 k = Real.log (nm e.1) := by
      obtain ⟨p, q, i'⟩ := e
      simp only at hk
      subst hk
      simp [fr, vc]
    have hlog : Real.log s < Real.log (nm e.1) := Real.log_lt_log hs0 (lt_of_not_ge hs)
    linarith [hz k]
end survivor_permitted_and_log_norm_le

end ArtinGaloisProofs.WeightFactorizationAssembly

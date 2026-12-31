import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Series
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Topology Nil ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {U ι J : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  {ω : Curvature p U} {F G : U → ℂ}

theorem fewPatterns_of_curvature_zero {S : Type} [NormedAddCommGroup S] [NormedSpace ℚ_[p] S]
    {H : S × U × U → ℂ} (hH : IsNilsequence (0 : Curvature p _) H) : FewPatterns H := by
  refine .of_approx fun ε hε => (isNilsequence_zero_iff.1 hH ε hε).imp fun g => And.imp_left fun hg => ?_
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ξ, rfl⟩ := hg
    obtain ⟨C, hC⟩ := (isNilsequence_character ξ).bounded
    simpa [character, ← AddChar.map_add_eq_mul, ← map_add] using!
      (FewPatterns.of_bounded (fun s x => character ξ (s, x, 0)) fun _ _ => hC _).1.mul
        (FewPatterns.of_bounded (fun _ y => character ξ (0, 0, y)) fun _ _ => hC _).2
  | zero => exact .const 0
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact (FewPatterns.const c).mul h

theorem fewPatterns_mul_conj [Fintype J] (hF : IsNilsequence ω F) (hG : IsNilsequence ω G) (i j : J) :
    FewPatterns fun z : (J → U) × U × U => F (z.1 i + z.2.1 + z.2.2) * conj (G (z.1 j + z.2.1 + z.2.2)) := by
  obtain rfl | h0 := eq_or_ne F 0
  · simpa using FewPatterns.const 0
  obtain ⟨n, α, hα, h1⟩ := hF.exists_partition h0
  let Z := (J → U) × U × U
  let Good (η : Curvature p Z) : Prop := ∀ H, IsNilsequence η H → FewPatterns H
  have step (φ : Z →ₗ[ℚ_[p]] U) (hφ : ∀ a : U → ℂ, Nil.Bounded a → FewPatterns fun z => a (φ z)) (η) :
      Good (η + pull φ ω) ↔ Good η := by
    refine ⟨fun h H hH => ?_, fun h H hH => ?_⟩
    · simpa only [mul_assoc, ← Finset.mul_sum, h1, mul_one] using FewPatterns.sum (s := .univ)
        fun r _ => (h _ (hH.mul ((hα r).comp φ))).mul (hφ _ (hα r).star.bounded)
    · rw [← add_neg_cancel_right η (pull φ ω)] at h
      simpa only [mul_assoc, mul_comm (conj _), ← Finset.mul_sum, h1, mul_one] using
        FewPatterns.sum (s := .univ)
          fun r _ => (h _ (hH.mul ((hα r).comp φ).star)).mul (hφ _ (hα r).bounded)
  let s (j : J) : Z →ₗ[ℚ_[p]] U := .proj j ∘ₗ .fst _ _ _
  let x : Z →ₗ[ℚ_[p]] U := .fst _ _ _ ∘ₗ .snd _ _ _
  let y : Z →ₗ[ℚ_[p]] U := .snd _ _ _ ∘ₗ .snd _ _ _
  have key (j : J) (η) : Good (η + pull (s j + x + y) ω) ↔ Good (η + cross x y ω + cross y x ω) := by
    rw [← step (s j) fun a ⟨_, h⟩ =>
        (FewPatterns.of_bounded (fun (s : J → U) _ => a (s j)) fun _ _ => h _).1,
      iff_comm,
      ← step (s j + x) fun a ⟨_, h⟩ =>
        (FewPatterns.of_bounded (fun (s : J → U) x => a (s j + x)) fun _ _ => h _).1,
      ← step (s j + y) fun a ⟨_, h⟩ =>
        (FewPatterns.of_bounded (fun (s : J → U) x => a (s j + x)) fun _ _ => h _).2]
    refine iff_of_eq (congrArg Good ?_)
    simp only [pull, cross_add_left, cross_add_right]
    abel
  have : Good (pull (s i + x + y) ω + -pull (s j + x + y) ω) := by
    rw [add_comm, key i, ← key j, neg_add_cancel]
    exact fun _ => fewPatterns_of_curvature_zero
  exact this _ ((hF.comp (s i + x + y)).mul (hG.comp (s j + x + y)).star)

def arrayVector (g : ι → U → ℂ) (j : ι → J) (z : (J → U) × U × U) (l : ι) : ℂ :=
  g l (z.1 (j l) + z.2.1 + z.2.2)

theorem exists_isPatternSeries [Fintype J] {Ω : Type} {η : Ω → Curvature p U} {G : Ω → ι → U → ℂ}
    (hG : ∀ ω l, IsNilsequence (η ω) (G ω l)) {c : Ω → ℝ} {C : ℝ} (h0 : ∀ ω, 0 ≤ c ω) (hC : HasSum c C)
    (hc : ∀ ω l y, ‖G ω l y‖ ≤ c ω) {g : ι → U → ℂ} (hg : ∀ l y, HasSum (G · l y) (g l y)) (j : ι → J) :
    ∃ u, IsPatternSeries (arrayVector g j) c C u := by
  refine ⟨fun ω => arrayVector (fun l y => (c ω : ℂ)⁻¹ * G ω l y) j, h0, hC, fun ω z l => ?_,
    fun z l => (hg l _).congr_fun fun ω => ?_,
    fun ω l l' => fewPatterns_mul_conj ((hG ω l).const_mul _) ((hG ω l').const_mul _) _ _⟩
  · rw [arrayVector, norm_mul, norm_inv, Complex.norm_of_nonneg (h0 ω)]
    exact inv_mul_le_one_of_le₀ (hc _ _ _) (h0 ω)
  · by_cases h : c ω = 0
    · simp [h, norm_le_zero_iff.1 ((hc ω l _).trans h.le)]
    · simp [arrayVector, h]

theorem hasMean_zero_of_nilsequence {Γ : Type} [AddCommGroup Γ] (T : (U → ℂ) → Γ → ℂ) {D : Γ → ℂ}
    (hD : Nil.Bounded D)
    (hadd : ∀ {F G}, IsNil p F → IsNil p G → ∀ z, T (fun y => F y + G y) z = T F z + T G z)
    (hT : ∀ {F ε}, (∀ y, ‖F y‖ ≤ ε) → ∀ z, ‖T F z‖ ≤ ε + ε)
    (h : ∀ (ω : Curvature p U) F, IsNilsequence ω F → HasMean (fun z => T F z * D z) 0) (hF : IsNil p F) :
    HasMean (fun z => T F z * D z) 0 := by
  intro ε hε
  obtain ⟨C, hC⟩ := hD
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (2 * C + 1)
  obtain ⟨K, ⟨s, G, hG, hK⟩, hFK⟩ := hF δ hδ
  obtain ⟨hK, hm⟩ : IsNil p K ∧ HasMean (fun z => T K z * D z) 0 := by
    rw [funext hK, ← Finset.sum_fn]
    exact Finset.sum_induction G (fun K => IsNil p K ∧ HasMean (fun z => T K z * D z) 0)
      (fun _ _ a b => ⟨a.1.add b.1, by simpa [Pi.add_def, hadd a.1 b.1, add_mul] using a.2.add b.2⟩)
      ⟨(isNilsequence_zero 0).isNil, h 0 _ (isNilsequence_zero 0)⟩ fun ω _ => ⟨(hG ω).isNil, h ω _ (hG ω)⟩
  have e (z) : T F z = T (fun y => F y - K y) z + T K z := by
    simpa [← sub_eq_add_neg] using hadd (hF.add (hK.map continuous_neg)) hK z
  refine (hm δ hδ).imp fun A hA y => ?_
  simp only [Sample.avg, sub_zero, e, add_mul, Finset.expect_add_distrib] at hA ⊢
  exact (norm_add_le_of_le ((RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty
    fun _ _ => norm_mul_le_of_le (hT hFK _) (hC _))) (hA y)).trans (by linarith)

variable (p) in
def IsCrossed (D : U × U → ℂ) : Prop :=
  ∀ α β, IsNil p α → IsNil p β → HasMean (fun z => α z.1 * (β z.2 * D z)) 0

theorem isNil_sub_component (hF : IsNil p F) (ω : Curvature p U) :
    IsNil p fun y => F y - component ω F y :=
  hF.add ((isNilsequence_component ω F).isNil.map continuous_neg)

theorem hasMean_zero_of_cross {ω₁ ω₂ : Curvature p U} {α β : U → ℂ} (hα : IsNilsequence ω₁ α)
    (hβ : IsNilsequence ω₂ β) (hF : IsNilsequence ω F) (hω : ω ≠ 0) :
    HasMean (fun z : U × U => α z.1 * β z.2 * F (z.1 + z.2)) 0 := by
  have := (((hα.comp (.fst ℚ_[p] U U)).mul (hβ.comp (.snd ℚ_[p] U U))).mul
    (hF.comp (.fst ℚ_[p] U U + .snd ℚ_[p] U U))).hasMean_zero fun h => hω <| by
      have := congrArg (cross (.inl ℚ_[p] U U) (.inr ℚ_[p] U U)) h
      rw [map_add, map_add, map_zero] at this
      simpa only [Nil.cross_cross, LinearMap.add_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
        LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, add_zero, zero_add, cross_id, cross_zero_left,
        cross_zero_right] using this
  exact this

theorem isCrossed_sub_component (hF : IsNil p F) (hG : IsNilsequence ω G) :
    IsCrossed p fun z => (F (z.1 + z.2) - component ω F (z.1 + z.2)) * conj (G (z.1 + z.2)) := by
  intro α β hα hβ
  have hle {F : U → ℂ} {ε : ℝ} (h : ∀ y, ‖F y‖ ≤ ε) (y : U) : ‖F y‖ ≤ ε + ε := by
    linarith [h y, norm_nonneg (F y)]
  obtain ⟨_, bD⟩ := ((isNil_sub_component hF ω).mul hG.star.isNil).bounded
  obtain ⟨_, bG⟩ := hG.star.bounded
  obtain ⟨_, bβ⟩ := hβ.bounded
  refine hasMean_zero_of_nilsequence (p := p) (fun α (z : U × U) => α z.1) ?_ (fun _ _ _ => rfl)
    (fun h _ => hle h _) (fun ω₁ α hα => ?_) hα
  · exact ⟨_, fun z => norm_mul_le_of_le (bβ z.2) (bD (z.1 + z.2))⟩
  obtain ⟨_, bα⟩ := hα.bounded
  conv => arg 1; ext; rw [mul_left_comm]
  refine hasMean_zero_of_nilsequence (p := p) (fun β (z : U × U) => β z.2) ?_ (fun _ _ _ => rfl)
    (fun h _ => hle h _) (fun ω₂ β hβ => ?_) hβ
  · exact ⟨_, fun z => norm_mul_le_of_le (bα z.1) (bD (z.1 + z.2))⟩
  obtain ⟨_, bβ⟩ := hβ.bounded
  conv => arg 1; ext; rw [← mul_assoc, mul_left_comm]
  refine hasMean_zero_of_nilsequence (p := p)
    (fun F (z : U × U) => F (z.1 + z.2) - component ω F (z.1 + z.2)) ?_
    (fun a b z => by rw [component_add a.isAlmostNil b.isAlmostNil]; ring)
    (fun h _ => norm_sub_le_of_le (h _) (norm_component_le h _ _)) (fun η F hF => ?_) hF
  · exact ⟨_, fun z => norm_mul_le_of_le (norm_mul_le_of_le (bβ z.2) (bα z.1)) (bG (z.1 + z.2))⟩
  obtain rfl | hη := eq_or_ne ω η
  · simpa [hF.component_self] using hasMean_const (Γ := U × U) (0 : ℂ)
  simp only [hF.component_of_ne hη, Pi.zero_apply, sub_zero]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    hasMean_zero_of_cross hα hβ (hF.mul hG.star) (add_neg_eq_zero.not.2 hη.symm)

variable (p) in
inductive IsSplit : (U × U → ℂ) → Prop
  | fst {α} : IsNil p α → IsSplit fun z => α z.1
  | snd {β} : IsNil p β → IsSplit fun z => β z.2
  | add {c d} : IsSplit c → IsSplit d → IsSplit fun z => c z + d z
  | mul {c d} : IsSplit c → IsSplit d → IsSplit fun z => c z * d z

namespace IsSplit
variable {c D : U × U → ℂ}

theorem const (a : ℂ) : IsSplit p fun _ : U × U => a := .fst (isNilsequence_const a).isNil

theorem isNil (hc : IsSplit p c) : IsNil p c := by
  induction hc with
  | fst h => exact h.comp (.fst ℚ_[p] U U)
  | snd h => exact h.comp (.snd ℚ_[p] U U)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'

theorem star (hc : IsSplit p c) : IsSplit p fun z => conj (c z) := by
  induction hc with
  | fst h => exact .fst (h.map continuous_star)
  | snd h => exact .snd (h.map continuous_star)
  | add _ _ h h' => simpa using h.add h'
  | mul _ _ h h' => simpa using h.mul h'

theorem eval₂ {R : Type} [CommRing R] (f : R →+* ℂ) {v : ι → U × U → ℂ} (hv : ∀ i, IsSplit p (v i))
    (P : MvPolynomial ι R) : IsSplit p fun z => P.eval₂ f (v · z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const (f a)
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (hv i)

theorem isCrossed_mul (hc : IsSplit p c) (hD : IsCrossed p D) : IsCrossed p fun z => c z * D z := by
  induction hc generalizing D with
  | fst h => exact fun α β hα hβ => by convert hD _ β (hα.mul h) hβ using 2; ring
  | snd h => exact fun α β hα hβ => by convert hD α _ hα (hβ.mul h) using 2; ring
  | add _ _ h h' => exact fun α β hα hβ => by convert (h hD α β hα hβ).add (h' hD α β hα hβ) using 2 <;> ring
  | mul _ _ h h' => simpa only [mul_assoc] using h (h' hD)

end IsSplit

theorem isNil_finsetSum {s : Finset ι} {F : ι → U → ℂ} (h : ∀ i ∈ s, IsNil p (F i)) :
    IsNil p fun y => ∑ i ∈ s, F i y :=
  Finset.sum_fn s F ▸ Finset.sum_induction F (IsNil p) (fun _ _ => IsNil.add) (isNilsequence_zero 0).isNil h

theorem sum_mul_component_eq_zero [Fintype ι] {c : ι → U × U → ℂ} (hc : ∀ l, IsSplit p (c l))
    {g : ι → U → ℂ} (hg : ∀ l, IsNil p (g l)) (h : ∀ z, ∑ l, c l z * g l (z.1 + z.2) = 0)
    (ω : Curvature p U) (z : U × U) : ∑ l, c l z * component ω (g l) (z.1 + z.2) = 0 := by
  let D (z : U × U) := ∑ l, c l z * component ω (g l) (z.1 + z.2)
  have hD : IsNil p D := isNil_finsetSum fun l _ => (hc l).isNil.mul
    ((isNilsequence_component ω (g l)).isNil.comp (.fst ℚ_[p] U U + .snd ℚ_[p] U U))
  have hN : IsNil p fun z => D z * conj (D z) := hD.mul (hD.map continuous_star)
  have hm : HasMean (fun z => D z * conj (D z)) 0 := by
    have h1 (l l' : ι) := ((hc l).mul (hc l').star).isCrossed_mul
      (isCrossed_sub_component (hg l) (isNilsequence_component ω (g l'))) (fun _ => -1) (fun _ => 1)
      (isNilsequence_const _).isNil (isNilsequence_const _).isNil
    have h2 (l : ι) := HasMean.sum (s := .univ) fun l' _ => h1 l l'
    have h3 := HasMean.sum (s := .univ) fun l _ => h2 l
    simp only [Finset.sum_const_zero] at h3
    refine (congrArg (HasMean · 0) (funext fun z => ?_)).mpr h3
    rw [show D z * conj (D z) = (D z - ∑ l, c l z * g l (z.1 + z.2)) * conj (D z) by rw [h, sub_zero]]
    simp only [D, ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlim := hN.bounded.tendsto_conull_iff.2 <| by
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using hm.map Complex.reCLM
  have := (hN.nilPart_eq (F := fun z => D z * conj (D z)) (by simp)).symm.trans
    ((isNilsequence_zero (0 : Curvature p _)).isNil.nilPart_eq (by simpa using hlim))
  simpa using congrFun this z

end MainClauses.AnabelianReciprocity.Forms.Theta

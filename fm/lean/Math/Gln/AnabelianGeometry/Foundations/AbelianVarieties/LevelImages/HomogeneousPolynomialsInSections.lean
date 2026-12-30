import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.PointSeparation

noncomputable section

open Classical

namespace PadicSections.G.EigenspaceMonomials

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ThetaTransformationLaws

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

def PowerEigenvalueSections (T : ThetaVarietyData K Ω) (ν : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) (L : IntermediateField K Ω)
    (c : ℕ) : Set (T.M → Ω) :=
  {F | F ∈ T.Sec L (c * ν) (c • (ν • β)) ∧
    ∀ w ∈ W, ∀ a : Ω, T.Tr ν w f = a • f → T.Tr (c * ν) w F = a ^ c • F}

theorem eigenSections_eq_degree_sq (ν : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) (L : IntermediateField K Ω) (e : ℕ) :
    EigenSectionsOfSquareLevel T ν W β f L e = PowerEigenvalueSections T ν W β f L (e ^ 2) := by
  ext F; simp only [ZarhinThetaJacobians.EigenSectionsOfSquareLevel, PowerEigenvalueSections, Set.mem_ofPred_eq, mul_smul]

theorem mul_mem_eigenSections_degree_add (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) (hA : T.IsFixedOverSubfield L (ν • β)) {c₁ c₂ : ℕ} (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂)
    {F₁ F₂ : T.M → Ω} (hF₁ : F₁ ∈ PowerEigenvalueSections T ν W β f L c₁) (hF₂ : F₂ ∈ PowerEigenvalueSections T ν W β f L c₂) :
    F₁ * F₂ ∈ PowerEigenvalueSections T ν W β f L (c₁ + c₂) := by
  have l1 : 2 ≤ c₁ * ν := le_trans hν (Nat.le_mul_of_pos_left ν h1)
  have l2 : 2 ≤ c₂ * ν := le_trans hν (Nat.le_mul_of_pos_left ν h2)
  refine ⟨?_, fun w hw a ha => ?_⟩
  · rw [add_mul, add_nsmul]
    exact (hS0a p K k Ω hp hU h T hT L hL).2.1 _ _ _ _ _ _ l1 l2 (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hA _)
      (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hA _) hF₁.1 hF₂.1
  · have hwT : ν • w ∈ T.Λ := ((hMi.1 w).1 hw).1
    have m1 : (c₁ * ν) • w ∈ T.Λ := by rw [mul_smul]; exact T.Λ.nsmul_mem hwT _
    have m2 : (c₂ * ν) • w ∈ T.Λ := by rw [mul_smul]; exact T.Λ.nsmul_mem hwT _
    have e1 := congrFun (hF₁.2 w hw a ha)
    have e2 := congrFun (hF₂.2 w hw a ha)
    funext X
    have x1 := e1 X
    have x2 := e2 X
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at x1 x2 ⊢
    rw [add_mul, add_smul, chi_add_left T m1 m2, pow_add]
    rw [div_eq_iff (chi_ne_zero T _ _)] at x1 x2
    rw [x1, x2]
    have := chi_ne_zero T ((c₁ * ν) • w) X
    have := chi_ne_zero T ((c₂ * ν) • w) X
    field_simp

theorem mono_mem (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) (hA : T.IsFixedOverSubfield L (ν • β)) {c₀ : ℕ} (h0 : 1 ≤ c₀)
    {ι : Type} (φ : ι → T.M → Ω) (hφ : ∀ i, φ i ∈ PowerEigenvalueSections T ν W β f L c₀) :
    ∀ (D : ℕ) (s : ι →₀ ℕ), s.degree = D + 1 →
      (fun X => MvPolynomial.aeval (fun i => φ i X) (MvPolynomial.monomial s (1 : L))) ∈
        PowerEigenvalueSections T ν W β f L (c₀ * (D + 1)) := by
  intro D
  induction D with
  | zero =>
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs0
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]; simp at hi; omega
    have hsplit : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hd : (s - Finsupp.single i 1).degree = 0 := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hs] at this
      omega
    rw [Finsupp.degree_eq_zero_iff] at hd
    have e : s = Finsupp.single i 1 := by rw [hsplit, hd, zero_add]
    subst e
    have : (fun X => MvPolynomial.aeval (fun i => φ i X) (MvPolynomial.monomial (Finsupp.single i 1) (1 : L))) = φ i := by
      funext X; simp [MvPolynomial.aeval_monomial, Finsupp.prod_single_index]
    rw [this, zero_add, mul_one]; exact hφ i
  | succ D ih =>
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs0
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]; simp at hi; omega
    have hsplit : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hd : (s - Finsupp.single i 1).degree = D + 1 := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hs] at this
      omega
    have key := ih _ hd
    have e1 : (fun X => MvPolynomial.aeval (fun i => φ i X) (MvPolynomial.monomial s (1 : L))) =
        (fun X => MvPolynomial.aeval (fun i => φ i X) (MvPolynomial.monomial (s - Finsupp.single i 1) (1 : L))) * φ i := by
      funext X
      conv_lhs => rw [hsplit]
      rw [← mul_one (1 : L), ← MvPolynomial.monomial_mul, map_mul]
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_single_index]
    rw [e1, show c₀ * (D + 1 + 1) = c₀ * (D + 1) + c₀ by ring]
    exact mul_mem_eigenSections_degree_add hS0a hp hU hT hL hMi hν hA (by nlinarith) h0 key (hφ i)

theorem hom_mem (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) (hA : T.IsFixedOverSubfield L (ν • β)) {c₀ : ℕ} (h0 : 1 ≤ c₀)
    {ι : Type} (φ : ι → T.M → Ω) (hφ : ∀ i, φ i ∈ PowerEigenvalueSections T ν W β f L c₀) (D : ℕ)
    (G : MvPolynomial ι L) (hG : G.IsHomogeneous (D + 1)) :
    (fun X => MvPolynomial.aeval (fun i => φ i X) G) ∈
      Submodule.span L (PowerEigenvalueSections T ν W β f L (c₀ * (D + 1))) := by
  have e : (fun X => MvPolynomial.aeval (fun i => φ i X) G) =
      ∑ s ∈ G.support, G.coeff s • fun X => MvPolynomial.aeval (fun i => φ i X) (MvPolynomial.monomial s (1 : L)) := by
    funext X
    conv_lhs => rw [G.as_sum]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : s.degree = D + 1 := by
    have := hG (MvPolynomial.mem_support_iff.1 hs)
    rw [Finsupp.degree_eq_weight_one]; exact this
  exact mono_mem hS0a hp hU hT hL hMi hν hA h0 φ hφ D s hd

end PadicSections.G.EigenspaceMonomials

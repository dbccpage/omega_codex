import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.FromSinglePoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusBasePointsAndChords : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ (j : Fin (0 + 1)) (w : ℂ_[l]), w ≠ 0 → ‖w‖ < 1 →
  ∃ (p₀ p₁ p₀' p₁' : Pt E.la.1) (x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]), HasAffineCoordinates₂ p₀ x₀ y₀ ∧ HasAffineCoordinates₂ p₁ x₁ y₁ ∧ HasAffineCoordinates₂ p₀' x₀' y₀' ∧ HasAffineCoordinates₂ p₁' x₁' y₁' ∧
    IsAwayFromConstantTerms S x' e x₀ ∧ IsAwayFromConstantTerms S x' e x₀' ∧ ‖y₀‖ = 1 ∧ ‖y₀'‖ = 1 ∧ ‖x₁ - x₀‖ < 1 ∧ ‖y₁ - y₀‖ < 1 ∧ ‖x₁' - x₀'‖ < 1 ∧ ‖y₁' - y₀'‖ < 1 ∧
    p₁ - p₀ - E.γ (E.C.toCe.cl (E.C.pt j w)) ∈ NearOriginSubgroup E.la.1 ρ ∧ p₁' - p₀' - E.γ (E.C.toCe.cl (E.C.pt j (w ^ l ^ (2 * f)))) ∈ NearOriginSubgroup E.la.1 ρ ∧
    ‖x₀' - x₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₀' - y₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖x₁' - x₁ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₁' - y₁ ^ l ^ (2 * f)‖ ≤ ρ

def ChordUnitPowerTransport : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ (x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]), IsAwayFromConstantTerms S x' e x₀ → IsAwayFromConstantTerms S x' e x₀' → ‖y₀‖ = 1 → ‖y₀'‖ = 1 →
    ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → ‖x₁' - x₀'‖ < 1 → ‖y₁' - y₀'‖ < 1 →
    ‖x₀' - x₀ ^ l ^ (2 * f)‖ ≤ ρ → ‖y₀' - y₀ ^ l ^ (2 * f)‖ ≤ ρ → ‖x₁' - x₁ ^ l ^ (2 * f)‖ ≤ ρ → ‖y₁' - y₁ ^ l ^ (2 * f)‖ ≤ ρ →
    U1 (ep S x' y' x₀ y₀ x₁ y₁) ∧ U1 (ep S x' y' x₀' y₀' x₁' y₁') ∧
      HasPowerCoefficients S.C (l ^ (2 * f)) ρ (ep S x' y' x₀ y₀ x₁ y₁) (ep S x' y' x₀' y₀' x₁' y₁')

theorem nearOriginSubgroup_mono₂ {S : Type} [NormedField S] (a : S) {δ δ' : ℝ} (h : δ ≤ δ') : NearOriginSubgroup a δ ≤ NearOriginSubgroup a δ' :=
  AddSubgroup.closure_mono fun _ hp x y hc => ⟨(hp x y hc).1, (hp x y hc).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

theorem laurent_discPoint_zero {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) : L.pt j 0 = 1 := by
  unfold Lr.pt
  have hc := laurent_coeff_of L _ (exists_laurent_coeff_eq_single L j 0)
  have h0 : ‖L.of (Pi.single j (Pi.single (-1 : ℤ) (0 : S)))‖ ≤ 0 :=
    (L.nr _ 0 le_rfl).2 fun j' i => by rw [hc]; exact (norm_single_single_neg_one_le₂ j j' 0 i).trans (by simp)
  rw [norm_le_zero_iff.1 h0, sub_zero]

theorem hasPowerCoefficients_inv {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) {a a' b b' : K} (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : HasPowerCoefficients C (l ^ m) δ a a') : HasPowerCoefficients C (l ^ m) δ b b' := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hl
  have hq : 0 < l ^ m := pow_pos (Fact.out : l.Prime).pos _
  have bd : ∀ x : K, ‖x‖ ≤ 1 → ∀ j i, ‖C.co x j i‖ ≤ 1 := fun x hx => (C.nr x 1 zero_le_one).1 hx
  obtain ⟨b'', hb''⟩ : ∃ x, C.co x = fun j i => C.co b j i ^ l ^ m := by
    refine (C.rg _).2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bd b hb j i)
    · have := ((C.rg (C.co b)).1 ⟨_, rfl⟩).2 j
      simpa [zero_pow hq.ne'] using this.pow (l ^ m)
  have hT0 : HasPowerCoefficients C (l ^ m) δ b b'' := fun j i => by rw [hb'']; simp [hδ0]
  have hn'' : ‖b''‖ ≤ 1 := (C.nr _ 1 zero_le_one).2 fun j i => by
    rw [hb'', norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bd b hb j i)
  have hab1 : ‖a' * b'' - 1‖ ≤ δ := by
    have hT := hasPowerCoefficients_mul C m hl ha hb ha' h hT0
    rw [hab] at hT
    refine (C.nr _ δ hδ0).2 fun j i => ?_
    have e1 := hT j i
    rw [laurent_coeff_one₃] at e1
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_one₃]
    split_ifs at e1 ⊢ <;> simpa [zero_pow hq.ne'] using e1
  have hdiff : ‖b'' - b'‖ ≤ δ := by
    have hba : b' * a' = 1 := by rw [mul_comm]; exact hab'
    have e : b'' - b' = b' * (a' * b'' - 1) := by
      calc b'' - b' = (b' * a') * b'' - b' := by rw [hba, one_mul]
        _ = _ := by ring
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb').trans hab1)
  intro j i
  have h5 := (C.nr _ δ hδ0).1 (by rw [norm_sub_rev]; exact hdiff) j i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hb''] at h5
  exact h5

theorem singlePointCoefficientPower_of_chords (hN1 : N1) (hF2p : FrobeniusBasePointsAndChords) (hF2t : ChordUnitPowerTransport) : SinglePointCoefficientPower := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh δ' hδ' φ h1 h3
  have hp : l.Prime := Fact.out
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hGa := E.ok.2.2.2.2.2.2
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hclG : ∀ w : E.K, U1 w → E.C.toCe.cl w ∈ E.C.toCe.G 1 := fun w hw =>
    AddSubgroup.subset_closure ⟨w, ⟨hw, (show ‖w - 1‖ < 1 from hw).le⟩, rfl⟩
  have hφ0 : φ 0 ∈ S.C.toCe.G δ' := by
    have h := (h1 0 (zero_mem _)).2.2 0 (zero_mem _)
    rw [add_zero, sub_self, zero_sub, neg_mem_iff] at h
    exact h
  have hγ0 : E.γ 0 = 0 := by
    have h := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    have h2 : E.γ 0 + 0 = E.γ 0 + E.γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hGm : ∀ g, g ∈ S.C.toCe.G δ' → g ∈ S.C.toCe.G (max δ' ρ) := fun g hg => ringClassFiltration_mono S.C.toCe (le_max_left δ' ρ) hg
  refine ⟨max δ' ρ, max_lt hδ' hρ1, le_max_left _ _, le_max_right _ _, fun j w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hq0 : (0 : ℂ_[l]) ^ l ^ (2 * f) = 0 := zero_pow (pow_pos hp.pos _).ne'
    refine ⟨1, 1, show ‖(1 : S.K) - 1‖ < 1 by simp, show ‖(1 : S.K) - 1‖ < 1 by simp, ?_, ?_,
      hasPowerCoefficients_one S.C (pow_pos hp.pos _).ne' ((norm_nonneg _).trans (hlρ.trans (le_max_right _ _)))⟩
    · rw [laurent_discPoint_zero, ringClass_one hN1, ringClass_one hN1, hγ0, sub_zero]; exact hGm _ hφ0
    · rw [hq0, laurent_discPoint_zero, ringClass_one hN1, ringClass_one hN1, hγ0, sub_zero]; exact hGm _ hφ0
  obtain ⟨p₀, p₁, p₀', p₁', x₀, y₀, x₁, y₁, x₀', y₀', x₁', y₁', hC0, hC1, hC0', hC1', hO, hO', hy0, hy0', hx1, hy1, hx1', hy1',
    hd, hd', a1, a2, a3, a4⟩ := hF2p l f r k ρ R Ω κ P b a ε E S x' y' e hSh j w hw0 hw
  obtain ⟨hep, hep', hT⟩ := hF2t l f r k ρ R Ω κ P b a ε E S x' y' e hSh x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' hO hO' hy0 hy0' hx1 hy1
    hx1' hy1' a1 a2 a3 a4
  have hc := h3 p₀ p₁ x₀ y₀ x₁ y₁ hC0 hC1 hO hy0 hx1 hy1
  have hc' := h3 p₀' p₁' x₀' y₀' x₁' y₁' hC0' hC1' hO' hy0' hx1' hy1'
  obtain ⟨v, hv1, hv, -⟩ := (hN1 _ S.C.toCe).1 _ hep
  obtain ⟨v', hv1', hv', -⟩ := (hN1 _ S.C.toCe).1 _ hep'
  have hvU : U1 v := lt_of_le_of_lt hv1 hep
  have hvU' : U1 v' := lt_of_le_of_lt hv1' hep'
  have hclv : ∀ A B : S.K, U1 A → U1 B → A * B = 1 → S.C.toCe.cl B = -S.C.toCe.cl A := fun A B hA hB hAB => by
    have h := ((hN1 _ S.C.toCe).2.1 _ _ (isUnit_of_principalUnit₃ hN1 S.C.toCe hA) (isUnit_of_principalUnit₃ hN1 S.C.toCe hB)).1
    rw [hAB, ringClass_one hN1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have key : ∀ (q₀ q₁ : Pt E.la.1) (Q : E.C.toCe.Q) (A B : S.K), Q ∈ E.C.toCe.G 1 → q₁ - q₀ - E.γ Q ∈ NearOriginSubgroup E.la.1 ρ →
      φ (q₁ - q₀) + S.C.toCe.cl A ∈ S.C.toCe.G δ' → S.C.toCe.cl B = -S.C.toCe.cl A →
      φ (E.γ Q) - S.C.toCe.cl B ∈ S.C.toCe.G (max δ' ρ) := by
    intro q₀ q₁ Q A B hQ hdd hcc hB
    have hP : E.γ Q ∈ NearOriginSubgroup E.la.1 1 := hEbd 1 zero_le_one Q hQ
    have hd1 : q₁ - q₀ - E.γ Q ∈ NearOriginSubgroup E.la.1 1 := nearOriginSubgroup_mono₂ _ hρ1.le hdd
    have hadd := (h1 _ hP).2.2 _ hd1
    have hφd := (h1 _ hd1).2.1 hdd
    have e : E.γ Q + (q₁ - q₀ - E.γ Q) = q₁ - q₀ := by abel
    rw [e] at hadd
    rw [hB, sub_neg_eq_add]
    have h4 := sub_mem (sub_mem hcc hadd) hφd
    apply hGm
    convert h4 using 1
    abel
  have hpt : U1 (E.C.pt j w) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr j w) hw
  have hpt' : U1 (E.C.pt j (w ^ l ^ (2 * f))) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr j _)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (pow_pos hp.pos _).ne')
  have hTv := hasPowerCoefficients_inv S.C (2 * f) hlρ (norm_le_one_of_u1 S.C.toCe hep) (norm_le_one_of_u1 S.C.toCe hep') (norm_le_one_of_u1 S.C.toCe hvU)
    (norm_le_one_of_u1 S.C.toCe hvU') hv hv' hT
  exact ⟨v, v', hvU, hvU', key p₀ p₁ _ _ v (hclG _ hpt) hd hc (hclv _ _ hep hvU hv),
    key p₀' p₁' _ _ v' (hclG _ hpt') hd' hc' (hclv _ _ hep' hvU' hv'), fun j i => (hTv j i).trans (le_max_right _ _)⟩

end PadicSections.G.LocalCurveModels

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.SectionZeroInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Stabilizer
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.MatrixLemmas

noncomputable section

open Classical

namespace PadicSections.G.MatrixVanishingStatements

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix PadicSections.G.SectionZeroInvariance PadicSections.G.TrivialSpecialisation PadicSections.G.TranslationStabiliser PadicSections.G.TorsionMatrixExistence

def HomVanishOfMatrixCombination : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (q : ℕ) (E : Fin q → IntermediateField k Ω) (z : Fin q → T.M), PointsGenerateAfterReduction k T E z →
  ∀ (r : ℕ) (c : Fin (r + 1) → ℤ_[l]), LinearIndependent ℤ c →
  ∀ (b : Fin (r + 1) → ThetaQuotientGroup T →+ ThetaQuotientGroup T) (M : Fin (r + 1) → Matrix n n ℚ_[l]),
    (∀ j, b j ∈ Hom k T T ∧ Mx ι₀ ι₀ (b j) (M j)) → ∑ j, (c j : ℚ_[l]) • M j = 0 → ∀ j, b j = 0

def NonzeroMatrixIntegralRow : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] (μ : Matrix n n ℚ_[l]) (w : n → ℚ_[l]), μ ≠ 0 →
    (∃ j : ℕ, ∀ i, ‖(l : ℚ_[l]) ^ j * w i‖ ≤ 1) → ∃ t : n → ℤ_[l], t ≠ 0 ∧
      ∀ v : n → ℚ_[l], (∀ i, ‖(μ *ᵥ v - w) i‖ ≤ 1) → ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖ ≤ 1

theorem gdn_of_homVanish_nonzeroMatrixIntegralRow (hE : HomVanishOfMatrixCombination) (hF : NonzeroMatrixIntegralRow) (hBo : TorsionCosetCoverProperty) (hAn : AnnihilatorProperty) (hNo : JacobianGaloisConjunction) (hTlE : ExistsTorsionBasisWithWeilPairing) (hMx1 : TorsionMapsHaveIntegralMatrices) : Gdn := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h' T' hT' hK l _ ζ n _ ι₀ Ψ hl hZt hTl q E z hGc q' E' z' hGc'
    r ι pr hPw c hc
  intro m hm f hf hf0
  obtain ⟨⟨ι₀', Ψ', hTl'⟩, -⟩ := hTlE p K k Ω hp hU h' h' T' T' hT' hT' l ζ hl hZt
  set W : Set (ThetaQuotientGroup T') := {y | f (Quotient.out y) = 0} with hW
  have hfx0 : T'.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hWc : IsZeroSetOfSections k T' W := ⟨{f}, fun g hg => ⟨m, 0, hm, hfx0, by rw [Set.mem_singleton_iff.mp hg]; exact hf⟩,
    by ext y; simp only [hW, Set.mem_singleton_iff, forall_eq]; exact Iff.rfl⟩
  have hWne : W ≠ Set.univ := by
    intro hu
    apply hf0; funext X
    have : cl T' X ∈ W := by rw [hu]; trivial
    exact (section_out_cl_eq_zero_iff (k := k) hp hT' hm hf X).1 this
  obtain ⟨NC, t, x, hx, hcov⟩ := hBo p K k Ω hp hU h' T' hT' hK l ζ _ ι₀' Ψ' hl hZt hTl' q' E' z' hGc' W hWc hWne
  have hS : ∀ i, IsZeroSetOfSections k T' ((stabiliserAddSubgroup (Lc k T' (x i)) : AddSubgroup (ThetaQuotientGroup T')) : Set (ThetaQuotientGroup T')) ∧
      stabiliserAddSubgroup (Lc k T' (x i)) ≠ ⊤ := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [stabiliserAddSubgroup_coe]
      exact hNo.2.2.2.2.1 p K k Ω hp hU h' T' hT' _ (hNo.2.1 p K k Ω hp hU h' T' hT' (x i))
    · intro htop
      apply hx i
      refine eq_univ_of_stabilizer_eq_univ (W := Lc k T' (x i)) ⟨_, trivialSpecialisation₂, ov_trivialSpecialisation _, rfl⟩ ?_
      rw [← stabiliserAddSubgroup_coe, htop]; rfl
  choose a ha ha0 hkill using fun i => hAn p K k Ω hp hU h' T' hT' hK l ζ _ ι₀' Ψ' hl hZt hTl' q' E' z' hGc'
    (stabiliserAddSubgroup (Lc k T' (x i))) (hS i).1 (hS i).2
  have hιH : ∀ j, ι j ∈ Hom k T T' := fun j => (hPw.1 j).1
  have hprH : ∀ j, pr j ∈ Hom k T' T := fun j => (hPw.1 j).2.1
  have hblk : ∀ i, ∃ kk jj, (pr kk).comp ((a i).comp (ι jj)) ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    apply ha0 i
    refine AddMonoidHom.ext fun y => ?_
    rw [AddMonoidHom.zero_apply]
    conv_lhs => rw [← hPw.2.2 y]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [← hPw.2.2 (a i (ι j (pr j y)))]
    apply Finset.sum_eq_zero
    intro kk _
    have e := congrArg (fun g => g (pr j y)) (hcon kk j)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at e
    rw [e, map_zero]
  choose kk jj hkj using hblk
  have hMx : ∀ b : ThetaQuotientGroup T →+ ThetaQuotientGroup T, ∃ Mb, Mx ι₀ ι₀ b Mb := fun b => exists_padic_matrix_of_addMonoidHom hMx1 ι₀ ι₀ hTl.1 hTl.1 hTl.2.1 b
  choose MM hMM using fun i j => hMx ((pr (kk i)).comp ((a i).comp (ι j)))
  set μ : Fin NC → Matrix n n ℚ_[l] := fun i => ∑ j, (c j : ℚ_[l]) • MM i j with hμdef
  have hμ : ∀ i, μ i ≠ 0 := by
    intro i h0
    apply hkj i
    exact hE p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hZt hTl q E z hGc r c hc _ (MM i)
      (fun j => ⟨hcomp (hcomp (hιH j) (ha i)) (hprH (kk i)), hMM i j⟩) h0 (jj i)
  have hrep : ∀ i, ∃ y₀, y₀ ∈ ι₀'.range ∧ ((∃ y ∈ W, y ∈ ι₀'.range ∧ y - t i ∈ Sbw (Lc k T' (x i))) →
      y₀ ∈ W ∧ y₀ - t i ∈ Sbw (Lc k T' (x i))) := by
    intro i
    by_cases hh : ∃ y ∈ W, y ∈ ι₀'.range ∧ y - t i ∈ Sbw (Lc k T' (x i))
    · obtain ⟨y, hy1, hy2, hy3⟩ := hh
      exact ⟨y, hy2, fun _ => ⟨hy1, hy3⟩⟩
    · exact ⟨0, zero_mem _, fun h0 => absurd h0 hh⟩
  choose rep hrep using hrep
  have hw : ∀ i, ∃ wv : n → ℚ_[l], ι₀ wv = pr (kk i) (a i (rep i)) := fun i =>
    tors_map ι₀' ι₀ hTl'.2.1 hTl.2.1 ((pr (kk i)).comp (a i)) (hrep i).1
  choose wv hwv using hw
  have hwi : ∀ i, ∃ j : ℕ, ∀ i', ‖(l : ℚ_[l]) ^ j * wv i i'‖ ≤ 1 := by
    intro i
    obtain ⟨e, he⟩ := (hTl.2.1 (ι₀ (wv i))).1 ⟨wv i, rfl⟩
    refine ⟨e, ?_⟩
    have h1 : ι₀ (l ^ e • wv i) = 0 := by rw [map_nsmul, he]
    have h2 := (hTl.1 _).1 h1
    intro i'
    have h3 := h2 i'
    simpa [nsmul_eq_mul] using h3
  choose tt htt0 htt using fun i => hF l n (μ i) (wv i) (hμ i) (hwi i)
  refine ⟨Finset.univ.image tt, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h0 => htt0 i h0
  · intro v hv X hX hfX
    have hyW : cl T' X ∈ W := (section_out_cl_eq_zero_iff (k := k) hp hT' hm hf X).2 hfX
    have hyT : cl T' X ∈ ι₀'.range := by
      rw [hX]
      exact AddSubgroup.sum_mem _ (fun j _ => tors_map ι₀ ι₀' hTl.2.1 hTl'.2.1 (ι j) ⟨_, rfl⟩)
    obtain ⟨i, hi⟩ := hcov _ ⟨hyW, hyT⟩
    obtain ⟨hrW, hrS⟩ := (hrep i).2 ⟨_, hyW, hyT, hi⟩
    have hdiff : cl T' X - rep i ∈ stabiliserAddSubgroup (Lc k T' (x i)) := by
      have e : cl T' X - rep i = (cl T' X - t i) - (rep i - t i) := by abel
      rw [e]; exact sub_mem hi hrS
    have hdT : cl T' X - rep i ∈ ι₀'.range := sub_mem hyT (hrep i).1
    have hk := hkill i _ hdiff hdT
    rw [map_sub, sub_eq_zero] at hk
    have key : ι₀ (μ i *ᵥ v) = ι₀ (wv i) := by
      rw [hwv i, ← hk, hX]
      simp only [hμdef, cv]
      rw [TorsionMatrixExistence.mulVec_sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have e := hMM i j ((c j : ℚ_[l]) • v)
      simp only [AddMonoidHom.comp_apply] at e
      rw [e, Matrix.mulVec_smul]
    have hint : ∀ i', ‖(μ i *ᵥ v - wv i) i'‖ ≤ 1 := by
      have e : ι₀ (μ i *ᵥ v - wv i) = 0 := by rw [map_sub, key, sub_self]
      exact (hTl.1 _).1 e
    have c1 := htt i v hint
    have c2 := hv (tt i) (Finset.mem_image_of_mem tt (Finset.mem_univ i))
    linarith

end PadicSections.G.MatrixVanishingStatements

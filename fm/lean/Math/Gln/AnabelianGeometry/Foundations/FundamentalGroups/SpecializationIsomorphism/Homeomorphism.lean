import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem isOpen_setOf_algEquiv_apply_eq₂ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (x y : L) : IsOpen {σ : L ≃ₐ[K] L | σ x = y} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ₀ h0
  refine ⟨(fun σ => σ₀⁻¹ * σ) ⁻¹' (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
  · intro σ hσ
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hσ
    change (σ₀⁻¹ * σ) x = x at hσ
    change σ x = y
    rw [← h0]
    have := congrArg σ₀ hσ
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
    exact this
  · exact (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id)
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact one_mem _

theorem continuous_deckReduction_mulEquiv {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b)
    (hkeep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ W ↔ x ∈ W)
    (hin : ∀ σ : MarkedLineGaloisGroup l a, (∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1)
    (f : MarkedLineGaloisGroup l a ≃* MarkedLineGaloisGroup l b) (hf : ∀ σ, IsDeckReduction W r σ (f σ)) :
    Continuous f ∧ Continuous f.symm := by
  have hGa : IsGalois (RatFunc k₁) (MarkedLineTower l a) :=
    twT_isGalois k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l (ptS a)
  have hGb : IsGalois (RatFunc k₂) (MarkedLineTower l b) :=
    twT_isGalois k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l (ptS b)
  have hIa : Algebra.IsIntegral (RatFunc k₁) (MarkedLineTower l a) := inferInstance
  have hIb : Algebra.IsIntegral (RatFunc k₂) (MarkedLineTower l b) := inferInstance
  have hCb : CompactSpace (MarkedLineGaloisGroup l b) := inferInstance
  have hCa : CompactSpace (MarkedLineGaloisGroup l a) := inferInstance
  have hTa : T2Space (MarkedLineGaloisGroup l a) := krullTopology_t2
  have huniq : ∀ σ τ, IsDeckReduction W r σ τ → σ = f.symm τ := by
    intro σ τ hσ
    have h2 : IsDeckReduction W r (f.symm τ) τ := by
      have := hf (f.symm τ); rwa [MulEquiv.apply_symm_apply] at this
    have : (f.symm τ)⁻¹ * σ = 1 := by
      apply hin
      intro x hx h'
      have hx1 : σ x ∈ W := (hkeep _ _).2 hx
      have e1 := hσ x hx hx1
      have e2 := h2 _ h' (by
        change (f.symm τ) ((f.symm τ)⁻¹ (σ x)) ∈ W
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]; exact hx1)
      apply τ.injective
      rw [← e2, ← e1]
      congr 1
      apply Subtype.ext
      change (f.symm τ) ((f.symm τ)⁻¹ (σ x)) = σ x
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [← mul_inv_cancel_left (f.symm τ) σ, this, mul_one]
  let G : Set (MarkedLineGaloisGroup l b × MarkedLineGaloisGroup l a) := {p | IsDeckReduction W r p.2 p.1}
  have hG : IsClosed G := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, IsDeckReduction, not_forall] at hp
    obtain ⟨x, hx, h', hne⟩ := hp
    refine ⟨{τ : MarkedLineGaloisGroup l b | τ (r ⟨x, hx⟩) = p.1 (r ⟨x, hx⟩)} ×ˢ {σ : MarkedLineGaloisGroup l a | σ x = p.2 x}, ?_,
      (isOpen_setOf_algEquiv_apply_eq₂ _ _).prod (isOpen_setOf_algEquiv_apply_eq₂ _ _), ⟨rfl, rfl⟩⟩
    rintro q ⟨hq1, hq2⟩ hq
    apply hne
    have hq' : q.2 x ∈ W := by rw [show q.2 x = p.2 x from hq2]; exact h'
    have := hq x hx hq'
    rw [show (⟨q.2 x, hq'⟩ : W) = ⟨p.2 x, h'⟩ from Subtype.ext hq2, show q.1 (r ⟨x, hx⟩) = p.1 (r ⟨x, hx⟩) from hq1] at this
    exact this
  have hcs : Continuous f.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have e : f.symm ⁻¹' C = Prod.fst '' (G ∩ (Set.univ ×ˢ C)) := by
      ext τ
      constructor
      · intro hτ
        refine ⟨(τ, f.symm τ), ⟨?_, Set.mem_univ _, hτ⟩, rfl⟩
        have := hf (f.symm τ); rwa [MulEquiv.apply_symm_apply] at this
      · rintro ⟨q, ⟨hq, -, hqC⟩, rfl⟩
        change f.symm q.1 ∈ C
        rw [← huniq q.2 q.1 hq]; exact hqC
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hC))
  let h := hcs.homeoOfEquivCompactToT2 (f := f.symm.toEquiv)
  exact ⟨h.symm.continuous, hcs⟩

end HR
end G
end PadicSections

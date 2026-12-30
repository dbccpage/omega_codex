import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Homeomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Lifting

noncomputable section

namespace PadicSections
namespace G
namespace HR

section EI

variable {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} {W : ValuationSubring (MarkedLineTower l a)} {r : W →+* MarkedLineTower l b}

theorem isDeckReduction_left_unique
    (hkeep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ W ↔ x ∈ W)
    (hin : ∀ σ : MarkedLineGaloisGroup l a, (∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1)
    {σ₁ σ₂ : MarkedLineGaloisGroup l a} {τ : MarkedLineGaloisGroup l b} (h1 : IsDeckReduction W r σ₁ τ) (h2 : IsDeckReduction W r σ₂ τ) : σ₁ = σ₂ := by
  have : σ₂⁻¹ * σ₁ = 1 := by
    apply hin
    intro x hx h'
    have hx1 : σ₁ x ∈ W := (hkeep _ _).2 hx
    have hx2 : σ₂ ((σ₂⁻¹ * σ₁) x) ∈ W := by
      change σ₂ (σ₂⁻¹ (σ₁ x)) ∈ W
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]; exact hx1
    have e1 := h1 x hx hx1
    have e2 := h2 _ h' hx2
    apply τ.injective
    rw [← e2, ← e1]
    congr 1
    apply Subtype.ext
    change σ₂ (σ₂⁻¹ (σ₁ x)) = σ₁ x
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [← mul_inv_cancel_left σ₂ σ₁, this, mul_one]

theorem exists_continuous_deckReduction_section
    (hkeep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ W ↔ x ∈ W)
    (hin : ∀ σ : MarkedLineGaloisGroup l a, (∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1)
    (hO : ∀ τ : MarkedLineGaloisGroup l b, ∃ σ, IsDeckReduction W r σ τ) :
    ∃ g : MarkedLineGaloisGroup l b →* MarkedLineGaloisGroup l a, Continuous g ∧ ∀ τ, IsDeckReduction W r (g τ) τ := by
  have hGa : IsGalois (RatFunc k₁) (MarkedLineTower l a) :=
    twT_isGalois k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l (ptS a)
  have hIa : Algebra.IsIntegral (RatFunc k₁) (MarkedLineTower l a) := inferInstance
  have hIb : Algebra.IsIntegral (RatFunc k₂) (MarkedLineTower l b) := by
    have := twT_isGalois k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l (ptS b)
    infer_instance
  have hCa : CompactSpace (MarkedLineGaloisGroup l a) := inferInstance
  choose g hg using hO
  have hmul : ∀ τ₁ τ₂, g (τ₁ * τ₂) = g τ₁ * g τ₂ := by
    intro τ₁ τ₂
    apply isDeckReduction_left_unique hkeep hin (hg _)
    intro x hx h'
    have h2 : g τ₂ x ∈ W := (hkeep _ _).2 hx
    have := hg τ₁ (g τ₂ x) h2 h'
    rw [hg τ₂ x hx h2] at this
    exact this
  have h1 : g 1 = 1 := isDeckReduction_left_unique hkeep hin (hg 1) (fun x hx h' => rfl)
  refine ⟨{ toFun := g, map_one' := h1, map_mul' := hmul }, ?_, hg⟩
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
    rw [show (⟨q.2 x, hq'⟩ : W) = ⟨p.2 x, h'⟩ from Subtype.ext hq2,
      show q.1 (r ⟨x, hx⟩) = p.1 (r ⟨x, hx⟩) from hq1] at this
    exact this
  change Continuous g
  rw [continuous_iff_isClosed]
  intro C hC
  have e : g ⁻¹' C = Prod.fst '' (G ∩ (Set.univ ×ˢ C)) := by
    ext τ
    constructor
    · intro hτ
      exact ⟨(τ, g τ), ⟨hg τ, Set.mem_univ _, hτ⟩, rfl⟩
    · rintro ⟨q, ⟨hq, -, hqC⟩, rfl⟩
      change g q.1 ∈ C
      rw [isDeckReduction_left_unique hkeep hin (hg q.1) hq]; exact hqC
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hC))

theorem deckReductionSection_parts {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} {O : ValuationSubring k₁} {pt : O →+* k₂}
    {W : ValuationSubring (MarkedLineTower l a)} {r : W →+* MarkedLineTower l b}
    (ht : ∃ h : tM l a ∈ W, r ⟨_, h⟩ = tM l b)
    (hc : ∀ (x : k₁) (h : x ∈ O) (h' : cM l a x ∈ W), r ⟨_, h'⟩ = cM l b (pt ⟨x, h⟩))
    (hcW : ∀ x : k₁, cM l a x ∈ W ↔ x ∈ O)
    (hker : ∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W)
    (hkeep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ W ↔ x ∈ W)
    (hin : ∀ σ : MarkedLineGaloisGroup l a, (∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1)
    (hE : ∀ σ : MarkedLineGaloisGroup l a, ∃ τ, IsDeckReduction W r σ τ)
    (hinj : ∀ g : MarkedLineGaloisGroup l b →* MarkedLineGaloisGroup l a, Continuous g → (∀ τ, IsDeckReduction W r (g τ) τ) → Function.Injective g) :
    DeckReductionProperties W r := by
  have hO : ∀ τ : MarkedLineGaloisGroup l b, ∃ σ, IsDeckReduction W r σ τ := fun τ => exists_deck_reducing_to ht hc hcW hker τ
  refine ⟨hE, hO, ?_, fun f hf => continuous_deckReduction_mulEquiv W r hkeep hin f hf⟩
  intro τ hτ
  obtain ⟨g, hgc, hg⟩ := exists_continuous_deckReduction_section hkeep hin hO
  have h1 : IsDeckReduction W r 1 τ := fun x hx h' => (hτ ⟨x, hx⟩).symm
  have : g τ = g 1 := by
    rw [map_one]; exact isDeckReduction_left_unique hkeep hin (hg τ) h1
  exact hinj g hgc hg this

end EI

end HR
end G
end PadicSections

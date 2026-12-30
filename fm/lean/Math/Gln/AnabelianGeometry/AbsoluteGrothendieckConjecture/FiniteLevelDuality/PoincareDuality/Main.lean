import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UnitriangularCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Nakayama
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.InducedCrossedHomomorphism

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ]

theorem additive_zmod_map_one {f : Φ → ZMod p} (hf : ∀ g h, f (g * h) = f g + f h) : f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul] at h
  linear_combination -h

theorem additive_zmod_map_inv₂ {f : Φ → ZMod p} (hf : ∀ g h, f (g * h) = f g + f h) (g : Φ) :
    f g⁻¹ = - f g := by
  have h := hf g⁻¹ g
  rw [inv_mul_cancel, additive_zmod_map_one p hf] at h
  linear_combination -h

def additiveCommonKernel {d : ℕ} (ε : Fin d → Φ → ZMod p) (hε : ∀ i g h, ε i (g * h) = ε i g + ε i h) :
    Subgroup Φ where
  carrier := {g | ∀ i, ε i g = 0}
  mul_mem' := by
    intro a b ha hb i
    show ε i (a * b) = 0
    rw [hε, ha i, hb i, add_zero]
  one_mem' := fun i => additive_zmod_map_one p (hε i)
  inv_mem' := by
    intro a ha i
    show ε i a⁻¹ = 0
    rw [additive_zmod_map_inv₂ p (hε i), ha i, neg_zero]

theorem mem_additiveCommonKernel {d : ℕ} (ε : Fin d → Φ → ZMod p) (hε : ∀ i g h, ε i (g * h) = ε i g + ε i h)
    (g : Φ) : g ∈ additiveCommonKernel p ε hε ↔ ∀ i, ε i g = 0 := Iff.rfl

theorem additiveCommonKernel_normal {d : ℕ} (ε : Fin d → Φ → ZMod p)
    (hε : ∀ i g h, ε i (g * h) = ε i g + ε i h) : (additiveCommonKernel p ε hε).Normal := by
  constructor
  intro n hn g i
  rw [hε, hε, hn i, additive_zmod_map_inv₂ p (hε i)]
  ring

theorem isOpen_additiveCommonKernel [TopologicalSpace Φ] {d : ℕ} (ε : Fin d → Φ → ZMod p)
    (hε : ∀ i g h, ε i (g * h) = ε i g + ε i h) (hl : ∀ i, IsLocallyConstant (ε i)) :
    IsOpen (additiveCommonKernel p ε hε : Set Φ) := by
  have : (additiveCommonKernel p ε hε : Set Φ) = ⋂ i, {g | ε i g = 0} := by
    ext g; simp [mem_additiveCommonKernel]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hl i).isOpen_fiber 0
end

theorem finiteLevelPoincareDuality_of_lemmas : universalCrossedHomsExist p → universalCrossedHomAugmentation p → pGroupAlgebraFacts p → levelMatrixInvertible p →
    nakayamaInvariantCharacterExists p → crossedHomNormLift p → FiniteLevelPoincareDuality p := by
  intro hF hDE hINJ hLEV hNAK hSH Φ _ _ _ _ _ _ d x R β₀ ε₁ ε₂ hP hx hRn hRc hε₁ hε₁R hε₂ hPD r hr hβ
  have hadd : ∀ i g h, ε₁ i (g * h) = ε₁ i g + ε₁ i h := fun i => (hε₁ i).2.1
  set V := additiveCommonKernel p ε₁ hadd with hVdef
  have hVn : V.Normal := additiveCommonKernel_normal p ε₁ hadd
  have hVo : IsOpen (V : Set Φ) := isOpen_additiveCommonKernel p ε₁ hadd fun i => (hε₁ i).1
  have hRV : R ≤ V := fun g hg i => hε₁R i g hg
  have hVε : ∀ l, ∀ u ∈ V, ε₁ l u = 0 := fun l u hu => hu l
  refine ⟨?_, (hLEV hF hDE hINJ Φ d x R β₀ ε₁ ε₂ V hP hx hRn hRc hε₁ hε₁R hε₂ hVo hRV hVε
    (hPD V hVo hRV) r hr hβ).1⟩
  have := hRn
  set R₀ := (Subgroup.normalClosure ({r} : Set Φ)).topologicalClosure with hR₀def
  have hR₀R : R₀ ≤ R :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.normalClosure_le_normal (by simpa using hr)) hRc
  have hrR₀ : r ∈ R₀ :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton r))
  have hR₀n : R₀.Normal := Subgroup.is_normal_topologicalClosure _
  have hR₀c : IsClosed (R₀ : Set Φ) := Subgroup.isClosed_topologicalClosure _
  by_contra hne
  obtain ⟨U₁, hU₁n, hU₁o, hRU₁, η, hηl, hηa, hηc, hη0, y, hyR, hηy⟩ :=
    hNAK Φ R₀ R hP hR₀n hRn hR₀c hRc (lt_of_le_of_ne hR₀R hne)
  have := hU₁n
  set U := U₁ ⊓ V with hUdef
  have hUo : IsOpen (U : Set Φ) := by
    rw [hUdef, Subgroup.coe_inf]
    exact hU₁o.inter hVo
  have hRU : R ≤ U := le_inf hRU₁ hRV
  have hUε : ∀ l, ∀ u ∈ U, ε₁ l u = 0 := fun l u hu => hVε l u hu.2
  obtain ⟨c, hc, hcη⟩ := hSH Φ U₁ U η hP hU₁n hU₁o hUo inf_le_left hηl hηa hηc
  obtain ⟨y', hy'⟩ := (hLEV hF hDE hINJ Φ d x R β₀ ε₁ ε₂ U hP hx hRn hRc hε₁ hε₁R hε₂ hUo hRU
    hUε (hPD U hUo hRU) r hr hβ).2 y hyR
  have hcr : c r = 0 := by
    rw [← MonoidAlgebra.coeff_inj]
    ext t
    rw [hcη r (hRU hr) t, hη0 r hrR₀, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  have h1 := hcη y (hRU hyR) 1
  rw [hy' c hc, hcr, mul_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact hηy h1.symm

theorem finiteLevelPoincareDuality_holds : FiniteLevelPoincareDuality p :=
  finiteLevelPoincareDuality_of_lemmas p (universalCrossedHomsExist_holds p) (universalCrossedHomAugmentation_holds p)
    (pi_inj_cut (p := p))
    (pi_level (p := p)) (nakayama_invariantCharacterExists_holds p) (crossedHomNormLift_holds p)

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm

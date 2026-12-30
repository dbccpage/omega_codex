import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.RestrictionToIntersection

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace KummerDescentAssembly

theorem nIa_of (hA2 : SubfieldEigenvectorExists) (hA3 : EigenvectorKummerDivisor) (hA4 : KummerClassAntiInvariantDescent) (hA5 : SeparableDegreeSqBound) (hA6 : InfIsFunctionField) : NIa := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
  have hT1 := hT.1.1
  have hF : ∀ x ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ∀ g ∈ 𝒯.d.ker, 𝒯.ρ g x = x := fun x hx g hg =>
    LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 _ (fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg) g
      ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).2 hg) x hx
  have hFin : ∀ x : 𝒯.T, (∀ g ∈ 𝒯.d.ker, 𝒯.ρ g x = x) → x ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := fun x hx =>
    IntermediateField.subset_adjoin k _ (fun g hg => hx g ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg))
  have hf : ∀ z : Z, (z : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) → ((ω z : Z) : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    intro z hz
    refine hFin _ (fun g hg => ?_)
    exact (hω g hg z z (hF _ hz g hg).symm).symm
  have hb : ∀ z : Z, (z : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) → ((ω.symm z : Z) : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    intro z hz
    refine hFin _ (fun g hg => ?_)
    obtain ⟨w₁, hw₁⟩ := hkeep g hg (ω.symm z)
    have h1 := hω g hg (ω.symm z) w₁ hw₁
    rw [AlgEquiv.apply_symm_apply, hF _ hz g hg] at h1
    have h2 : w₁ = ω.symm z := by
      apply ω.injective; rw [AlgEquiv.apply_symm_apply]; exact Subtype.ext h1
    rw [← hw₁, h2]
  set ω₂ := LevelInvolutionRestriction.resω Z (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ω hf hb with hω₂
  have hcomp : ∀ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ((ω₂ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) : 𝒯.T) =
      ((ω ⟨z, (inf_le_left : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ Z) z.2⟩ : Z) : 𝒯.T) := fun z => rfl
  obtain ⟨y, hy0, hyE⟩ := hA2 p l K k hlp hK 𝒯 hT N hN hNn χ hχN Z hZ hkeep hfix
  obtain ⟨f₀, D, hf₀, hdiv, hord⟩ := hA3 p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs ⟨y, hZ y.2⟩
    (fun h => hy0 (Subtype.ext (by have h' := congrArg Subtype.val h; simpa using h'))) hyE
  have hy0T : (y : 𝒯.T) ≠ 0 := fun h => hy0 (Subtype.ext (by simpa using h))
  have hf₀Z : (f₀ : 𝒯.T) ∈ Z := by
    rw [hf₀]
    have h7 := (y ^ (l ^ s)).2
    simpa using h7
  have hf₀ne : f₀ ≠ 0 := fun h => pow_ne_zero (l ^ s) hy0T (by
    have h5 : (f₀ : 𝒯.T) = (y : 𝒯.T) ^ (l ^ s) := hf₀
    rw [← h5, h]; rfl)
  have heigω : ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g ((ω y : Z) : 𝒯.T) = algebraMap k 𝒯.T (χ g) * ((ω y : Z) : 𝒯.T) := by
    intro g
    have hg : (g : 𝒯.Pg) ∈ 𝒯.d.ker := (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 g.2
    have hz₁ : ((algebraMap k Z (χ g) * y : Z) : 𝒯.T) = 𝒯.ρ g y := by rw [hyE g]; rfl
    have h1 := hω g hg y _ hz₁
    rw [← h1, map_mul, AlgEquiv.commutes]
    rfl
  have hωy0 : ((ω y : Z) : 𝒯.T) ≠ 0 := fun h => hy0 (ω.injective (Subtype.ext (by simpa using h)))
  have hu₀F : ((ω y : Z) : 𝒯.T) / y ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    refine hFin _ (fun g hg => ?_)
    have h1 := heigω ⟨g, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 hg⟩
    have h2 := hyE ⟨g, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 hg⟩
    simp only at h1 h2
    rw [map_div₀, h1, h2]
    have hc : algebraMap k 𝒯.T (χ ⟨g, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 hg⟩ : k) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    exact mul_div_mul_left _ _ hc
  have hu₀Z : ((ω y : Z) : 𝒯.T) / y ∈ Z := div_mem (ω y).2 y.2
  refine ⟨Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅), inf_le_right, ω₂, ⟨f₀, IntermediateField.mem_inf.2 ⟨hf₀Z, f₀.2⟩⟩,
    ⟨_, IntermediateField.mem_inf.2 ⟨hu₀Z, hu₀F⟩⟩, D, ?_⟩
  obtain ⟨e, he, hωe, hpu⟩ := hA4 p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
    ω₂ hcomp χ ⟨N, hN, hχN⟩ (y : 𝒯.T) s f₀ D hyE hf₀.symm hf₀ne hdiv
  refine ⟨e, hA6 p l K k hlp hK 𝒯 hT N hN hNn Z hZ hZf hkeep hfix,
    hA5 p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H, ?_, ?_, ?_, hdiv, hord, he, hωe, hpu⟩
  · intro h
    exact hf₀ne (Subtype.ext (by have h' := congrArg Subtype.val h; simpa using h'))
  · intro h
    have h' := congrArg Subtype.val h
    exact div_ne_zero hωy0 hy0T (by simpa using h')
  · apply Subtype.ext
    rw [hcomp]
    have h3 : (⟨(f₀ : 𝒯.T), (inf_le_left : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ Z) (IntermediateField.mem_inf.2 ⟨hf₀Z, f₀.2⟩)⟩ : Z) = y ^ (l ^ s) :=
      Subtype.ext (by rw [hf₀]; simp)
    simp only [h3, map_pow]
    push_cast
    rw [hf₀, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hy0T)]

end KummerDescentAssembly

end PadicSections.G.Mv




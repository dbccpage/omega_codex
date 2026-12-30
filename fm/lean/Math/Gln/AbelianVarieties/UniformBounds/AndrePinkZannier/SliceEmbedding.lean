import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BlockSumThetaConstants

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective SiegelEffective.U MvPolynomial BlockSumThetaConstants

theorem emb (who : AndrePinkZannierTheory.FullSymplecticSummand) (l1 : SiegelZilberPink.L1) (l2 : SiegelZilberPink.L2) (a2 : SiegelZilberPink.A2) (alg : SiegelZilberPink.WeaklySpecialAlgebraicity) : AndrePinkZannierTheory.BlockSumEmbedding := by
  intro g h N _ lv s hs
  obtain ⟨st, -, -, nz, -, inv, -⟩ := a2 (g + h) N _ lv.1
  obtain ⟨τ₀, h₀⟩ := (l1 g).2.2.2
  have sg : ∀ τ ∈ siegel g, blk τ s ∈ siegel (g + h) := fun τ hτ => AbelianUniformBounds.P.MarkedBlockSum.sg _ hτ hs
  have s0 : thetaNull₂ N s ≠ 0 := fun e => nz _ (sg τ₀ h₀) (funext fun c => (thetaNull_blockSum _ N hs h₀ c).trans (by rw [e]; exact mul_zero _))
  obtain ⟨F, hF⟩ := pull (finSumFinEquiv (m := g) (n := h)) N hs
  obtain ⟨j, hj⟩ := push (finSumFinEquiv (m := g) (n := h)) N hs s0
  have one : ∀ x : Pt (g + h), x = act (1 : Sp (g + h)).1 x := fun x => by
    have e : toQ (1 : Sp (g + h)).1 = 1 := by simp [toQ]
    rw [(l2 _).1, e, ((l2 _).2.2.1 x).1]
  have key : ∀ 𝒢 : Set (MvPolynomial (LevelCharacteristic g N) ℂ), (∀ P ∈ 𝒢, ∃ d, P.IsHomogeneous d) → ∀ x, x ∈ io N s {τ ∈ siegel g | ∀ P ∈ 𝒢, eval (thetaNull₂ N τ) P = 0} ↔
      x ∈ io N s (siegel g) ∧ ∀ P ∈ rename j '' 𝒢, eval (thetaNull₂ N x) P = 0 := fun 𝒢 hG x => by
    rw [Set.forall_mem_image]
    constructor
    · rintro ⟨γ, hγ, _, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨⟨γ, hγ, _, ⟨τ, hτ.1, rfl⟩, rfl⟩, fun P hP => (hj τ hτ.1 _ ((st γ).1 hγ _ (sg τ hτ.1)) P (hG P hP)).2 (hτ.2 P hP)⟩
    · rintro ⟨⟨γ, hγ, _, ⟨τ, hτ, rfl⟩, rfl⟩, q⟩
      exact ⟨γ, hγ, _, ⟨τ, ⟨hτ, fun P hP => (hj τ hτ _ ((st γ).1 hγ _ (sg τ hτ)) P (hG P hP)).1 (q hP)⟩, rfl⟩, rfl⟩
  have un : ∀ (𝒢₀ : Set (MvPolynomial (LevelCharacteristic (g + h) N) ℂ)) (𝒢 : Set (MvPolynomial (LevelCharacteristic g N) ℂ)), (∀ P ∈ 𝒢, ∃ d, P.IsHomogeneous d) →
      io N s (siegel g) = {x ∈ siegel (g + h) | ∀ P ∈ 𝒢₀, eval (thetaNull₂ N x) P = 0} →
      io N s {τ ∈ siegel g | ∀ P ∈ 𝒢, eval (thetaNull₂ N τ) P = 0} = {x ∈ siegel (g + h) | ∀ P ∈ 𝒢₀ ∪ rename j '' 𝒢, eval (thetaNull₂ N x) P = 0} := fun 𝒢₀ 𝒢 hG e => Set.ext fun x => by
    rw [key 𝒢 hG, e]
    exact ⟨fun q => ⟨q.1.1, fun P hP => hP.elim (q.1.2 P) (q.2 P)⟩, fun q => ⟨⟨q.1, fun P hP => q.2 P (.inl hP)⟩, fun P hP => q.2 P (.inr hP)⟩⟩
  refine ⟨fun W hW => ?_, fun W hW => ?_, ?_⟩
  · have iv := inv W hW
    obtain ⟨𝒢, hG, rfl⟩ := cl_iff.1 hW
    refine ⟨cl_iff.2 ⟨F '' 𝒢, Set.forall_mem_image.2 fun P hP => (hG P hP).imp (hF P).1, Set.ext fun τ => and_congr_right fun hτ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩
    · rw [Set.forall_mem_image]
      exact ⟨fun q P hP => ((hF P).2 τ hτ).trans (q.2 P hP), fun q => ⟨sg τ hτ, fun P hP => ((hF P).2 τ hτ).symm.trans (q hP)⟩⟩
    · rintro _ ⟨γ, hγ, _, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨iv.subset ⟨γ, hγ, _, hτ.2, rfl⟩, γ, hγ, _, ⟨τ, hτ.1, rfl⟩, rfl⟩
    · rintro _ ⟨q, γ, hγ, _, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨γ, hγ, _, ⟨τ, ⟨hτ, sg τ hτ, fun P hP => (par_iff (hG P hP) ((st γ).1 hγ _ (sg τ hτ))).1 (q.2 P hP)⟩, rfl⟩, rfl⟩
  · obtain ⟨𝒢, hG, rfl⟩ := cl_iff.1 hW
    obtain ⟨𝔩, hl⟩ := who g h
    have c0 := ((alg (g + h) N _ lv.1).1 𝔩 _ (hl τ₀ h₀ s hs).1).1.1
    rw [(hl τ₀ h₀ s hs).2] at c0
    obtain ⟨𝒢₀, hG₀, e⟩ := cl_iff.1 c0
    refine ⟨cl_iff.2 ⟨_, fun P hP => ?_, un 𝒢₀ 𝒢 hG e⟩, Set.ext fun τ => and_congr_right fun hτ => ?_⟩
    · rcases hP with hP | ⟨P, hP, rfl⟩
      · exact hG₀ P hP
      · exact (hG P hP).imp fun d hd => hd.rename_isHomogeneous
    · rw [key 𝒢 hG, Set.forall_mem_image]
      have e' : ∀ P ∈ 𝒢, eval (thetaNull₂ N (blk τ s)) (rename j P) = 0 ↔ eval (thetaNull₂ N τ) P = 0 := fun P hP => hj τ hτ _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ P (hG P hP)
      exact ⟨fun q P hP => (e' P hP).1 (q.2 hP), fun q => ⟨⟨1, one_mem _, _, ⟨τ, hτ, rfl⟩, one _⟩, fun P hP => (e' P hP).2 (q P hP)⟩⟩
  · rintro δ₀ δ W ⟨𝒢₀, hG₀, e⟩ ⟨𝒢, hG, rfl⟩
    refine ⟨_, fun P hP => ⟨?_, fun _ => trivial⟩, un 𝒢₀ 𝒢 (fun P hP => (hG P hP).1.imp fun _ q => q.2) e⟩
    rcases hP with hP | ⟨P, hP, rfl⟩
    · exact (hG₀ P hP).1.imp fun d q => ⟨q.1.trans (Nat.le_add_right _ _), q.2⟩
    · exact (hG P hP).1.imp fun d q => ⟨q.1.trans (Nat.le_add_left _ _), q.2.rename_isHomogeneous⟩

end AndrePinkZannierTheory.P

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem formsOnDisc_holds : FormsOnDisc := by
  intro p _ h V _ _ _ τ l c s
  suffices IsTangentFormToDisc τ l → ∀ y, l y = (fun i => l (surjInv s (ofAdd (Pi.single i 1)))) ⬝ᵥ zC p ∘ (τ y).toAdd from ⟨⟨fun t => ⟨_, this t⟩, fun ⟨ξ, e⟩ => ⟨Submodule.subset_span ⟨(continuous_const.dotProduct (continuous_pi fun i =>
    continuous_and_injective_zC₂.1.comp ((continuous_apply i).comp c))).congr fun y => (e y).symm, fun u v => by simp [e, dotProduct, mul_add, Finset.sum_add_distrib]⟩, fun y o => by simp [e, o, dotProduct]⟩⟩, fun t r => by
      choose ξ e using fun i => r ⟨surjInv s (ofAdd (Pi.single i 1)), rfl⟩
      exact ⟨ξ, fun y => by rw [this t, RingHom.map_dotProduct, ← funext e]; rfl⟩⟩
  rintro ⟨m, k⟩ y
  obtain ⟨f, e⟩ : ∃ f : Multiplicative (PadicIntLattice₂ p h) →* Multiplicative ℂ_[p], ∀ y, (f (τ y)).toAdd = l y := ⟨_, fun y => congrArg toAdd (τ.liftOfRightInverse_comp_apply (G₃ := Multiplicative ℂ_[p]) _ (rightInverse_surjInv s) ⟨.mk' l fun u v => ((continuous_and_cocycle_of_mem_Zc₂ m).2 u v).trans (congrArg (l u + ·) (one_mul _)), k⟩ y)⟩
  simp only [← e, surjInv_eq]
  exact continuous_addHom_eq_dotProduct (.mk' f f.map_mul) ((c.isClosedMap.isQuotientMap c s).continuous_iff.2 ((continuous_and_cocycle_of_mem_Zc₂ m).1.congr fun y => (e y).symm)) _
end ProPGrothendieck.MonodromyTensorLemmas.P

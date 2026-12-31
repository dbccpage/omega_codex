import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.NilpotentPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n]
def functionCombinationMap (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := funext fun q => by simp [cb, Finset.sum_add_distrib]
  map_smul' c a := funext fun q => by simp [cb, Finset.mul_sum]
theorem basisCombinationMap_injective₂ {φ : n → X.Q → ℚ_[p]} (h : LinearIndependent ℚ_[p] φ) : Function.Injective (functionCombinationMap φ) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ_[p] (c i)).1 fun f => ?_
  refine Fintype.linearIndependent_iff.1 h (fun i => f (c i)) (funext fun q => ?_) i
  have := congrArg f (show cb φ c q = 0 from congrFun hc q)
  simpa [cb, mul_comm] using this
theorem transformsBy_inertia_hom_property [DecidableEq n] {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) {ρ φ} (h : TransformsBy₂ (n := n) ρ φ) (t : H) (x : n → ℂ_[p]) :
    sa s t (functionCombinationMap φ x) = functionCombinationMap φ (bc (ρ.comp s t) *ᵥ fun i => t.1 • x i) := funext fun q => by
  show t.1.1 • ∑ i, φ i _ • x i = ∑ k, φ k q • ∑ i, algebraMap _ _ (ρ (s t) k i) * t.1.1 • x i
  refine (Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => act_smul norm_padicAbsGalois_smul _ _ _)).trans ?_
  simp only [Finset.smul_sum, (h.2 _).2, Finset.sum_smul, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
  rfl
theorem unipotentFunctions_SF_of_AN : LogarithmConvergenceBounds₂ → StableFunctionSpaceDescent := by
  intro an p _ X H s Θ ⟨hH, hs, _, _, sn⟩ T O c hT hO
  have eg := C.senEigenvectors_of_senTheoryOnInertia se_holds₂
  obtain ⟨-, -, d, ρ, φ, tf, li, pl, -⟩ := (an p X).2 O c hO
  have inj := basisCombinationMap_injective₂ li
  have op : ∀ {ν T}, IsOperatorOfFamily ν T → ∀ x, T (functionCombinationMap φ x) = functionCombinationMap φ (ν _ ρ *ᵥ x) := fun h x => h _ ρ φ tf x
  have pl : ∀ f, IsKilledByIteratedDifferences O c f → ∃ x, f = functionCombinationMap φ x := pl
  refine ⟨fun f k hf h => ?_, fun ν T' W np hT' hW h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := pl f hf
    rw [op hT, eg p H _ _ _ k x X.odd hH (tf.1.comp hs) (sn _ ρ tf.1) (h.mono fun t ht => inj (by rw [← transformsBy_inertia_hom_property s tf, ht, map_smul])), map_smul]
  obtain ⟨n1, n2, n3⟩ := np _ ρ
  obtain ⟨U, hU⟩ := C.le_span_eigenvectors_mod_nilpotentPart eg X.odd hH (sn _ ρ tf.1) n1 n2 n3 (W.comap (functionCombinationMap φ)) (fun x hx => show functionCombinationMap φ _ ∈ W from op hT x ▸ (hW _ hx).2)
    (h1.mono fun t ht x hx => show functionCombinationMap φ _ ∈ W from transformsBy_inertia_hom_property s tf t x ▸ ht _ hx)
    fun x hx x0 z e => h2 _ hx (fun e => x0 (inj (e.trans (map_zero _).symm))) z (by rw [op hT, e, map_smul])
  refine ⟨U, fun f hf => ?_⟩
  obtain ⟨x, rfl⟩ := pl f (hW f hf).1
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (hU hf))
  rintro u ⟨hu, k, hk⟩
  refine Submodule.subset_span ⟨hu, k, fun t ht => ?_⟩
  obtain ⟨w, hw, e⟩ := hk t ht
  exact ⟨_, hw, by rw [transformsBy_inertia_hom_property s tf, op hT', ← e, map_sub, map_smul]⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K

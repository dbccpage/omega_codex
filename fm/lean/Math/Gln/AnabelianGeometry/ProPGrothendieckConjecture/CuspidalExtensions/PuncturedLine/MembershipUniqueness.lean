import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CyclotomicActionOnCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

def AddedCuspUniquenessExample : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
  (F E P E' : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E')
  (M : Mx (cy p K Ω) 0 3 F E) (d : (Ω ≃ₐ[K] Ω) →* E) (A A' : AddedCusp M d P E'), 2 < 2 * 0 + 3 ∧ Continuous d ∧ (∀ x, M.π (d x) = x) ∧
  (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ β, IsAddedCuspEquivariantIso A A' id J β) ∧
  Pf (Ω ≃ₐ[K] Ω) ∧ ∃ (W : Type) (J : W → Subgroup (Ω ≃ₐ[K] Ω)) (w₀ : W) (α : P ≃ₜ* P),
    ArithmeticCharacterCondition ((cy p K Ω).comp (M.π.toMonoidHom.comp d)) J ∧ (∀ w, ∃ β, IsAddedCuspEquivariantIso A A' id (J w) β) ∧ IsAddedCuspEquivariantIso A A' id (J w₀) α

theorem addedCuspUniquenessExample_of_cuspLemma : EveryTypeOccurs → HyperbolicSurfaceCuspLemma → AddedCuspUniquenessExample := by
  intro hE hCU p _
  have sp : IsSubPadic p ℚ := ⟨ℚ_[p], _, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨algebraMap ℚ ℚ_[p]⟩⟩
  obtain ⟨K, _, _, sp⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsSubPadic p K := ⟨ℚ, _, inferInstance, sp⟩
  have pf := isProfiniteGroup_galoisGroup K (AlgebraicClosure K)
  have ar := places_lemma_one_holds p K (AlgebraicClosure K)
  obtain ⟨P, _, _, _, ⟨T⟩⟩ := hE p 0 (3 + 1)
  obtain ⟨E', _, _, _, j, π, h1, h2, h3, h4⟩ := exists_extension_cyclotomic_action_on_cusps p K (AlgebraicClosure K) sp (by omega) T
  obtain ⟨F, E, _, _, _, _, _, _, M, d, d1, d2, ⟨A⟩⟩ := exists_filled_cusp_extension quotientRelation_QS_holds hCU _ ar.1 (by omega) T j π h1 h2 h3 h4
  have ev : ∀ J, IsAddedCuspEquivariantIso A A id J (.refl P) := fun J => ⟨fun _ => rfl, fun _ => .refl _, ⟨1, map_one _, by simp⟩, fun e _ => ⟨e, rfl, rfl, fun _ _ h => h⟩⟩
  have ar' := ar
  rw [show cy p K (AlgebraicClosure K) = (cy p K (AlgebraicClosure K)).comp (M.π.toMonoidHom.comp d) from
    MonoidHom.ext fun x => congrArg (cy p K (AlgebraicClosure K)) (d2 x).symm] at ar'
  obtain ⟨v, hv, hp⟩ := gal_place K p
  obtain ⟨w, hw, rfl⟩ := gal_over K (AlgebraicClosure K) v
  refine ⟨K, AlgebraicClosure K, _, ‹_›, _, _, inferInstance, F, E, P, E', _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, M, d, A, A, by omega, d1, d2,
    fun v hv _ => ?_, pf, {w : Ideal (𝓞 (AlgebraicClosure K)) // w.IsMaximal ∧ (p : 𝓞 (AlgebraicClosure K)) ∈ w}, _, ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩, _, ar', fun _ => ⟨_, ev _⟩, ev _⟩
  · obtain ⟨w, hw, h⟩ := gal_over K (AlgebraicClosure K) v
    exact ⟨w, w.inertia _, hw, h, by simp, _, ev _⟩
end ProPGrothendieck.CuspidalExtension

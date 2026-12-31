import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.MembershipUniqueness

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

def MovingCuspExistenceExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
  (B F E : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : Pf B) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (ρ : B →ₜ* (Ω ≃ₐ[K] Ω)) (M : Mx ((cy p K Ω).comp ρ.toMonoidHom) 0 (n + 3) F E), 2 < 2 * 0 + (n + 3) ∧ Function.Surjective ρ ∧
  (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'),
      Nonempty (AddedCusp M ((J.comap ρ.toMonoidHom).comap M.π.toMonoidHom).subtype P E')) ∧
  (∃ (W : Type) (_ : Nonempty W) (J : W → Subgroup B), ArithmeticCharacterCondition ((cy p K Ω).comp ρ.toMonoidHom) J ∧
    ∀ w, ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'), Nonempty (AddedCusp M ((J w).comap M.π.toMonoidHom).subtype P E')) ∧
  ∃ (H : Subgroup B) (P E' E'' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E''),
    Nonempty (AddedCusp M (H.comap M.π.toMonoidHom).subtype P E') ∧ Nonempty (AddedCusp M (MonoidHom.id E) P E'') ∧
    Continuous ((cy p K Ω).comp ρ.toMonoidHom) ∧ ∃ x ∈ H, ¬ IsOfFinOrder ((cy p K Ω).comp ρ.toMonoidHom x)

theorem movingCuspExistenceExample_of_metabelianQuotients : ExistsExtensionWithMovingCusp → MovingCuspExistenceExample := by
  intro h p _ n
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.instIsAlgClosure ℚ
  have pf := isProfiniteGroup_galoisGroup ℚ (AlgebraicClosure ℚ)
  have ar := places_lemma_one_holds p ℚ (AlgebraicClosure ℚ)
  obtain ⟨F, E, P, E', _, _, _, _, _, _, _, _, _, _, _, _, M, ⟨A⟩⟩ := h p n
  have key : ∀ J : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'),
      Nonempty (AddedCusp M (J.topologicalClosure.comap M.π.toMonoidHom).subtype P E') := fun J => by
    have : CompactSpace (J.topologicalClosure.comap M.π.toMonoidHom) :=
      isCompact_iff_compactSpace.1 (J.isClosed_topologicalClosure.preimage M.π.continuous).isCompact
    have : Pf (J.topologicalClosure.comap M.π.toMonoidHom) := {}
    obtain ⟨D, _, _, _, A', -⟩ := pairing_PK_holds p 0 _ _ F E E P E' _ M _ A _ (J.topologicalClosure.comap M.π.toMonoidHom).subtype continuous_subtype_val
    exact ⟨D, _, _, ‹_›, ⟨A'⟩⟩
  obtain ⟨v, hv, hp⟩ := gal_place ℚ p
  obtain ⟨w, hw, rfl⟩ := gal_over ℚ (AlgebraicClosure ℚ) v
  let w₀ : {w : Ideal (𝓞 (AlgebraicClosure ℚ)) // w.IsMaximal ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ w} := ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
  refine ⟨ℚ, AlgebraicClosure ℚ, _, inferInstance, _, _, this, _, F, E, _, _, pf, _, _, ‹_›, _, _, ‹_›, .id _, M, by omega, fun x => ⟨x, rfl⟩, fun v hv _ => ?_,
    ⟨_, ⟨w₀⟩, fun w => (w.1.inertia _).topologicalClosure, ⟨ar.1, fun w => ?_, fun U ψ a b => ar.2.2 U ψ a fun w g o => b w g (Subgroup.le_topologicalClosure _ o)⟩, fun w => ?_⟩, ?_⟩
  · obtain ⟨w, hw, h⟩ := gal_over ℚ (AlgebraicClosure ℚ) v
    obtain ⟨D, _, _, _, a⟩ := key (w.inertia _)
    exact ⟨w, (w.inertia _).topologicalClosure, hw, h, by rw [Subgroup.relIndex_eq_one.2 (Subgroup.le_topologicalClosure _)]; exact one_ne_zero,
      P, D, _, _, ‹_›, _, _, ‹_›, a⟩
  · obtain ⟨g, a, b⟩ := ar.2.1 w
    exact ⟨g, Subgroup.le_topologicalClosure _ a, b⟩
  · obtain ⟨D, _, _, _, a⟩ := key (w.1.inertia _)
    exact ⟨P, D, _, _, ‹_›, _, _, ‹_›, a⟩
  · obtain ⟨g, a, b⟩ := ar.2.1 w₀
    obtain ⟨D, _, _, _, c⟩ := key (w.inertia _)
    exact ⟨_, P, D, E', _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, c, ⟨A⟩, ar.1, g, Subgroup.le_topologicalClosure _ a, b⟩
end ProPGrothendieck.CuspidalExtension

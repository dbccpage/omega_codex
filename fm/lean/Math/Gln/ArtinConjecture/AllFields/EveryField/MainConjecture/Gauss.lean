import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Hull
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa
variable (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G]

structure Gauss : Type 1 where
  Λ : Type
  B : ∀ (R : Type) [CommRing R] [IsCNL R] [PComplete p R], Type
  [ring : ∀ (R : Type) [CommRing R] [IsCNL R] [PComplete p R], CommRing (B R)]
  ι : ∀ {R : Type} [CommRing R] [IsCNL R] [PComplete p R], 𝔸 R G →+* B R
  ℓ : ∀ {R : Type} [CommRing R] [IsCNL R] [PComplete p R], Λ → B R →+ R
  unit : ∀ {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {θ : 𝔸 R G}, IsPrimitive θ → ∀ z, IsUnit (ι θ + p * z)
  nat : ∀ {R R' : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (f : R →+* R') [IsLocalHom f],
    ∃ g : B R →+* B R', (∀ θ, g (ι θ) = ι (measureRingMap f θ)) ∧ ∀ k z, ℓ k (g z) = f (ℓ k z)
  cut : ∀ {R : Type} [CommRing R] [IsCNL R] [PComplete p R] (J : Ideal R) (z : B R),
    (∀ k, ℓ k z ∈ J) ↔ ∃ u, z - ι (inc R G u) ∈ J.map (ι.comp (algebraMap R _))
  pure : ∀ {R : Type} [CommRing R] [IsCNL R] [PComplete p R] (J : Ideal R) (θ : 𝔸 R G), ι θ ∈ J.map (ι.comp (algebraMap R _)) → θ ∈ J.map (algebraMap R _)

theorem nonempty_gauss [IsFiniteZpModule p G] : Nonempty (Gauss p G) := by
  obtain ⟨Λ, X, h⟩ := BoundaryRing₂.hasHull G
  refine ⟨{
    Λ := Λ × ℤ, B := fun R _ _ _ => (X (𝕆 R)).B, ι := (X _).ι, ℓ := fun k => (BoundaryRing₂.laurentCoeffAddHom₂ k.2).comp (((X _).ℓ k.1).comp (X _).neg), unit := ?_, nat := ?_, cut := (X _).cut
    pure := fun J θ m => (X _).r_ι θ ▸ (X _).pure m }⟩
  · intro R _ _ _ θ h z
    rw [← notMem_maximalIdeal, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (PComplete.mem_maximalIdeal p _)), notMem_maximalIdeal]
    exact (X _).unit θ h
  · intro R R' _ _ _ _ _ _ f _
    obtain ⟨g, -, a, b, c⟩ := h (𝕆.map f) inferInstance
    have e (x : 𝔸 R G) : inc R' G (BoundaryRing₂.pos (measureRingMap f x)) = measureRingMap f (inc R G (BoundaryRing₂.pos x)) := BoundaryRing₂.eq_of_forall_cf_eq (by simp [BoundaryRing₂.cf_amap_eq_map_cf, BoundaryRing₂.cf_inc_eq_ite, BoundaryRing₂.coeff_pos, apply_ite f])
    have n (z) : (X _).neg (g z) = g ((X _).neg z) := by unfold measureRingMap at e; simp [BoundaryRing₂.Hull.neg, a, b, e]
    exact ⟨g, a, fun k z => by simp [n, c]⟩

end ArtinAllFields.EF.MC

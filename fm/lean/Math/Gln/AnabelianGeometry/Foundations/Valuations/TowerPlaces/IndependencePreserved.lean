import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.BasisExpansion

noncomputable section

namespace PadicSections
namespace G

theorem coeff_eq_zero_of_sum_algebraMap_mul_eq_zero {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    (hB : IsBaseChangeFunctionField k L A F) {m : ℕ} (e : Fin m → A) (he : LinearIndependent k e) (ℓ : Fin m → L)
    (h0 : ∑ j, algebraMap A F (e j) * algebraMap L F (ℓ j) = 0) : ∀ j, ℓ j = 0 := by
  obtain ⟨s, lam, d, hlam, hd⟩ := exists_linearIndependent_expansion (k := k) ℓ
  have hsum : ∑ γ, (∑ j, d j γ • e j) • algebraMap L F (lam γ) = 0 := by
    rw [← h0]
    simp only [hd, map_sum, Finset.mul_sum, Finset.sum_mul, Algebra.smul_def, map_mul,
      hB.2.2.2.2.1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA := (Fintype.linearIndependent_iff.1 (hB.2.2.2.2.2.1 (Fin s) lam hlam)) _ hsum
  have hdj : ∀ j γ, d j γ = 0 := fun j γ =>
    (Fintype.linearIndependent_iff.1 he) (fun j => d j γ) (hA γ) j
  intro j
  rw [hd j]
  simp [hdj]

theorem linearIndependent_over_tower_image {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    [Field AA] [Algebra F AA] (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA)
    (halg : Algebra.IsAlgebraic F AA) (hIoD : EmbeddedLayerLinearlyDisjoint) (T : IntermediateField L A)
    (M : IntermediateField F AA) (io : T →+* M)
    (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (m : ℕ) (e : Fin m → A) (he : LinearIndependent k e) (z : Fin m → T)
    (h0 : ∑ j, algebraMap F M (algebraMap A F (e j)) * io (z j) = 0) : ∀ j, z j = 0 := by
  obtain ⟨r, t, ℓ, ht, hz⟩ := exists_linearIndependent_expansion (k := L) z
  set ι : T →+* AA := (algebraMap M AA).comp io
  have hι : ∀ a : L, ι (algebraMap L T a) = algebraMap F AA (algebraMap L F a) := fun a => by
    simp only [ι, RingHom.comp_apply, hio]
    rfl
  have hind := hIoD k L A F AA hB hAA halg T ι hι (Fin r) t ht
  set f : Fin r → F := fun β => ∑ j, algebraMap A F (e j) * algebraMap L F (ℓ j β)
  have hf : ∑ β, f β • ι (t β) = 0 := by
    have := congrArg (algebraMap M AA) h0
    rw [map_zero] at this
    rw [← this]
    have hMA : ∀ x : F, (algebraMap M AA) (algebraMap F M x) = algebraMap F AA x := fun _ => rfl
    simp only [f, hz, map_sum, map_mul, Finset.sum_mul, Algebra.smul_def, Finset.mul_sum, ι,
      RingHom.comp_apply, hio, hMA]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hf0 := (Fintype.linearIndependent_iff.1 hind) f hf
  have hl : ∀ j β, ℓ j β = 0 := fun j β =>
    coeff_eq_zero_of_sum_algebraMap_mul_eq_zero hB e he (fun j => ℓ j β) (hf0 β) j
  intro j
  rw [hz j]
  simp [hl]

end G
end PadicSections

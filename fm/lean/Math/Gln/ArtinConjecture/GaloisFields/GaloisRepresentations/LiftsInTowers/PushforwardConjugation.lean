import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.RamifiedPrimes
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem tower_fd {p' : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p' T T' Fs F0 m t) (h0 : FiniteDimensional ℚ F0) : ∀ i ≤ m, FiniteDimensional ℚ (t i) := by
  intro i hi
  rcases i with _ | i
  · rw [h.1]; exact h0
  · exact (h.2 i (by omega)).1.2.1

theorem mem_decomposition_of_mem_inertia₇ {g : AbsGaloisRat} {P : Ideal Zb} (hg : g ∈ Ine P) : g ∈ DecompositionGroupAt P := Ideal.inertia_le_stabilizer P hg

theorem lat_push {p : ℕ} [Fact p.Prime] {n : ℕ} {E : LocalLiftingRing.Cf p} (k : Fld) (P : Ideal Zb) (r : AbsGaloisRat → GL (Fin n) (LocalLiftingRing.OE E)) :
    Lat k P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r) := by
  refine ⟨1, fun g _ => ?_⟩
  simp only [one_mul, inv_one, mul_one]
  ext i j; rfl

theorem chi_one (δ : Qb) : chi δ 1 = 1 := by simp [chi]

theorem chi_fix {δ : Qb} {g : AbsGaloisRat} (h : g δ = δ) : chi δ g = 1 := by simp [chi, h]

theorem push_conj {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r : AbsGaloisRat → GL (Fin n) A}
    {g σ h : AbsGaloisRat} (e : r g = r σ * r h * (r σ)⁻¹) : LocalLiftingRing.push f r g = LocalLiftingRing.push f r σ * LocalLiftingRing.push f r h * (LocalLiftingRing.push f r σ)⁻¹ := by
  simp only [LocalLiftingRing.push, e, map_mul, map_inv]

end ArtinGaloisProofs.B3pre2

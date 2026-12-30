import Mathlib
namespace ArtinAllFields.EF.RankInduction₂.Ex
open IsLocalRing
variable {A T B H : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing H]

structure IsNbhd [IsLocalRing B] (ι : A →+* T) (N 𝔮 : Ideal T) (ρ : A →+* B) (π : B →+* H) (g : T →+* H) : Prop where
  prime : 𝔮.IsPrime
  comm : ∀ a, g (ι a) = π (ρ a)
  surj : Function.Surjective π
  flat : ρ.Flat
  max : (𝔮.comap ι).map ρ = maximalIdeal B
  unit : ∀ t, IsUnit (g t) ↔ t ∉ 𝔮
  ker : ∀ t ∈ N, g t = 0
  flat' : (Ideal.Quotient.lift N g ker).Flat
  res : ∀ h, ∃ a, ∃ b ∉ 𝔮, ¬ IsUnit (g b * h - g a)
  loc : ∃ (m : ℕ) (x : Fin m → B) (t : Fin m → T), ∑ i, π (x i) * g (t i) = 1 ∧ ∀ (C : Type) [CommRing C] (π' : B →+* C) (g' : T →+* C),
    (∀ a, g' (ι a) = π' (ρ a)) → N ≤ RingHom.ker g' → ∀ s y, g s = π y → (∑ i, π' (x i) * g' (t i)) * (g' s - π' y) = 0

def germ (π : B →+* H) (g : T →+* H) (J : Ideal T) : Ideal B := (J.map g).comap π

end ArtinAllFields.EF.RankInduction₂.Ex

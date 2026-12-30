import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.Evaluation
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
open ArtinSoluble Gal RankInduction₂ Filter
open MC (𝕆)
open scoped Classical TensorProduct MC An

section
variable {O T T' I ι : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} [CommRing T] [CommRing T'] [Fintype ι] {φ : T →+* T'} {n d q : T'} {s : T} {a : ι → T} {β : ι → T'}

def frac (E : Scal O) (x y : 𝕆 E.Λ) : E.W := 1 ⊗ₜ (algebraMap _ (FractionRing (𝕆 E.Λ)) x * Ring.inverse (algebraMap _ (FractionRing (𝕆 E.Λ)) y))

theorem mem_sum {𝓡 : Submodule E.κ (I → E.W)} (r : ι → R) {g : ι → I → E.W} (h : ∀ j, g j ∈ 𝓡) : OrdinaryEigenvalueData.CoordinatesMem 𝓡 fun χ => ∑ j, r j ⊗ₜ[E.κ] g j χ := fun l => by
  convert 𝓡.sum_mem (t := .univ) fun j _ => 𝓡.smul_mem (l (r j)) (h j) using 1
  funext χ; simp

theorem sum_frac (V : T' →+* R ⊗[E.κ] E.W) (v : T → 𝕆 E.Λ) (hV : ∀ x, V (φ x) = GenericTwists.inW R (v x)) {r : ι → R} (hβ : ∀ i, V (β i) = r i ⊗ₜ 1) (hs : φ s = d * q)
    (ha : n * q = ∑ i, β i * φ (a i)) (ne : v s ≠ 0) (u : T') : (∑ j, r j ⊗ₜ[E.κ] frac E (v (a j)) (v s)) * V (u * d) = V (u * n) := by
  have un := ((map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (𝕆 E.Λ)))).2 ne).isUnit
  have := GreenLemma.ThickeningCoordinates.sum_coord V hs ha (by rw [hV]; exact (GreenLemma.ThickeningCoordinates.isUnit_inW_iff_ne_zero _).2 ne) (t := fun j => 1 ⊗ₜ frac E (v (a j)) (v s)) fun j => by
    simp only [hV, GenericTwists.inW_eq_tmul, frac, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Ring.inverse_mul_cancel_right _ _ un]
  simp only [hβ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  rw [V.map_mul, V.map_mul, ← this, mul_left_comm]
end

variable {p : ℕ} [Fact p.Prime] {O ι Λ : Type} [CommRing O] [IsScal p O] [Fintype ι] {D : Setting p} {k : Kind O D} {u : DistinguishedWildPrimes D} (σ : Site k u) {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  [CharZero E.Λ] [PComplete p E.Λ] [Module.Finite O E.Λ] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra E.Λ Λ] [Module.Finite E.Λ Λ] [Module.Free E.Λ Λ] [IsLocalHom (algebraMap E.Λ Λ)]

theorem exists_mem (out : Λ →ₐ[E.Λ] R) {𝓡 : Submodule E.κ ((σ.𝒯.G →* Oˣ) → E.W)} {s : MC.𝔸 E.Λ σ.𝒯.G} {a : ι → MC.𝔸 E.Λ σ.𝒯.G} {β : ι → Λ} {n d q : MC.𝔸 Λ σ.𝒯.G} (ne : s ≠ 0)
    (hs : MC.measureRingMap (algebraMap E.Λ Λ) s = d * q) (ha : n * q = ∑ i, algebraMap (𝕆 Λ) _ (algebraMap Λ _ (β i)) * MC.measureRingMap (algebraMap E.Λ Λ) (a i)) (w : MC.𝔸 Λ σ.𝒯.G)
    (mem : ∀ j, (fun χ => frac E (MC.evAt ((Units.map (algebraMap O E.Λ).toMonoidHom).comp χ) (a j)) (MC.evAt ((Units.map (algebraMap O E.Λ).toMonoidHom).comp χ) s)) ∈ 𝓡) :
    ∃ F, OrdinaryEigenvalueData.CoordinatesMem 𝓡 F ∧ ∀ᶠ χ in σ.generic,
      F χ * (integ (E := E) (out ∘ meas (w * d)) fun g => algebraMap O R (χ g)) = integ (E := E) (out ∘ meas (w * n)) fun g => algebraMap O R (χ g) := by
  refine ⟨_, mem_sum (fun j => out (β j)) mem, ?_⟩
  filter_upwards [GreenLemma.ThickeningCoordinates.generic_ne σ one_ne_zero, GreenLemma.ThickeningCoordinates.generic_evAt σ ne] with χ h ne
  obtain ⟨V, x, y, z⟩ := GreenLemma.ThickeningCoordinates.exists_ev (p := p) (E := E) (R := R) out.toRingHom out.commutes (h.1.map (algebraMap O E.Λ))
  replace x (θ : MC.𝔸 Λ σ.𝒯.G) : (integ (E := E) (out ∘ meas θ) fun g => algebraMap O R (χ g)) = V θ := x θ
  rw [x, x]
  exact sum_frac V _ z (fun i => y (β i)) hs ha ne w

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates

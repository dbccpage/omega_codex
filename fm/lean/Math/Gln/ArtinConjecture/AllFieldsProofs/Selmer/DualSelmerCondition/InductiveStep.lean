import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.QuotientLayers
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.ZeroRing
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.FiniteLayers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerFiniteLayers
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.EventuallyVersal

theorem layer_dualSelmerCondition {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {S₀ S : F.Lev} {y : Arc p n}
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (R ⧸ maximalIdeal R)]
    (f : R →+* Kb p) [IsLocalHom f] (J : PowerSeries (ZMod p) →+* R ⧸ RingHom.ker f)
    (hJ : ∀ Y a, f a = PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) Y →
      J Y = Ideal.Quotient.mk _ a)
    (aX : R) (haX : f aX = PowerSeries.X) (P : Sol F n R)
    (hP : ∀ (h : F.G) i k, f (P.x h i k) = PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (y ↑h i k))
    (m : ℕ) (hm : ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R]
      (ι : PowerSeries (ZMod p) →+* R), IsLocalHom ι → ∀ b : Base F n R, (∀ g, b.ρ g = (y ↑g).map ι) →
      DualSelmerCondition S b S₀ (ι PowerSeries.X ^ m))
    (N : ℕ) (hN : 0 < N) :
    DualSelmerCondition S ((Base.of (P.map (Ideal.Quotient.mk (RingHom.ker f)))).map
      (Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N))) S₀
      (Ideal.Quotient.mk _ (J PowerSeries.X ^ m)) := by
  haveI := layer_local f N hN
  haveI := layer_finite f N
  have hιl := layer_isLocalHom f J hJ aX haX N hN
  have key : ∀ h : F.G, ((Base.of (P.map (Ideal.Quotient.mk (RingHom.ker f)))).map
      (Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N))).ρ h =
      (y ↑h).map ((Ideal.Quotient.mk
        (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal R) ^ N)).comp J) := by
    intro h
    rw [base_rho]
    exact map_eq_map _ _ _ _ (fun i k => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hJ _ _ (hP h i k)])
  have := hm _ _ hιl _ key
  rw [map_pow]
  exact this

end ArtinAllFieldsProofs.DualSelmerFiniteLayers

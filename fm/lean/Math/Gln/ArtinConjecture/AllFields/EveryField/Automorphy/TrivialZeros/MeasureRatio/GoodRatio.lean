import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrderDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.BanachPoint
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.FractionValues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.GermSubalgebra
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ} (c : Test σ P i b) (ok : Ok C k)
include ok

variable (R 𝔈) in
theorem exists_ring : ∃ 𝒢 : Subalgebra R ((σ.𝒯.G →* Oˣ) → R ⊗[N.E.κ] N.E.W), (∀ F, F ∈ 𝒢 ↔ OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) F) ∧ ∀ F ∈ 𝒢, ∀ F', F =ᶠ[σ.generic] F' → F' ∈ 𝒢 :=
  PtRing.exists_ring_aux R 𝔈 c

theorem exists_pt {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra N.E.Λ Λ] [Module.Finite N.E.Λ Λ] [Module.Free N.E.Λ Λ] [Algebra (L.Loc.Z2 p) Λ]
    (z2 : ∀ a : L.Loc.Z2 p, ∃ a' : N.Λ, algebraMap _ Λ a = algebraMap N.E.Λ Λ a' ∧ a'.1 = algebraMap (PadicAlgCl p) C a.1) (out : Λ →ₐ[N.E.Λ] R)
    (e : Λ →+* N.Λ) [IsLocalHom e] (nil : ∀ a, IsNilpotent (a - algebraMap N.E.Λ Λ (e a))) (M : L.Loc.Model 𝔈 σ.v.K) {φ : GL (Fin (n + 1)) σ.v.K → Λ}
    (cont : EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) φ) (ω : Λˣ) :
    ∃ (x : An.BanachAlgebraPoint p Λ C) (r : x.A →A[C] C), Module.Finite C x.A ∧ (∀ a : N.Λ, x.baseRingHom₂ (algebraMap N.E.Λ Λ a) = algebraMap C _ a) ∧ (∀ a, r (x.ι a) = P.ι (MC.𝕆.map e a)) ∧
      ∀ Θ Θ' f f', σ.𝒯.an.Continues M k.t b φ ω Θ x f → σ.𝒯.an.Continues M k.t b φ ω Θ' x f' → (c.first → f c.γ.χ = 0 ∧ f' c.γ.χ = 0) →
        ¬ PowerSeries.X ^ (c.first.toNat + 1) ∣ c.γ.jet (r ∘ f') → ∃ F, OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) F ∧ ∀ᶠ χ in σ.generic,
          F χ * (integ (E := N.E) (out ∘ meas Θ') fun g => algebraMap O R (χ g)) = integ (E := N.E) (out ∘ meas Θ) fun g => algebraMap O R (χ g) := by
  have sec (a : N.Λ) : e (algebraMap N.E.Λ Λ a) = a := by
    have := nil (algebraMap N.E.Λ Λ a)
    rw [← map_sub, IsNilpotent.map_iff (FaithfulSMul.algebraMap_injective N.E.Λ Λ)] at this
    exact (sub_eq_zero.1 this.eq_zero).symm
  have : IsLocalHom (algebraMap N.E.Λ Λ) := ⟨fun a u => sec a ▸ u.map e⟩
  have th := OverconvergentCoordinates.thick_of sec nil
  have β := Module.Free.chooseBasis N.E.Λ Λ
  obtain ⟨x, r, fin, sca, res, lies⟩ := OverconvergentCoordinates.exists_banachPoint (Λ := N.Λ) th β P.point (by simpa only [P.ι_eq] using z2)
  refine ⟨x, r, fin, by simpa only [P.ι_eq] using sca, res, fun Θ Θ' f f' h h' van ord => ?_⟩
  obtain ⟨⟨⟨m₀⟩, -⟩⟩ := An.Two.nonempty N.Λ σ.𝒯.ℓ_eq
  obtain ⟨⟨⟨m⟩, -⟩⟩ := An.Two.nonempty Λ σ.𝒯.ℓ_eq
  obtain ⟨w, θ, θ', rfl, rfl, pr⟩ := OverconvergentCoordinates.exists_pair c.rigid cont h h' m
  obtain ⟨s, a, q, good, ne, hs, ha⟩ := OverconvergentCoordinates.exists_coords th β lies m₀ m pr c.γ van ord
  exact OverconvergentCoordinates.exists_mem (E := N.E) σ out ne hs ha w fun j => Submodule.subset_span ⟨m₀, a j, s, good j, .of_forall fun _ => rfl⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio

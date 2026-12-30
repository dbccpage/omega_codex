import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Runge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
noncomputable section
open scoped Classical Matrix PowerSeries BoundedContinuousFunction
namespace ArtinAllFields.EF.Companions₂.HyperplaneSections
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip)
open An (HolOn)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ I R : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ} [Fintype I] [NormedCommRing R] [NormedAlgebra C R] [CompleteSpace R] [IsUltrametricDist R]

theorem cancel {ι : Λ →+* C} (pt : IsPoint ι) (inj : Function.Injective ι) {e : 𝒯.E.𝔸 Λ} (o : e.IsOver) (ne : e ≠ 0) {f : I → Chars 𝒯.G C → C}
    (hf : ∀ i, HolOn (𝒯.hyp t C m) (f i)) {x : I → Chars 𝒯.G C → R} (hx : ∀ i, 𝒯.E.HolNear (x i))
    (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, 𝒯.E.val ι e y.2 • ∑ i, f i y.2 • x i y.2 = 0) : ∀ᶠ y in 𝒯.far 𝔈 t C m, ∑ i, f i y.2 • x i y.2 = 0 := by
  let _ : NormedAlgebra ℚ_[p] C := open scoped ArtinAllFields.EF.An.Runge ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux in inferInstance
  refine LocalAtP.TrivialZeros₂.FarTwistPeriods.Layer.cancel (fun k => ?_) (𝒯.E.overFun_val (C := C) pt o).1 (fun ζ δ k => ne (𝒯.E.eq_zero pt ζ inj o δ k)) hf hx h
  have a := Multivectors.AnalyticCoordinates.card_cmType K t
  rw [k, Finset.card_univ, AlgHom.card] at a
  exact (Nat.div_lt_self Module.finrank_pos one_lt_two).ne' a

end ArtinAllFields.EF.Companions₂.HyperplaneSections

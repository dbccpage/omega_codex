import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Main
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.PeriodKirillovLinearity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.Invariance
open scoped ComplexConjugate
namespace ArtinSoluble.X.A12.Unr.KirillovProductAdditiveLeft
open ArtinGalois.EllipticWhittakerLocal (kirD)
variable {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {m : ℕ} {σ : LocalCorrespondence.Irr x (m + 1)}

theorem lin (o : ArtinSoluble.X.Kir.Ok (v := x.v) (σ.Wh D.ψ)) (gen : σ.Generic) {X Y} (hX : X ∈ σ.Wh D.ψ) (hY : Y ∈ σ.Wh D.ψ) (c : ℂ) :
    X + c • Y ∈ σ.Wh D.ψ ∧ ∀ Z ∈ σ.Wh D.ψ, kirD D (X + c • Y) Z = kirD D X Z + c * kirD D Y Z := by
  obtain ⟨κ, -, hκ⟩ := ArtinSoluble.X.Kir.kirillovProduct_eq_mul_innerProduct D m
  obtain ⟨Λ, B, -, e, hB, -⟩ := o.form gen
  rw [e] at hX hY ⊢
  obtain ⟨a, rfl⟩ := hX
  obtain ⟨b, rfl⟩ := hY
  have s : (fun g => Λ (σ.π g a)) + c • (fun g => Λ (σ.π g b)) = fun g => Λ (σ.π g (a + c • b)) := by ext; simp
  refine ⟨⟨a + c • b, s.symm⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  beta_reduce
  rw [s, hκ, hκ, hκ, hB, hB, hB]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem main (o : ArtinSoluble.X.Kir.Ok (v := x.v) (σ.Wh D.ψ)) (gen : σ.Generic) :
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, ∀ a, kirD D (fun b => X (b * a)) (fun b => Y (b * a)) = kirD D X Y) ∧
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, kirD D Y X = conj (kirD D X Y)) ∧
    (∀ X ∈ σ.Wh D.ψ, ∀ Y ∈ σ.Wh D.ψ, (∀ Z ∈ σ.Wh D.ψ, kirD D X Z = kirD D Y Z) → X = Y) ∧
    ∀ X ∈ σ.Wh D.ψ, X ≠ 0 → kirD D X X ≠ 0 := by
  obtain ⟨κ, κ0, hκ⟩ := ArtinSoluble.X.Kir.kirillovProduct_eq_mul_innerProduct D m
  have z (X) (hX : X ∈ σ.Wh D.ψ) (h : kirD D X X = 0) : X = 0 :=
    o.zero X hX ((mul_eq_zero.1 ((hκ X X).symm.trans h)).resolve_left κ0)
  refine ⟨fun X hX Y hY a => ?_, fun X _ Y _ => ArtinGaloisProofs.KirillovFormInvariance.hermitian_kirD_swap_eq_conj D X Y, fun X hX Y hY h => ?_,
    fun X hX => mt (z X hX)⟩
  · rw [hκ, hκ]; exact congrArg (κ * ·) (o.inv X hX Y hY a)
  · obtain ⟨mem, e⟩ := lin o gen hX hY (-1)
    have := z _ mem (by rw [e _ mem, h _ mem]; ring)
    rwa [neg_one_smul, add_neg_eq_zero] at this

theorem kirillovFormInvariant_holds : ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.KirillovFormInvariant := by
  intro _ _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc _ g n O _
  refine ⟨0, fun κ _ Tw _ S _ v _ h i τ π _ φ σ _ hL => ?_⟩
  obtain ⟨gen, o⟩ := ArtinSoluble.X.Kir.generic_and_ok_of_loc hL
  exact main (o (g.Qi v h).Dx) gen

theorem kirillovProductAdditiveLeft_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodKirillovAdditivity.KirillovProductAdditiveLeft := by
  intro _ _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc _ g n O _
  refine ⟨0, fun κ _ Tw _ S _ v _ h i τ π _ φ σ _ hL X hX Y hY Z hZ c => ?_⟩
  obtain ⟨gen, o⟩ := ArtinSoluble.X.Kir.generic_and_ok_of_loc hL
  exact (lin (o (g.Qi v h).Dx) gen hX hY c).2 Z hZ
end ArtinSoluble.X.A12.Unr.KirillovProductAdditiveLeft

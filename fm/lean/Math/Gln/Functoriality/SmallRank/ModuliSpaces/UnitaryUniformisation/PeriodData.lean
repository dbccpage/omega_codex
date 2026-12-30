import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ThetaCocycle
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open scoped TensorProduct
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
open MiddleDegreeVanishing
noncomputable section
namespace UniformisedCompactification
namespace TangentBasisChart
theorem lie_equiv {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (t : Hom X Y) [IsIso (Hom.m t)] (d : X.Lie)
    (e : Y.Lie) : ∃ D : d.V ≃ₗ[R] e.V, Lie.IsDifferentialOf d e t (D : d.V →ₗ[R] e.V) := by
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t
  obtain ⟨A, hA, -⟩ := _root_.UnitaryShimuraModels.lieD_holds R g g X Y d e t
  obtain ⟨B, hB, -⟩ := _root_.UnitaryShimuraModels.lieD_holds R g g Y X e d ι
  have h1 : Hom.comp ι t = 1 • Hom.id X := by
    rw [one_nsmul]
    exact Hom.ext' (by rw [Hom.comp_m, hι]; exact IsIso.hom_inv_id _)
  have h2 : Hom.comp t ι = 1 • Hom.id Y := by
    rw [one_nsmul]
    exact Hom.ext' (by rw [Hom.comp_m, hι]; exact IsIso.inv_hom_id _)
  have e1 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds d e t ι 1 A B hA hB h1
  have e2 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds e d ι t 1 B A hB hA h2
  rw [one_nsmul] at e1 e2
  exact ⟨LinearEquiv.ofLinearMap A B e2 e1, hA⟩
theorem tan_basis {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {ψ : T →+* T'}
    {a : X₁.A ⟶ X.A} (hb : _root_.UnitaryShimuraModels.AbS.IsBC ψ X X₁ a) (d : X.Lie) (d₁ : X₁.Lie) {n : ℕ}
    (f : Module.Basis (Fin n) T d.V) : ∃ b : Module.Basis (Fin n) T' d₁.V, _root_.UnitaryShimuraModels.IsTangentBaseChange ψ d d₁ a f b := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d₁
  refine ⟨(Algebra.TensorProduct.basis T' f).map e, _root_.UnitaryShimuraModels.Om.tangentBaseChange_iff_forall.2 fun j => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact h1 (f j)
theorem chart_point_isLevelImageBy {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (a : ω.I)
    {χ : Γ(S.X, ω.U a) →+* ℂ} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : v.X.A ⟶ (o.u a).X.A} (hBC : (o.u a).IsNaiveObjectBaseChange₃ χ v g)
    {ψ : R →+* ℂ} {s : 𝓞 k →+* ℂ} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D s} {ob : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} (hl : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p ob)
    (hpt : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt ψ ob) :
    χ.comp (o.str a) = ψ ∧ ∃ t, MiddleDegreeVanishing.SG.IsLevelImageBy i p v t := by
  have e1 : S.pt (χ.comp (o.str a)) v = S.pt ψ ob := by
    rw [S.pt_bc (o.str a) χ (o.u a) v g hBC, ← o.hu a, hpt]
  have e2 : χ.comp (o.str a) = ψ := by
    have h := congrArg (· ≫ S.π) e1
    simp only [S.pt_over] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  refine ⟨e2, ?_⟩
  rw [e2] at e1
  obtain ⟨θ, hθ⟩ := (S.pt_iff ψ v ob).1 e1
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := hl
  exact ⟨_, MiddleDegreeVanishing.SG.GenericFibrePointData.isLevelImageBy_comp_inv₂ hθ hι hϑ⟩
end TangentBasisChart
theorem phiData : PhiData := by
  intro F _ _ _ c i R _ s₀ ψ S ω o a y Z x p ob hy hf hl hU hc
  have hχ : y = specMapOfRingHom₂ (_root_.UnitaryShimuraModels.Om.ev y (ω.U a) hy) ≫ (ω.aff a).fromSpec :=
    (_root_.UnitaryShimuraModels.Om.ev_spec y (ω.aff a) hy).symm
  generalize _root_.UnitaryShimuraModels.Om.ev y (ω.U a) hy = χ at hχ
  obtain ⟨v, g, hbc⟩ := (MiddleDegreeVanishing.SG.objectBaseChange_of_baseChange _root_.UnitaryShimuraModels.bcEx_holds _root_.UnitaryShimuraModels.bcHom_holds c.k c.D _ ℂ χ).1 i (o.u a)
  have hpt : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt ψ ob := by
    rw [← hc, hχ, Category.assoc]
  obtain ⟨hcomp, t, ht⟩ := TangentBasisChart.chart_point_isLevelImageBy o a hbc hl hpt
  obtain ⟨⟨e₁⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ c.D.g v.X
  obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ c.D.g p.X
  obtain ⟨bs, hbs⟩ := TangentBasisChart.tan_basis hbc.1 (o.d a) e₁ (o.f a)
  obtain ⟨Γ, e, jR, hu, hJ, hL, hG, hη⟩ := hU
  obtain ⟨ℓ, hℓ⟩ := UnitarySimilitudeShimura.un0.1 c.D.g p.X d Γ e hu
  have := ht.1
  obtain ⟨Dt, hD⟩ := TangentBasisChart.lie_equiv t d e₁
  exact ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, hχ, hcomp, hbc, hbs, ht, hu, hJ, hL, hG, hη, hℓ, hD⟩
end UniformisedCompactification

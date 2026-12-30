import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.Level
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}
  [IsScalarTower B.F₀ K Qb] {π : Z.Form} {g : P → GQ} {Λ : ∀ v, Line (𝒦 v) N} {η : ∀ v, Fin N → (𝒦 v)ˣ →* ℂ_[p]ˣ}
  {ω : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} {W : Basic} (hπ : Fam.IsBasic B W π) (hX : X.Along g) (wt : ArtinGalois.Z.HasWeights₂ π K fun _ => 𝒱.wt)
  (par : ∀ v, IsPar B π (g v) (η v)) (sph : ∀ v, (Λ v).IsSph (η v) (ω v)) {e : ℕ} (toral : ∀ v, Fam.ToralAt π v e)
include hπ hX wt par sph toral

theorem hasSph_of_isPar (v : P) : HasSph X 𝒱 π (Λ v) (ω v) :=
  (LocalComponents.exists_cuspClassData_isMult hπ hX wt par toral).elim fun C M => LocalComponents.hasSph C (M v) (sph v)

theorem exists_line_class (fin : S.Finite) (ne : (S ∩ tame p K).Nonempty) (unr : ∀ v ∉ above p S, π.Unr v) :
    ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (ϰ : U →* ℂ_[p]ˣ) (θ : _), Fits X 𝒱 hU ϰ S Λ ∧ ClassOf X hU ϰ π θ ∧
      ¬ Exact (X.level 𝒱 hU ϰ).IsCo θ := by
  obtain ⟨C, M⟩ := LocalComponents.exists_cuspClassData_isMult hπ hX wt par toral
  obtain ⟨x, x0, h⟩ := LocalComponents.exists_new C M sph unr .univ
  obtain ⟨U, hU, ϰ, fit, eig⟩ := LocalComponents.exists_fits C fin ne h
  obtain ⟨θ, h⟩ := LocalComponents.exists_class (hU := hU) C fit.std.le fit.std.smooth x0 eig
  exact ⟨U, hU, ϰ, θ, fit, h⟩

end ArtinSoluble.L.Multivectors

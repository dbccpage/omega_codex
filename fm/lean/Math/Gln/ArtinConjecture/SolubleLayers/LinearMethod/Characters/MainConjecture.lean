import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GroupRingUnit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.OmegaBranch
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LevelDescent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EulerWideLevelZetaForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

omit [IsDomain W] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] in
theorem Big.mono {E E' : PField p} (h : Big E' W) (le : E ≤ E') : Big E W := by
  have : Rec.CompletedUnramifiedField p E ≤ Rec.CompletedUnramifiedField p E' := closure_mono (Subring.closure_mono fun x => Or.imp_left fun ⟨τ, a, e⟩ => by
    letI := (IntermediateField.inclusion le).toAlgebra
    have : IsScalarTower ℚ_[p] E E' := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic E E' := .tower_top (K := ℚ_[p]) E
    obtain ⟨σ, rfl⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := E') τ
    exact ⟨σ, _, e⟩)
  exact fun c => h fun m => ⟨c m, this (c m).2.1, (c m).2.2⟩

namespace Places

theorem HasForms.descend (hF : P.HasForms W z t u) (hK : Ground B K) (hω : IsBranch ω) {U} (hU : IsLevel K.toSubgroup U)
    (h : ∀ T, Wide (halfSystemType B t) K T → U ⊆ T → Z.UnrOut T ω → P.Prim T W → P.Holds W T z t u ω) (hS : IsLevel K S) (un : Z.UnrOut S ω) :
    P.Holds W S z t u ω := by
  obtain ⟨T, k, hT, r⟩ := P.exists_wide z t W u hK hω un hS
  obtain ⟨T', k', am, pr⟩ := P.exists_prim W hK (hT.level.union hU.1)
  obtain ⟨k₁, k₂⟩ := Set.union_subset_iff.1 k'
  exact r ((h T' (wide_mono hT am.level k₁) k₂ (fun w n => un w fun m => n (k₁ (k m))) pr).of_chain hK hω
    (fun w n => un w fun m => n (k m)) hF hT (am.chain hT.level k₁))

end Places

end ArtinSoluble.L.CharacterCase

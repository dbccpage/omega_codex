import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.MainConjecture
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Characters.GlobalVectors
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

namespace Places

variable (P t) in
theorem holds_one (hK : Ground B K) (hz : IsStd B z) : ∃ (E : PField p) (_ : FiniteDimensional ℚ_[p] E) (u : WeightSign B),
    ∀ (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W], Big E W →
      Small B W → P.HasForms W z t u ∧ ∀ T, IsLevel K T → P.Holds W T z t u 1 := by
  choose L E fin u le h using fun t => P.exists_vectors t hK hz
  refine ⟨⨆ t, E t, inferInstance, u t, fun W _ _ _ _ _ _ _ hW sm => ?_⟩
  have big t := hW.mono (le_iSup E t)
  have hF t := (h t).hasForms hK (le t) (big t)
  obtain ⟨U, hU, r⟩ := exists_holds hK (fun v => (big t).mono (le t v)) sm hF t
  exact ⟨hF t, fun T hT => (hF t).descend hK isBranch_one hU (fun T a b _ => r T a b) hT fun _ _ _ _ => rfl⟩

end Places

theorem mainConj (hz : IsStd B z) : CharacterMainConjecture B z := by
  intro K hK P t ω hω
  obtain ⟨K', P', hK', r⟩ := P.exists_branch hK hω
  obtain ⟨E, _, u, h⟩ := P.holds_one t hK hz
  obtain ⟨E', _, u', h'⟩ := P'.holds_one t hK' hz
  refine ⟨E ⊔ E', inferInstance, u, fun W _ _ _ _ _ _ _ hW sm S hS un => ?_⟩
  obtain ⟨hF, h⟩ := h W (hW.mono le_sup_left) sm
  exact hF.descend hK hω hS (fun T hT _ un pr => r W z t u u' T hF hT un pr (h T hT.level) ((h' W (hW.mono le_sup_right) sm).2 T)) hS un

end ArtinSoluble.L.CharacterCase

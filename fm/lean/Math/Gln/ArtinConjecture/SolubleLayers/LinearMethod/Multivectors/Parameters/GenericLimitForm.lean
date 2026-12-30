import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.LimitCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {π : ℕ → Z.Form}
  {S₀ : Set (Place p)} {O : Coef p} {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C]

structure Jet.IsOne {h : IsLim B W L π S₀ O} (J : Jet h.forms ℂ_[p] C) : Prop where
  ι : J.ι = (algebraMap (Ultra ℂ_[p]) C).comp O.WW.subtype
  has : ∀ s a x, J.Has s a ↔ ∃ b, Ultra.HasLim (s x) b ∧ algebraMap _ C b = a
  lim : ∀ x v i u, Tendsto (fun m => (J.η' x m v i u : ℂ_[p])) NatHyperfilter (𝓝 (J.η v i u))
  cen : J.ϰ = Fam.cen B L π
  prod : ∀ v u, ∏ i, J.η v i u = B.comp v.emb (Fam.cen B L π) u
  unram : ∀ v, ∃ i, ∀ x m, ∀ j ≠ i, Unram (J.η' x m v j)

variable (p C) in
def Par.limit {X : Type} (x : X) (h : ∀ y, y = x) : Limit p X C where
  Has s a := ∃ b, Ultra.HasLim (s x) b ∧ algebraMap _ C b = a
  const c := ⟨_, .const c, (IsScalarTower.algebraMap_apply ..).symm⟩
  add := by rintro _ _ _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, a.add b, map_add ..⟩
  mul := by rintro _ _ _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, a.mul b, map_mul ..⟩
  bdd := fun ⟨_, a, _⟩ y => h y ▸ a.1
  bound := ⟨1, by rintro _ _ r ⟨_, a, rfl⟩ k; simpa using a.norm_le (k x)⟩
  closed {s} k := ((Limit.one p).closed (s := fun _ => s x) fun ε ε0 =>
    let ⟨t, _, ⟨b, l, _⟩, c⟩ := k ε ε0; ⟨fun _ => t x, b, l, fun _ => c x⟩).elim fun b l => ⟨_, b, l, rfl⟩

theorem Par.map_val {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
    (E : Edge p G) {ι : Λ →+* Ultra ℂ_[p]} (h : IsPoint ι) (Θ : E.𝔸 Λ) (χ : Chars G ℂ_[p]) :
    algebraMap _ C (E.val ι Θ χ) = E.val ((algebraMap _ C).comp ι) Θ χ := by
  unfold Edge.val Bdry.val
  split_ifs
  · rw [(algebraMap_isometry (Ultra ℂ_[p]) C).isClosedEmbedding.map_tsum]
    exact tsum_congr fun k => (map_smul (IsScalarTower.toAlgHom ℂ_[p] (Ultra ℂ_[p]) C) ..).trans
      (congrArg _ (h.map_ev (p := p) _ (continuous_algebraMap (Ultra ℂ_[p]) C) ..))
  · exact map_zero _

end ArtinSoluble.L.Multivectors

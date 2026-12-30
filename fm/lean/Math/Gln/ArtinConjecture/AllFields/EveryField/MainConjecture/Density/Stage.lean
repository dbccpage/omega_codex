import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.StageCharacters.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Descent.Basic
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (M : Mark D S)

theorem Mark.descend {G : Type} [Group G] [Finite G] (pG : IsPGroup p G) {f : 𝔾 p → G} (h : IsQuo D.k S.set f) : ∃ f' : ℕ → 𝔾 p → G,
    (∀ᶠ m in NatHyperfilter, IsQuo D.k (M.lev m).set (f' m)) ∧ ∀ s, ofSeq p s ∈ D.k → ∀ᶠ m in NatHyperfilter, f' m (ofAbsGaloisRat p (s m)) = f (ofSeq p s) := PQuotientDescent.descend M.stages h

theorem Mark.isGens {ι : Type} [Finite ι] {b : ι → ℕ → GQ} (h : IsGens D.k S.set fun i => ofSeq p (b i)) :
    ∀ᶠ m in NatHyperfilter, IsGens D.k (M.lev m).set fun i => ofAbsGaloisRat p (b i m) :=
  have hK : IsFixedField D.k.toSubgroup := fun g hg => D.K_le_k (D.fixed_K g hg)
  have st : ∀ m, IsStable D.F (M.lev m).set := fun m g hg w hw => by
    rw [M.lev_set] at hw ⊢
    refine hw.imp Place.smul_mem_pPlaces.2 fun a => ?_
    obtain ⟨i, a⟩ := Set.mem_iUnion.1 a
    exact Set.mem_iUnion.2 ⟨i, (Place.isPrimeSet_prime _ _).1 g hg _ a⟩
  StageCharacters₂.gens ⟨M.stable.mono D.k_le_F, fun _ => D.k, fun m => (M.lev m).set, fun _ => hK, fun m => (st m).mono D.k_le_F,
    M.stages.bdd, fun _ => StageCharacters₂.ofSeq_mem hK, M.stages.set⟩ (fun _ => rfl) h

theorem Mark.noSha (h : ShaVanishes S) : ∀ᶠ m in NatHyperfilter, ShaVanishes (M.lev m) :=
  StageCharacters₂.noSha_stage D.fixed_K M.stages h

end ArtinAllFields.EF.MC.ParallelDensity

import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.ColimitTor
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.TorusLevels
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p N n : ℕ} [Fact p.Prime] {α : Type}

theorem exists_levels {E : ImagQuad p} {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} (T : ℕ → Tori le S N n)
    (hπ : ∀ c, ∃ π : (T (c + 1)).𝒬 →* (T c).𝒬, (∀ x, π ((T (c + 1)).g x) = (T c).g (π x)) ∧ ∀ k ≤ n, ∀ t, π ((T (c + 1)).q k t) = (T c).q k t)
    (last : ∃ C, ∀ c ≥ C, T c = T C) (ν : GammaSpaceModel.Lat α (p ^ n) →* (S.above (le n)).Tor N)
    (rot : ∀ c t, (T c).q n (ν (GammaSpaceModel.Lat.rot _ _ (.ofAdd 1) t)) = (T c).g ((T c).q n (ν t))) :
    ∃ (T' : Tori le S N n) (U : Levels (ℕ × ℕ) T'.g) (h : IsNeat T' U) (V : LatMap p α T'.g n), ∀ k (l : k ≤ n) (e : L n ≤ L k),
      (h.grid V l).Fills (((S.above (le n)).toTor (S.above (le k)) N e).toMonoidHom.comp ν) fun c => {t | (T c).q k t = 1} :=
  ComplexColimit.exists_levels T hπ last ν rot

theorem exists_isLayers [StableData p] [Stable p] [Pat.ChainData p] [Pat.LadderLaw p] [Finite α] {κ κ' : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    [IsCoef p (WittVector p κ)] [Field κ'] [IsAlgClosed κ'] [CharP κ' p] (ι : κ →+* κ') (L : Pat.LiftLadder (ℕ × ℕ) α p κ' n) :
    ∃ X : GammaSpaceModel.Ladders α p κ' n, ∀ k (l : k ≤ n) (j : ℕ) [NeZero j] {Γ A : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing A]
      {G : Grid Γ ((ℕ × ℕ) × SingleObj (GammaSpaceModel.Lat α (p ^ k)))} {ν : GammaSpaceModel.Lat α (p ^ n) →* Γ} {Λ}, G.Fills ν Λ →
      ∀ {x : A →+* GaloisLifts.Stalk p κ Γ} {Y : OperatorCalculus.Cx A} {z : End Y} {d : ℕ} {I v} (m : OperatorCalculus.Summand x z), OperatorCalculus.Minimal m.P → OperatorCalculus.OneModule x z (-d) →
      OperatorCalculus.Defines x (maximalIdeal _) z (-d) I v → ∀ θ : GaloisLifts.Stalk p κ Γ →+* GaloisLifts.Stalk p κ Γ, Function.Bijective θ → ∀ E : LinearComplexDiagram (TruncatedWittQuotient p j κ') _,
      Tens G (.id _) ((OperatorCalculus.tens ((mapCoeff Γ ((TruncatedWittQuotient.mk p j κ').comp (WittVector.map ((iterateFrobenius κ' p (n - k)).comp ι)))).comp θ)).cx.obj m.P) E →
      L.HasChains k l (E.cx (p ^ j) (TruncatedWittQuotient.teich p j κ')) → GaloisLifts.IsLayers X j k ν Λ ((I.map θ).map (mapCoeff _ (WittVector.map ι))) := by
  obtain ⟨X, hX⟩ := Pat.LadderLaw.colimOn (C := ℕ × ℕ)
    (@CategoryTheory.Functor.mk _ (uniformProd ℕ ℕ) _ levelCat id (fun f => homOfLE ⟨f.1.le, f.2.le⟩) (fun _ => rfl) fun _ _ => rfl) L
  refine ⟨X, fun k l j _ Γ A _ _ _ _ G ν Λ F x Y z a I v m min one df θ bij E T ch => ?_⟩
  have : CA.IsCNL (GaloisLifts.Stalk p κ Γ) := {}
  obtain ⟨ε, t⟩ := df.top m min
  rw [Ideal.map_map]
  refine ComplexColimit.isLayers (a := a) ⟨t.above, one.exact m, by rintro _ _ rfl rfl; exact ⟨ε, t.surj, t.exact⟩⟩ ((RingHom.Flat.of_bijective bij).comp (ComplexColimit.flat_stalk ι))
    (ComplexColimit.isTrunc_map (bijective_iterateFrobenius κ' p (n - k))) (β := TruncatedWittQuotient.teich p j κ')
    (fun b => congrArg (TruncatedWittQuotient.mk p j κ') (WittVector.map_teichmuller p (iterateFrobenius κ' p (n - k)) b).symm) F T
    (fun r => .trans (by rfl) (mapCoeff_mapCoeff _ _ (θ r)).symm) X fun E' C => hX k l j _ E' ch C

end ArtinAllFields.SphereSpectrum.Lim

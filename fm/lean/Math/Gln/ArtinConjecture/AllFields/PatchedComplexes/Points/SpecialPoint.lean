import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointLowRank
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.DependenceOnEnds
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointSubsequentRanks
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.ModulesToSheet
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem exists_section {v i s} (h : σ.IsReflectionTransition v i s) : ∃ c : S.LevelClassGroup →ₜ* S.H, (∀ g, S.art (c g) = g) ∧ ∀ g, S.proj v (c g) = 1 :=
  S1.exists_section σ.large.toFull σ.deep σ.f1 v h.l1

variable (H : IsReal Pa Th)
include H

theorem exists_at (hc : ∀ g, S.art (c g) = g) [𝔤.IsPrime] [PComplete p 𝔤.ResidueField]
    (d : IsFibreTaylorCondition S (mapCoeff _ ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π) (specialPointMeasure σ))) : Nonempty (At Pa σ 𝔤 c) :=
  S1.exists_at H hc d

theorem der_int (b : S.U₀) {g : F.G → ℤ_[p]} (hg : S.IsFn g) :
    (p : σ.Λ) ∣ σ.eis.der b (σ.π (S.int (specialPointMeasure σ) g)) - σ.π (S.int (specialPointMeasure σ) fun x => g x * (S.kummerClass b x).val) :=
  S1.spot_int σ (H.partI.hypU σ.large) b hg

theorem exists_at_good (hc : ∀ g, S.art (c g) = g) (h : σ.eis.Good 𝔤) : Nonempty (At Pa σ 𝔤 c) :=
  have := h.prime; (S1.of_good H h).2.elim fun _ d => exists_at H hc d

namespace At
variable (a : At Pa σ 𝔤 c) (e : ℕ → Bool)

theorem isGoodPt {R : Type} [CommRing R] [IsLocalRing R] (g : σ.B →+* R) {𝔥} (h : σ.eis.Good 𝔥) (cen : (maximalIdeal R).comap g = 𝔥.comap σ.π) :
    Pa.IsGoodPt a.z e (.id _) (g.comp a.y) :=
  S1.isGoodPt H a e g h cen

theorem T_low : a.T e (j + 1) = (Pa.toEnds.hat e (σ.δ.pull (head S (j + 1) _))).map a.f := SpL.T_low H a e

theorem X_low : a.X (j + 1) = (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map a.f := SpL.X_low H a

theorem T_congr {e' : ℕ → Bool} {i : ℕ} (lo : j.1 + 1 ≤ i) (h : ∀ m < i, e m = e' m) : a.T e i = a.T e' i := by
  have hk : S.ends e (j.1 + 1) = S.ends e' (j.1 + 1) := ends_congr fun m _ hm => h m (by omega)
  exact ArtinAllFieldsProofs.SheetModuleAgreement.movedIdeal_congr_ends Pa a.z hk (ends_congr fun m _ hm => h m hm)

theorem agree (e' : ℕ → Bool) {i : ℕ} (lo : j.1 + 1 ≤ i) (hi : i ≤ n + 2) : ∃ m : ℕ, a.bdry i ^ m * a.T e i ≤ a.T e' i :=
  SpL.agree H a e e' lo hi

theorem exists_isRankStep_first_rank : ∃ (μ : Iwasawa σ.B S.LevelClassGroup) (u : (Iwasawa σ.B S.LevelClassGroup)ˣ),
    μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup ∧
    Pa.IsThetaZetaMeasure a.z e (.id _) a.y j.succ μ ∧
    ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb j.succ x))) b (S.int (mapCoeff _ a.f μ)) (a.T e (j + 1)) (a.T (Function.update e (j + 1) b) (j + 2)) :=
  Reflection₂.exists_isRankStep_first H a e

theorem exists_isRankStep_subsequent {i : Fin (n + 1)} (lt : j < i) : ∃ μ : Iwasawa a.R S.LevelClassGroup,
    a.IsNextZetaMeasure e i μ ∧
    ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb i.succ x))) b (S.int μ) (a.T e (i + 1)) (a.T (Function.update e (i + 1) b) (i + 2)) :=
  ArtinAllFieldsProofs.SheetModuleAgreement.Copy.exists_isRankStep_subsequent_rank H.imports a e lt

end At
end ArtinAllFields.CyclicPatchedModules

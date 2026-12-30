import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Split
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Eisenstein
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOne
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R]
  {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) W] [Algebra (OO W) R] {r : ℕ}

theorem FieldChoices.exists_value (e : List Bool) (large : S.Large) (dp : S.IsDeep) {y : Sh.Datum (n + 1) (MvPowerSeries (Fin r) W) S} (sm : y.Small)
    (φ : ∀ j, Sh.TruncatedStageRing 𝔣.Λ j →ₐ[W] Sh.TruncatedStageRing (MvPowerSeries (Fin r) W) j) : ∃ (κ : _) (s : (ℕ → ThetaCoefficientIndex F) → Sh.StageRingProduct (Sh.TruncatedStageRing (MvPowerSeries (Fin r) W))), IsUnit κ ∧
    (∀ c, 𝔬.patchedTheta.IsSeq S c → MainConjecturePropagation.HasValue 𝔫 (s c) n e y.st (𝔫.push S (R' := Sh.TruncatedStageRing (MvPowerSeries (Fin r) W)) (fun i => (φ i.1).toRingHom) (𝔬.patchedTheta.seq 𝔣 c))) ∧
    ∀ (𝔯 : Ideal R) (g : OO (MvPowerSeries (Fin r) W) →+* R ⧸ 𝔯) (χ : Fin (n + 1) → F.G → R), IsLocalHom g →
      (∀ c : StageIndex₂ → W, g (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = algebraMap _ _ (ultraLimitHom W c)) →
      (∀ i, ∀ w ∈ S, ∀ γ : F.G, ↑γ ∈ w.D → g (ultraLimitHom _ fun _ => (y.δ i (S.loc w γ)).1) = Ideal.Quotient.mk 𝔯 (χ i γ)) →
      (∀ c, 𝔬.patchedTheta.IsSeq S c → Ideal.Quotient.mk 𝔯 (θ (𝔬.patchedTheta.seq 𝔣 c)) = g (Sh.lim _ (s c))) → 𝔬.Splits 𝔣 κ 𝔯 χ θ :=
  (MainConjecturePropagation.ThetaPropagation.eis 𝔬 W (𝔬.one W) fun _ _ _ _ _ _ _ _ _ => MainConjecturePropagation.ThetaPropagation.exists_one 𝔬 W).exists_value e large dp sm φ

end ArtinAllFields.EF.MC

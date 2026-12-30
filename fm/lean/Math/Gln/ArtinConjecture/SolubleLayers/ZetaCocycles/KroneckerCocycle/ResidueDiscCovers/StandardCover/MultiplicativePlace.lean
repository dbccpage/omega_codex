import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.LocalSchwartzFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Measure
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Dense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

theorem exists_mult (X : CMTypeData k p) (z : P.Roots p) (F : Fld k X.ι) : ∃ (l : Leg k X.ι) (t : l.LocalFactorType z) (μ : _), l.w = F.w ∧ Surjective t.I ∧
    l.IsMeas μ ∧ ∀ x m e, m ≠ 0 → μ (l.test x m e) = t.vec (l.localSchwartzFactor z True x m) e := by
  obtain ⟨S, rfl, hc⟩ := C.Rec.MultiplicativeGroup.Data.exists_data (K := F.K) z (Fintype.card_fin _)
  obtain ⟨μ, bd, int, mom⟩ := S.exists_meas hc F.unr.2.1
  rw [F.unr.2.2] at int
  have per : ∀ τ, S.G.per S.z S.v τ = 1 := fun τ => by rw [S.mult.per S.val, hc]; exact inv_one
  have log : ∀ x, P.padicLogarithm (S.w x) = ∑ i, S.G.q (S.I i) x / S.G.per S.z S.v (S.I i) := fun x => by
    rw [S.mult.log, ← S.bij.sum_comp]; simp only [hc, per, Pi.one_apply, one_mul, div_one]
  refine ⟨⟨F, _, Module.finrank_pos, S.G, S.mult.rankOne, S.pre.small⟩, ⟨S.I, S.v, S.base, fun τ => ne_zero_of_eq_one (per τ), S.w,
    Disc.holIn_mono inf_le_right S.mult.mem, S.val, log,
    (C.Rec.SimpleFractionDensity.dense_simple S.base).mono (by rintro _ ⟨Ψ, s, e⟩; exact ⟨Ψ, s, e.symm.trans C.Rec.SimpleFractionDensity.simpleFraction_eq_frac⟩)⟩, μ, rfl, S.bij.2, ⟨bd, int⟩, fun x m e hm => ?_⟩
  refine (mom (F.ball x m) (C.Rec.LF.isSchwartz_indicator_ball _ (norm_pos_iff.2 (Nat.cast_ne_zero.2 hm))) fun τ => e (F.σ τ)).trans ?_
  simp only [Leg.LocalFactorType.vec, C.Rec.Cover.bracket, Fld.localSchwartzFactor, S.bij.2 _, if_true, per, _root_.one_zpow, mul_one, add_sub_cancel_right,
    Int.toNat_natCast, Nat.cast_succ]

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover

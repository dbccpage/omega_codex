import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.GeneralPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  [Fact (7 ≤ p)]
open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}
  {X : Rat.Ctx W A} {𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} (H : Real C X 𝔬 k) (f : ∀ S, X.Ops (2 * D.b) S)
include H
local notation "ζ" => Rat.Ctx.zeta X (Companions₂.zetaOfOperator 𝔬 (Kind.dual k)) k f

set_option maxHeartbeats 800000 in
theorem Real.crit (hf : ∀ᶠ S in high A, X.Picks (f S)) (σ : Site (ζ).toKind u) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧ ∀ (N : Num (OO W) C) (P : Pt S N X.B), IsGen S X.B Y P.a →
    ∀ᶠ b in atTop, ∀ i ≠ Fin.last _, ∀ (c : Test σ P i b) (Z : Centre ζ (𝔬.M σ.v) c 0 (P.a.comp (toK _ D Empty _))) (m R) (x : Tay N.E _ R) (η : σ.𝒯.G →* R) (θ),
    x.pt = P.a.comp (toK _ D Empty _) → onC X.V S m _ 0 ≤ x.ker → IsCont N.E.Λ η →
    (∀ s, η (σ.𝒯.π s) * x.f (σ.chr i s) = algebraMap N.E.Λ R (x.pt (σ.chr i s))) → (ζ).Crit S x θ → Nonempty (Z.Model η θ) := by
  filter_upwards [hf, CompressionModel.near_comp H.ctx, CompressionModel.near_theta H.inp H.ctx.under (2 * D.b), H.bd Rat.JetComparison.seg_one, high_le (Lo.eventually_far_un (X.B.isBase 0 (2 * D.b)))]
  rintro S pk comp ⟨dp, d, hd, th⟩ bd (U : Lo.IsUnobstructedBasePoint _ _ _)
  choose e he comp using comp pk
  refine ⟨_, (Set.countable_range e).insert d, fun N P gen => ?_⟩
  filter_upwards [eventually_ge_atTop (An.bound D.h), eventually_all.2 fun j => eventually_ge_atTop (D.h j)]
  rintro b hb hb' i hi c Z m R x η θ pt le - hη ⟨val, own, eθ⟩
  obtain ⟨J, M, val', sol, cp, eq⟩ := comp m N.E P.a (Num.local _) gen.le (mt (gen.out _ (.inr ⟨m, rfl⟩)) (he m)) N.fin (CompressionModel.integers_flat_isDedekindDomain N.Λ (OO W)).1
    ⟨pt, (Rat.JetComparison.onC_le H.ctx.loc.anti m.le_succ).trans le⟩ own
  refine CompressionModel.model («ζ» := ζ) H dp hi hb hb' Z pt (Num.local _) (𝔠 := RankInduction₂.blk D 0) ?_ M sol cp hη
    (fun T l pr => .trans (funext fun c => eq _ (Rat.JetComparison.mem_polys ((bd T l pr).1 c))) (eθ T).symm) fun T l c => ?_
  · rw [Tay.prime, pt]; exact JetLifting.pall_le_comap_toK ((U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)).min.1.2.trans gen.le)
  · obtain ⟨h, ab, e⟩ := Z.val
    rw [e T l]
    exact th N.E P.a (Num.local _) gen.le (mt (gen.out _ (.inl rfl)) hd) pt ab (M.has cp) _ (CompressionModel.central 𝔬 _ (H.X_eq ▸ l.le) c)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂

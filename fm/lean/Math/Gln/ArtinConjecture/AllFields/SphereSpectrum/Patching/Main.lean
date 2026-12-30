import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LayerSummand
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p n : ℕ} [Fact p.Prime] [StableData p] [Stable p] [StableUniv p] [StableOps p] [ChainData p] [ChainLaws p]
  {ι κ C S : Type} [SmallCategory C] {A B α : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [Field κ] [Algebra (ZMod p) κ]
  [PerfectRing κ p] {β : ∀ i, B i →* A i} {ξ : (∀ i, A i) →+* κ}

theorem exists_ladder (pt : Patchable p β (Units.coeHom κ) ξ) (Y : ∀ k ≤ n, ∀ i, Layer p (β i) (LayerCategory C S p k) (α i)) (w : ∀ i, List (α i))
    (good : ∀ k h, IsGood ξ (Y k h) w)
    (rung : ∀ k (h : k < n), ∃ b, ∀ i, Nonempty (LayerLinkData (Y k h.le i) (Y (k + 1) h i) (LinkCategory.down C S p k) (LinkCategory.up C S p k) (LinkCategory.gen C S p k) b)) :
    ∃ L : LiftLadder C S p κ n, ∀ k h (j : ℕ) (E : Cx (p ^ j) _), Shows ξ (Y k h) w (LayerCategory.lat C S p k) E → L.HasChains k h E := by
  have T k h := (Word.nonempty_sheet pt (good k h)).some
  refine ⟨⟨fun k h => (T k h).sp.S, fun k h => (T k h).sp.s, fun k h => (T k h).isMod, fun k h => ?_⟩, fun k h _ _ s => (T k h).chains s⟩
  obtain ⟨b, r⟩ := rung k h
  refine (T (k + 1) h).tied (T k h.le) (fun c => ?_) (fun c => Prod.ext rfl ?_) fun i => (r i).some
  · let φ : GammaSpaceModel.Mid S (GammaSpaceModel.step p k) →* End c := ⟨⟨fun a => (𝟙 c.1, a), rfl⟩, fun _ _ => Prod.ext (Category.id_comp _).symm rfl⟩
    change φ (GammaSpaceModel.Mid.c S _) ^ p = 1
    rw [GammaSpaceModel.Mid.c, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self, ofAdd_zero, map_one, map_one]
  · change GammaSpaceModel.Mid.down S (GammaSpaceModel.step p k) (GammaSpaceModel.Mid.c S _) = 1
    exact SemidirectProduct.ext rfl ((map_natCast (ZMod.castHom (GammaSpaceModel.step p k) (ZMod (p ^ k))) _).trans (ZMod.natCast_self _))

end ArtinAllFields.SphereSpectrum.Pat

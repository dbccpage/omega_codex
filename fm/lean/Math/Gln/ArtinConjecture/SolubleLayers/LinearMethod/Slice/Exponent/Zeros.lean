import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.SingleLayer
noncomputable section
namespace ArtinSoluble.G.Can.Exp.SliceExponent₂
open ArtinSoluble.L.SliceTheory (Meas PlaceAboveAuxiliaryPrime lnK layerLine lay At Above)
variable {p : ℕ} [Fact p.Prime] {D : ArtinSoluble.L.Setting p} {X : R.Slice D.toR} {M : Meas X} {L : D.Layer} {χ : ArtinSoluble.L.SliceTheory.Gen X}
  {Q : Finset D.Probe} {F F' : ArtinSoluble.L.SliceTheory.Fld D} {N N' : Subgroup L.Gal} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {x : L.Gal →* χ.V.Oˣ}

instance : Roots χ.V.O := ⟨fun n _ => ⟨by
  obtain ⟨y, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot χ.Ω n
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := χ.V.O) (x := y) (NeZero.pos n)
    (by rw [h.pow_eq_one]; exact isIntegral_one)
  exact ⟨b, h.of_map_of_injective (f := χ.V.inc) Subtype.val_injective⟩, inferInstance⟩⟩

variable (M χ Q) in
def pol (t : Bool) : (L.Gal →* χ.V.Oˣ) → Finset Q → χ.V.O := byBranch fun b x => M.A t b .K χ.x (ch x) (lnK Q)

theorem pol_mul (e : x (sg L) = 1) (t b) : pol M χ Q t (x * cond b (omG χ.V.O L) 1) = M.A t b .K χ.x (ch x) (lnK Q) :=
  byBranch_mul _ e b

theorem pol_even (e : x (sg L) = 1) (t) : pol M χ Q t x = M.A t false .K χ.x (ch x) (lnK Q) := if_pos e

variable (M L χ Q) in
structure Fit : Prop where
  laws : M.Laws
  safe : L.Safe
  abelian : L.Abelian
  splits : L.Splits Q
  thru : χ.x.Thru Q
  reg : M.Reg χ.x
  unram : UnramOutside D.K L.U χ.x.T.S

namespace Fit
variable (h : Fit M L χ Q)
include h

theorem sp : (lay h.safe).Splits Q := ⟨h.splits.distinct, h.splits.split⟩

theorem un (f : Fix F.U N) : UnramOutside D.K F.U χ.x.T.S := fun w hw _ m => fix_U.mono f bot_le (h.unram w hw m)

theorem atK (e : x (sg L) = 1) (b) : At b .K χ.x (ch x) (lnK Q) :=
  { ArtinSoluble.L.SliceTheory.at_K h.sp h.thru b with fin := isFin_inflatedCharacter le_rfl _ h.unram (.inl e) }

theorem atF (f : Fix F.U N) (k : F.U ≤ D.Kω) (m : ∀ i, (W i).1 ∈ Q) (d : Distinct F.U fun i => (W i).w) (x : L.Gal →* χ.V.Oˣ) :
    At false F χ.x (ch x) W := ⟨nofun, h.un f, isFin_inflatedCharacter F.le_K _ h.unram (.inr k), fun i => h.thru _ (m i), d⟩

theorem one {b η} (a : At b F χ.x η W) (t) : M.A t b F χ.x η W ∅ = 1 := h.laws.A_empty χ.near a t (h.laws.isUnit h.reg t a)

theorem pol_empty (t) (x : L.Gal →* χ.V.Oˣ) : pol M χ Q t x ∅ = 1 := by
  obtain ⟨x, b, e, rfl⟩ := exists_branch x
  rw [pol_mul e, h.one (h.atK e b)]

theorem red_eq (e : x (sg L) = 1) (t b) : χ.V.red ∘ pol M χ Q t (x * cond b (omG χ.V.O L) 1) = χ.V.red ∘ M.BaseFieldPolynomials b χ.x Q t := by
  rw [pol_mul e]
  refine funext fun J => h.laws.red_A h.reg t (h.atK e b) J fun q _ => inflatedCharacter_eq_one_of_mem x ?_
  exact mul_mem (mul_mem (one_mem _) (pow_mem (h.splits.split q q.2 ⟨q.1.isDeep.isFrob.mem_D, q.1.isDeep.isFrob.mem⟩) _))
    (inv_mem (one_mem _))

theorem zeros (f : Fix F.U N) (f' : Fix F'.U N') (le : N' ≤ N) (k : F.U ≤ D.Kω) {π} (o : Above F.U F'.U W W' π)
    (m : ∀ i, (W i).1 ∈ Q) (x : L.Gal →* χ.V.Oˣ) (t u) : ev (χ.V.inc ∘ M.A t false F' χ.x (ch x) W') (u ∘ π) = 0 ↔
      ∃ z : L.Gal →* χ.V.Oˣ, (∀ g ∈ N', z g = x g) ∧ ev (χ.V.inc ∘ M.A t false F χ.x (ch z) W) u = 0 := by
  classical
  obtain ⟨σ, _, η, d, h1, h2⟩ := dual χ.V.O h.abelian f f' le k
  have a := h.atF f k m o.lower
  have dg (i) : deg F.U F'.U (W i).w = 1 := PlaceDescent.deg_eq_one.2 fun g hg =>
    fix_U.mono f' bot_le (h.sp.split' (v := (W i).w) ⟨_, m i, _, (W i).2.2, rfl⟩ ⟨hg.1, f.le hg.2⟩)
  rw [h.laws.ev_artin h.reg t d (a x) (h.un f') o, Finset.prod_eq_zero_iff]
  simp only [inflatedCharacter_mul, dg, Nat.cast_one, one_mul]
  exact ⟨fun ⟨s, _, e⟩ => ⟨_, h1 x s, e⟩, fun ⟨z, e, hz⟩ => (h2 x z e).imp fun s hs =>
    ⟨Finset.mem_univ _, by rwa [h.laws.A_congr χ.near (a z) t (inflatedCharacter_congr f hs) fun _ => ⟨rfl, 1, one_mem _, one_smul _ _⟩]⟩⟩

theorem zerosω {π} (o : Above D.K D.Kω (lnK Q) W' π) (x : L.Gal →* χ.V.Oˣ) (t u) :
    ev (χ.V.inc ∘ M.A t false .Kω χ.x (ch x) W') (u ∘ π) = 0 ↔
      ∃ z : L.Gal →* χ.V.Oˣ, (∀ g ∈ (omG χ.V.O L).ker, z g = x g) ∧ ev (χ.V.inc ∘ pol M χ Q t z) u = 0 := by
  obtain ⟨z, e, k⟩ := exists_even x
  have (v : L.Gal →* χ.V.Oˣ) : (∀ g ∈ (omG χ.V.O L).ker, v g = x g) ↔ _ :=
    (forall₂_congr fun g m => by rw [k g m]).trans (eq_on_ker (x := v) e)
  rw [← h.laws.A_congr χ.near (h.atF (F := .Kω) (fix_Kω χ.V.O) le_rfl (fun i => (o.fst i).symm ▸ (π i).2) o.upper x) t
    (inflatedCharacter_congr (fix_Kω χ.V.O) k) fun _ => ⟨rfl, 1, one_mem _, one_smul _ _⟩, h.laws.ev_artinω h.reg t (h.atK e _) o, mul_eq_zero]
  simp only [this, exists_exists_eq_and, pol_mul e]
  rw [Bool.exists_bool]

theorem exists_lists {Δ : Type} [Group Δ] {f : L.Gal →* Δ} (hf : Function.Surjective f) (k : Fix F.U f.ker) :
    ∃ W : Q × Δ → PlaceAboveAuxiliaryPrime D, (∀ i, (W i).1 = i.1) ∧ Lists F.U (Prod.map id f) fun i => (W i).w := by
  choose s hs using hf.comp L.toGal_surjective
  exact ⟨fun k => (k.1, s k.2), fun _ => rfl, k.le, fun k => ⟨k.1, s k.2, Prod.ext rfl (hs _), rfl⟩,
    fun q q' g g' => by rw [k.prime_iff h.abelian h.splits]; simp [inv_mul_eq_one]⟩

theorem artin (t) (Δ : Type) [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
    (f : L.Gal →* Δ) (hf : Function.Surjective f) (le : f.ker ≤ (omG χ.V.O L).ker) :
    ∃ b : (L.Gal →* χ.V.Oˣ) → Finset (Q × Δ) → χ.Ω, (∀ x, b x ∅ = 1) ∧
      (∀ u, ev (ι := Q × L.Gal) (χ.V.inc ∘ M.LayerPolynomials (lay h.safe) χ.x Q t) (u ∘ Prod.map id f) = 0 ↔ ∃ x, ev (b x) u = 0) ∧
      ∀ x u, ev (b x) (u ∘ Prod.fst) = 0 ↔
        ∃ y : L.Gal →* χ.V.Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (χ.V.inc ∘ pol M χ Q t y) u = 0 := by
  classical
  have fω : Fix (.Kω : ArtinSoluble.L.SliceTheory.Fld D).U _ := fix_Kω (L := L) χ.V.O
  obtain ⟨F, hF⟩ : ∃ F : ArtinSoluble.L.SliceTheory.Fld D, Fix F.U f.ker := let ⟨U, k⟩ := exists_fix f.ker
    ⟨⟨U, (lay h.safe).is.isFld.reached.of_le (fix_U.mono k bot_le) (k.mono fω le)⟩, k⟩
  obtain ⟨W, w1, hw⟩ := h.exists_lists hf hF
  have m (i) : (W i).1 ∈ Q := (w1 i).symm ▸ i.1.2
  refine ⟨fun x => χ.V.inc ∘ M.A t false F χ.x (ch x) W,
    fun x => congrArg χ.V.inc (h.one (h.atF hF (hF.mono fω le) m hw.distinct x) t), fun u => ?_, fun x u => ?_⟩
  · have hL : Lists L.U id fun z : Q × L.Gal => (L.marked z.1 z.2).w :=
      ⟨L.le_K, fun k => ⟨k.1, L.lift k.2, by simp, rfl⟩, fun q q' g g' => by
        rw [fix_U.prime_iff h.abelian h.splits]; simp [inv_mul_eq_one]⟩
    have := h.zeros (F' := .of (lay h.safe)) (W' := layerLine (lay h.safe) Q) hF fix_U bot_le (hF.mono fω le)
      ⟨hw.above hL (Prod.map id f) fun _ => rfl, fun a => (w1 (Prod.map id f a)).symm⟩ m 1 t u
    rw [inflatedCharacter_one] at this
    exact this.trans (exists_congr fun z => and_iff_right (by simp))
  · obtain ⟨W', w2, hω⟩ := h.exists_lists (F := .Kω) (QuotientGroup.mk'_surjective (omG χ.V.O L).ker)
      (by rwa [QuotientGroup.ker_mk'])
    have hK : Lists (L := L) D.K Prod.fst fun q : Q => (lnK Q q).w :=
      ⟨le_rfl, fun q => ⟨q, 1, rfl, rfl⟩, fun q q' g g' => by rw [fix_K.prime_iff h.abelian h.splits]; simp⟩
    refine (h.zeros fω hF le le_rfl ⟨hω.above hw (Prod.map id (f.liftOfSurjective hf
      ⟨QuotientGroup.mk' (omG χ.V.O L).ker, by rwa [QuotientGroup.ker_mk']⟩)) (by simp), fun a => by rw [w1, w2]; rfl⟩
      (fun i => (w2 i).symm ▸ i.1.2) x t (u ∘ Prod.fst)).trans ?_
    simp only [h.zerosω ⟨hK.above hω Prod.fst fun _ => rfl, w2⟩]
    exact ⟨fun ⟨y, h1, z, h2, h3⟩ => ⟨z, fun g hg => (h2 g (le hg)).trans (h1 g hg), h3⟩,
      fun ⟨y, h1, h2⟩ => ⟨y, h1, y, fun _ _ => rfl, h2⟩⟩

end Fit
end ArtinSoluble.G.Can.Exp.SliceExponent₂

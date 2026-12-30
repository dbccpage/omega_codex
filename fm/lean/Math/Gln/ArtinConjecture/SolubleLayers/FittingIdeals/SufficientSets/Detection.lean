import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.DetectionDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.InflationRestriction
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.R.Setting.Layer
open Matrix Lines Moduli
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {ρ : MatRep D.GK (ZMod p) R} {S T : Set (Place p)} {Q Q' : Finset D.Probe} {L B : D.Layer}

theorem Detects.mono (h : L.Detects A ρ T Q) (hS : S ⊆ T) (hQ : Q ⊆ Q') : L.Detects A ρ S Q' :=
  fun k hk h0 => h k (MatRep.cocycles_mono hS hk) fun w => h0 (⟨w.1, hQ w.1.2⟩, w.2)

variable (L ρ Q) in
def cochainsVanishingAbove : Submodule R (L.U.toSubgroup → ZMod p → R) where
  carrier := {h | ∀ q ∈ Q, ∀ (g : D.GK) (x : L.U.toSubgroup), (x : 𝔾 p) = g * q.φ * (g : 𝔾 p)⁻¹ → (ρ g⁻¹ *ᵥ h x) 0 = 0}
  zero_mem' := by simp
  add_mem' a b q hq g x e := by simp [mulVec_add, a q hq g x e, b q hq g x e]
  smul_mem' r _ a q hq g x e := by simp [mulVec_smul, a q hq g x e]

theorem _root_.ArtinSoluble.R.Moduli.galoisExt (h : L ≤ B) : IsGaloisExt B.U.toSubgroup L.U.toSubgroup :=
  ⟨h, fun g hg x hx => L.conj_mem g (D.setting_le_conjugationFixedField (B.le_K hg)) x hx⟩

variable (hrow : ∀ q ∈ Q, ∀ v, (ρ q.φK *ᵥ v) 0 = v 0) (hs : ∀ q ∈ Q, q.φ ∈ L.U)
include hrow

theorem cobd_mem_cochainsVanishingAbove (v) : cobd (ρ.res (L := L.U.toSubgroup) L.le_K).lin v ∈ L.cochainsVanishingAbove ρ Q := by
  intro q hq g x e
  have : Subgroup.inclusion (show L.U.toSubgroup ≤ D.K from L.le_K) x = g * q.φK * g⁻¹ := Subtype.ext e
  rw [cobd_apply, MatRep.lin_apply, MatRep.pull_apply, this, mulVec_sub, mulVec_rep,
    show g⁻¹ * (g * q.φK * g⁻¹) = q.φK * g⁻¹ by group, ← mulVec_rep, Pi.sub_apply, hrow q hq, sub_self]

include hs

theorem mem_cochainsVanishingAbove {h} (hh : h ∈ (ρ.res (L := L.U.toSubgroup) L.le_K).cocycles A S) :
    h ∈ L.cochainsVanishingAbove ρ Q ↔ ∀ w : L.Places Q, ρ (L.lift w.2)⁻¹ 0 ⬝ᵥ h (inK _ (L.marked w.1 w.2).φ) = 0 := by
  have hm : ∀ q ∈ Q, ∀ g, (inK L.U.toSubgroup (L.marked q g).φ : 𝔾 p) = L.lift g * q.φ * (L.lift g : 𝔾 p)⁻¹ :=
    fun q hq g => congrArg Subtype.val (inK_of_mem (L.conj_mem _ (D.setting_le_conjugationFixedField (L.lift g).2) _ (hs q hq)))
  refine ⟨fun H w => H w.1 w.1.2 _ _ (hm _ w.1.2 _), fun H q hq g x e => ?_⟩
  have h1 := H (⟨q, hq⟩, L.toGal g)
  have h2 := hm q hq (L.toGal g)
  have hl : ((g * (L.lift (L.toGal g))⁻¹ : D.GK) : 𝔾 p) ∈ L.U := L.toGal_eq_one.1 (by simp [-toGal_eq_one])
  dsimp only at h1
  generalize L.lift (L.toGal g) = t at h1 h2 hl
  let l : L.U.toSubgroup := ⟨_, hl⟩
  rw [show inK L.U.toSubgroup (L.marked q (L.toGal g)).φ = l⁻¹ * x * l by ext; simp [h2, l, e, mul_assoc]] at h1
  have h3 : ρ (g * t⁻¹) *ᵥ h (l⁻¹ * x * l) - h x = cobd (ρ.res (L := L.U.toSubgroup) L.le_K).lin (h l) x :=
    conj_cocycle (ρ.res (L := L.U.toSubgroup) L.le_K) hh.mul l x
  have h4 := cobd_mem_cochainsVanishingAbove hrow (h l) q hq g x e
  rw [← h3, mulVec_sub, mulVec_rep, inv_mul_cancel_left, Pi.sub_apply, sub_eq_zero] at h4
  exact h4.symm.trans h1

theorem detects_iff : L.Detects A ρ S Q ↔ (ρ.res (L := L.U.toSubgroup) L.le_K).cocycles A S ⊓ L.cochainsVanishingAbove ρ Q ≤
    LinearMap.range (cobd (ρ.res (L := L.U.toSubgroup) L.le_K).lin) := by
  refine ⟨fun H h hh => ?_, fun H h hh h0 => ?_⟩
  · obtain ⟨v, hv⟩ := H h hh.1 ((mem_cochainsVanishingAbove hrow hs hh.1).1 hh.2)
    exact ⟨v, (funext hv).symm⟩
  · obtain ⟨v, rfl⟩ := H ⟨hh, (mem_cochainsVanishingAbove hrow hs hh).2 h0⟩
    exact ⟨v, fun _ => rfl⟩

variable (h0 : ∀ v, (∀ g : D.GK, (g : 𝔾 p) ∈ L.U → ρ g *ᵥ v = v) → v = 0)
include h0

omit hrow hs in
theorem _root_.ArtinSoluble.R.Moduli.cobd_injective : Function.Injective (cobd (ρ.res (L := L.U.toSubgroup) L.le_K).lin) :=
  (injective_iff_map_eq_zero _).2 fun v hv => h0 v fun g hg => sub_eq_zero.1 (congrFun hv ⟨g, hg⟩)

theorem Detects.of_le (h : L.Detects A ρ S Q) (hle : L ≤ B) : B.Detects A ρ S Q := by
  rw [detects_iff hrow hs] at h
  rw [detects_iff hrow fun q hq => hle (hs q hq)]
  intro k hk
  exact cobd_of_res (ρ.res (L := B.U.toSubgroup) B.le_K) (galoisExt hle) (cobd_injective h0) hk.1.mul
    (h ⟨res_mem (ρ.res (L := B.U.toSubgroup) B.le_K) (galoisExt hle).le hk.1, fun q hq g x e => hk.2 q hq g _ e⟩)

theorem Detects.lift [CharP R p] (h : B.Detects A ρ S Q) (hρ : ρ.Cont A) (hS : IsStable B.U S) (hle : L ≤ B)
    (hu : UnramOutside B.U L.U S) : L.Detects A ρ S Q := by
  rw [detects_iff hrow hs]
  rw [detects_iff hrow fun q hq => hle (hs q hq)] at h
  refine descent (ρ.res (L := B.U.toSubgroup) B.le_K) (galoisExt hle) (cobd_injective h0)
    (hρ.pull (continuous_inclusion B.le_K)) L.U.isOpen hu (fun g hg => (isGalPExt hle).pow_mem.imp fun _ h => h g hg) _ inf_le_left ?_ ?_
  · refine fun b k hk => ⟨act_mem (ρ.res (L := B.U.toSubgroup) B.le_K) (galoisExt hle) hS hk.1 b, fun q hq g x e => ?_⟩
    have := hk.2 q hq ((Subgroup.inclusion (show B.U.toSubgroup ≤ D.K from B.le_K) b)⁻¹ * g) (cj (galoisExt hle) b x)
      (by simp [e, mul_assoc])
    rwa [_root_.mul_inv_rev, inv_inv, ← mulVec_rep] at this
  · exact fun v hv hC => h ⟨hv, fun q hq g x e =>
      hC.2 q hq g ⟨x, e ▸ L.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ (hs q hq)⟩ e⟩

end ArtinSoluble.R.Setting.Layer

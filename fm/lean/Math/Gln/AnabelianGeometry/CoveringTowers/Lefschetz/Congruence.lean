import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Fox
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Multiplier
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level
import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function Matrix

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Lefschetz

variable (X) in
def presentation : FreeProP p (Fin g ⊕ Fin g) →ₜ* X.kernel :=
  .comp ⟨X.marking.toMonoidHom.codRestrict _ X.marking_mem, X.marking.continuous.subtype_mk _⟩
    (SurfaceGroup.presentation p g)

variable (X) in
theorem presentation_surjective : Surjective (presentation X) := fun x => by
  obtain ⟨y, hy⟩ := X.range_marking.ge x.2
  obtain ⟨u, rfl⟩ := SurfaceGroup.presentation_surjective p g y
  exact ⟨u, Subtype.ext hy⟩

theorem presentation_relator : presentation X (relator p g) = 1 :=
  have : SurfaceGroup.presentation p g (relator p g) = 1 :=
    (SurfaceGroup.ker_presentation p g).ge (mem_consequences _)
  Subtype.ext ((congrArg X.marking this).trans (map_one _))

variable (L : Lift X)

def basePresentation : FreeProP p (Fin g ⊕ Fin g) →ₜ* X.kernel :=
  L.down.kernelMap.comp (presentation L.level)

theorem ker_basePresentation : (basePresentation L).toMonoidHom.ker =
    (derived ⊤ k).comap (SurfaceGroup.presentation p g).toMonoidHom := by
  have := X.ker_eq_derived (L.down.hom.comp L.level.marking) (by
    rw [← L.down.map_kernel, ← L.level.range_marking, MonoidHom.map_range]; rfl)
  exact Subgroup.ext fun u => Subtype.ext_iff.trans
    (SetLike.ext_iff.1 this (SurfaceGroup.presentation p g u))

theorem comap_presentation_derived (U : Subgroup (SurfaceGroup p g)) :
    (derived U 1).comap (SurfaceGroup.presentation p g).toMonoidHom =
      consequences (relator p g) ⊔ derived (U.comap (SurfaceGroup.presentation p g).toMonoidHom) 1 := by
  rw [comap_derived _ fun x _ => SurfaceGroup.presentation_surjective p g x,
    SurfaceGroup.ker_presentation, sup_comm, consequences]

theorem ker_basePresentation_le (hk : 1 ≤ k) : (basePresentation L).toMonoidHom.ker ≤ derived ⊤ 1 := by
  rw [ker_basePresentation]
  refine (Subgroup.comap_mono (derived_antitone isClosed_univ hk)).trans ?_
  rw [comap_presentation_derived]
  exact sup_le (consequences_le (isClosed_derived_top 1)
    ((exponents_eq_zero_iff _).1 (exponents_relator g))) le_rfl

theorem isFoxPresentation : IsFoxPresentation (presentation L.level) (basePresentation L) := by
  have hπ : Surjective (basePresentation L) := L.down.kernelMap_surjective.comp (presentation_surjective _)
  refine ⟨presentation_surjective _, hπ, presentation_relator, fun u hu => ?_⟩
  rw [exists_fox_eq_smul_iff hπ (by simp [basePresentation, presentation_relator]),
    ker_basePresentation, ← comap_presentation_derived]
  exact L.level.ker_marking.le (Subtype.ext_iff.1 hu)

theorem exists_augmentation_eq_multiplier (h : Standing ρ X) (e : L.level.group) :
    ∃ (α : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p (Fin g ⊕ Fin g)) (a : Iwasawa p X.kernel),
      (∀ u, presentation L.level (α u) = MulAut.conjNormal e (presentation L.level u)) ∧
      fox (basePresentation L) (α (relator p g)) = a • fox (basePresentation L) (relator p g) ∧
      Iwasawa.augmentation p _ a = ρ.multiplier (L.level.proj e) := by
  have hθ := isFoxPresentation L
  generalize presentation L.level = θ at hθ
  have (e : L.level.group) : ∃ α : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p (Fin g ⊕ Fin g),
      ∀ u, θ (α u) = MulAut.conjNormal e (θ u) := by
    obtain ⟨α, hα⟩ := FreeProP.exists_comp_eq θ ((Profinite.restrict (Profinite.conjMap e)
      fun x hx => L.level.proj.toMonoidHom.normal_ker.conj_mem x hx e).comp θ) fun _ => hθ.surjective _
    exact ⟨α, DFunLike.congr_fun hα⟩
  choose α hα using this
  choose a ha using fun e => hθ.exists_fox_eq (α e (relator p g)) (by rw [hα, hθ.map_relator, map_one])
  refine ⟨α e, a e, hα e, ha e, ?_⟩
  obtain ⟨f, hf, hρ⟩ := L.down.liesOver h.liesOver
  obtain ⟨β, hβ⟩ := FreeProP.exists_comp_eq (FreeProP.abelianize p (Fin g ⊕ Fin g)) (f.comp θ)
    fun _ => FreeProP.abelianize_surjective p _ _
  have hB (u) : (f (θ u)).toAdd = exponentMatrix β *ᵥ exponents u :=
    (congrArg Multiplicative.toAdd congr($hβ u)).symm.trans (exponents_apply β u)
  generalize exponentMatrix β = B at hB
  have hunit : IsUnit B := mulVec_surjective_iff_isUnit.1 fun v =>
    let ⟨u, hu⟩ := hf.comp hθ.surjective (.ofAdd v)
    ⟨_, (hB u).symm.trans (congrArg Multiplicative.toAdd hu)⟩
  have key (e) : ρ.hom (L.level.proj e) * (B * J (Fin g) ℤ_[p] * Bᵀ) * (ρ.hom (L.level.proj e))ᵀ =
      Iwasawa.augmentation p _ (a e) • (B * J (Fin g) ℤ_[p] * Bᵀ) := by
    have h₁ : B * exponentMatrix (α e) = ρ.hom (L.level.proj e) * B := ext_iff_mulVec.2 fun v => by
      obtain ⟨u, rfl⟩ : ∃ u, exponents u = v := FreeProP.abelianize_surjective p _ (.ofAdd v)
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← exponents_apply, ← hB, ← hB, hα, hρ]
    have h₂ := quadraticPart_eq_smul hθ.surjective_base (ker_basePresentation_le L h.depth)
      (exponents_relator g) (ha e)
    rw [quadraticPart_apply _ (exponents_relator g), quadraticPart_relator] at h₂
    trans B * exponentMatrix (α e) * J (Fin g) ℤ_[p] * (B * exponentMatrix (α e))ᵀ
    · simp only [h₁, transpose_mul, mul_assoc]
    · simpa [mul_assoc] using congr(B * $h₂ * Bᵀ)
  have : NeZero g := ⟨by have := h.genus; omega⟩
  exact smul_left_injective ℤ_[p]
    ((hunit.mul ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _))).mul (by simpa)).ne_zero
    ((key e).symm.trans (ρ.mul_mul_transpose_eq_smul (by simp [mul_assoc])
      (L.level.proj_surjective.forall.2 fun e => ⟨_, key e⟩) _))

variable (N : Subgroup X.group) [N.Normal]

def deckMap : X.kernel →* X.kernel.map (QuotientGroup.mk' N) := (QuotientGroup.mk' N).subgroupMap _

variable {N} (hN : IsOpenIn N X.kernel)
include hN

omit [Fact p.Prime] in
theorem isDeckGroup_deckMap : IsDeckGroup N (deckMap N) :=
  ⟨hN, MonoidHom.subgroupMap_surjective _ _, fun _ => Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)⟩

omit [Fact p.Prime] in
theorem isDeckGroup_comap :
    IsDeckGroup (N.comap L.down.hom.toMonoidHom) ((deckMap N).comp L.down.kernelMap.toMonoidHom) :=
  ⟨L.down.isOpenIn_comap hN, (isDeckGroup_deckMap hN).surjective.comp L.down.kernelMap_surjective,
    fun x => (isDeckGroup_deckMap hN).eq_one_iff (L.down.kernelMap x)⟩

omit [Fact p.Prime] hN in
theorem card_deckGroup : Nat.card (X.kernel.map (QuotientGroup.mk' N)) = N.relIndex X.kernel := by
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

omit [Fact p.Prime] in
theorem finite_deckGroup : Finite (X.kernel.map (QuotientGroup.mk' N)) :=
  Nat.finite_of_card_ne_zero (card_deckGroup.trans_ne (hN.relIndex_ne_zero X.isClosed_kernel))

end Lefschetz

open Lefschetz

variable (L : Lift X) (N : Subgroup X.group) [N.Normal] (hN : IsOpenIn N X.kernel)
include hN

theorem Lift.family_deck (x : X.group) (hx : x ∈ X.kernel) :
    (x ∈ N → L.family N x = 2 + (2 * g - 2) * N.relIndex X.kernel) ∧ (x ∉ N → L.family N x = 2) := by
  have := finite_deckGroup hN
  have hy := surjInv_eq L.down.surjective x
  rw [Lift.family, (isFoxPresentation L).homologyTrace_deck (isDeckGroup_deckMap hN).isOpen_ker
    (isDeckGroup_comap L hN) (fun _ => rfl) ⟨surjInv L.down.surjective x,
      L.down.apply_mem_kernel.1 (by rwa [hy])⟩, card_deckGroup]
  simp +contextual [hy]

theorem Lift.family_congruence (h : Standing ρ X) (e : X.group) :
    ∃ a : ℤ_[p], L.family N e = algebraMap ℚ_[p] _ (1 + ρ.multiplier (X.proj e) +
      Nat.card ↥(X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)}) * a : ℤ_[p]) := by
  have := finite_deckGroup hN
  have hy := surjInv_eq L.down.surjective e
  rw [Lift.family]
  generalize surjInv L.down.surjective e = y at hy
  obtain ⟨α, a, hα, ha, hρ⟩ := exists_augmentation_eq_multiplier L h y
  obtain ⟨b, hb⟩ := (isFoxPresentation L).exists_homologyTrace_eq (isDeckGroup_deckMap hN).isOpen_ker
    (isDeckGroup_comap L hN) (fun _ => rfl) y (MulAut.conjNormal (e : X.group ⧸ N))
    (fun x => Subtype.ext (by simp [deckMap, hy])) hα ha
    ((X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)}).subgroupOf _)
    fun c hc => Subtype.ext (mul_inv_eq_of_eq_mul (hc.2 _ rfl))
  refine ⟨b, ?_⟩
  rw [hb, hρ, ← L.down.proj_hom, hy, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
  rfl

end MainClauses.AnabelianReciprocity.Tower

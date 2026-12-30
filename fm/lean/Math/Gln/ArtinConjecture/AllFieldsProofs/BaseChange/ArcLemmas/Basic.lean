import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterArcRegularity
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {N : ℕ} {𝔭 : Ideal S.Λ}

theorem isPlain_of_free (hS : S.Full) (h : 𝔭.IsPrime) (hp : (p : S.Λ) ∈ 𝔭)
    (hz : S.zeta ∈ 𝔭 → ∀ w ∈ S, ¬ S.Collides 𝔭 w) : IsPlain S 𝔭 := by
  refine ⟨h, hp, ?_⟩
  by_contra! k
  obtain ⟨w, hw, hd⟩ := exists_deep hS
  have c : S.Collides 𝔭 w := fun g hg => k g (by
    have := hd.2 ⟨hg, g.2⟩
    simpa [Fld.ε, epsKer] using this)
  exact hz (zeta_mem_of_collides ⟨w, hw, fun e => hd.1 (by
    simpa [pPlaces, Place.IsFixed] using (show w.IsFixed from ⟨p, e⟩))⟩ hp hw c) w hw c

theorem isLink_of_seed {ℓ : Fin N → Fin N → Ideal S.Λ} (h : S.IsSeed ℓ) {i j : Fin N} (lt : i < j)
    (hz : S.zeta ∈ ℓ i j) : S.IsLink (ℓ i j) := by
  obtain ⟨k, -, l, u⟩ := h j (Nat.zero_lt_of_lt lt)
  rwa [← u i lt hz] at l

theorem spares_finite {σ : Type} [Finite σ] {S : F.Lev} (f : σ → Ideal S.Λ) (h : ∀ s, IsPlain S (f s)) :
    {w : Place p | w.IsDeep F.G ∧ ∀ s, ¬ S.Collides (f s) w} ∈ fresh F :=
  (fresh_deep.and (Filter.eventually_all.2 fun s => (h s).fresh)).mono fun w hw => ⟨hw.1.1, hw.2⟩

theorem backports_forall {σ : Type} [Finite σ] {𝒬 : Set (Place p)} (h𝒬 : 𝒬 ∈ fresh F)
    (P : σ → ∀ T : F.Lev, S ≤ T → Prop)
    (h : ∀ s, HoldsAtLargerLevel S fun T hT => ∀ V (hV : T ≤ V), (∀ w ∈ V, w ∉ S → w ∈ 𝒬) → P s V (hT.trans hV)) :
    HoldsAtLargerLevel S fun T hT => ∀ V (hV : T ≤ V), (∀ w ∈ V, w ∉ S → w ∈ 𝒬) → ∀ s, P s V (hT.trans hV) := by
  classical
  have := Fintype.ofFinite σ
  suffices ∀ t : Finset σ, HoldsAtLargerLevel S fun T hT => ∀ V (hV : T ≤ V), (∀ w ∈ V, w ∉ S → w ∈ 𝒬) → ∀ s ∈ t, P s V (hT.trans hV) by
    exact (this Finset.univ).mono h𝒬 fun T hT _ k V hV a s => k V hV a s (Finset.mem_univ _)
  intro t
  induction t using Finset.induction_on with
  | empty => exact HoldsAtLargerLevel.of_self fun _ _ _ s hs => absurd hs (Finset.notMem_empty s)
  | insert a t _ ih =>
    intro ℛ hℛ
    obtain ⟨T₁, l₁, n₁, k₁⟩ := h a ℛ hℛ
    obtain ⟨T₂, l₂, n₂, k₂⟩ := ih ℛ hℛ
    refine ⟨T₁ ⊔ T₂, l₁.trans le_sup_left, fun w hw hS => hw.elim (fun x => n₁ w x hS) (fun x => n₂ w x hS), fun V hV n s hs => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact k₁ V (le_sup_left.trans hV) n
    · exact k₂ V (le_sup_right.trans hV) n s hs

theorem full_of_new {V : F.Lev} (hS : S.Full) (h : S ≤ V) (n : ∀ w ∈ V, w ∉ S → w.IsDeep F.G) : V.Full :=
  full_mono hS ⟨h, n⟩

theorem unramOutside_of_ker (le : F' ≤ F) {A : Type} [CommRing A] {η : F.G → A} (hη : η ∈ S.homs A)
    (hk : ∀ g : F.G, η g = 0 → ↑g ∈ F'.G) : UnramOutside F.G F'.G S.set := fun w hw x hx =>
  hk ⟨x, hx.2⟩ (hη.2 _ ((le_sInf fun U hU => hU.2.2.2 w hw : w.I.subgroupOf F.G ≤ clKer F.G S.set) (Subgroup.mem_subgroupOf.2 hx.1)))

theorem zeta_mem_of_norm [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) (le : F' ≤ F) (hG : IsGalPExt p F.G F'.G)
    (hu : UnramOutside F.G F'.G S.set) (h : (S.above le).zeta ∈ 𝔭.comap (BaseChange₃.norm S le)) : S.zeta ∈ 𝔭 := by
  obtain ⟨u, hu⟩ := kida le hG hu
  refine Ideal.IsPrime.mem_of_pow_mem ‹_› (F'.G.relIndex F.G) ((Ideal.unit_mul_mem_iff_mem _ u.isUnit).1 ?_)
  obtain ⟨c, hc⟩ := hu
  have := sub_mem (show BaseChange₃.norm S le (S.above le).zeta ∈ 𝔭 from h) (𝔭.mul_mem_right c hp)
  rwa [← hc, sub_sub_cancel] at this

theorem isSeed_above {ℓ : Fin N → Fin N → Ideal S.Λ} (hp : ∀ i j, i < j → (ℓ i j).IsPrime ∧ (p : S.Λ) ∈ ℓ i j)
    (hℓ : S.IsSeed ℓ) (le : F' ≤ F) (hG : IsGalPExt p F.G F'.G) (hu : UnramOutside F.G F'.G S.set)
    (hl : ∀ i j, i < j → S.zeta ∈ ℓ i j → (S.above le).IsLink ((ℓ i j).comap (BaseChange₃.norm S le))) :
    (S.above le).IsSeed fun i j => (ℓ i j).comap (BaseChange₃.norm S le) := by
  intro j hj
  obtain ⟨i, lt, l, u⟩ := hℓ j hj
  refine ⟨i, lt, hl i j lt l.zeta_mem, fun k hk z => u k hk ?_⟩
  have := (hp k j hk).1
  exact zeta_mem_of_norm (hp k j hk).2 le hG hu z

end ArtinAllFieldsProofs.CharacterArcRegularity

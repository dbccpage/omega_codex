import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Asymmetric
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Homology
import Gln.AnabelianGeometry.CoveringTowers.Generic.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

theorem exists_commutator_le {E : Type*} [Group E] {N N₁ P : Subgroup E} [N₁.Normal] (hN : N ≤ P)
    (hN₁ : N₁ ≤ P) (h : ⁅N, P⁆ ≤ N₁) {x : E} (hx : x ∈ P) :
    ∃ U ≤ P, N ≤ U ∧ N₁ ≤ U ∧ x ∈ U ∧ ⁅U, U⁆ ≤ N₁ := by
  have hU : Subgroup.zpowers x ⊔ N ≤ P := sup_le (Subgroup.zpowers_le.2 hx) hN
  refine ⟨.zpowers x ⊔ N ⊔ N₁, sup_le hU hN₁, le_sup_right.trans le_sup_left, le_sup_right,
    Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers x)), ?_⟩
  have key (A B : Subgroup E) : ⁅A, B⁆ ≤ N₁ ↔
      A.map (QuotientGroup.mk' N₁) ≤ .centralizer (B.map (QuotientGroup.mk' N₁)) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have step {B : Subgroup E} (hB : B ≤ P) (hx : ⁅B, Subgroup.zpowers x⁆ ≤ N₁) :
      ⁅Subgroup.zpowers x ⊔ N ⊔ N₁, B⁆ ≤ N₁ := by
    rw [key, Subgroup.map_sup, Subgroup.map_sup, sup_le_iff, sup_le_iff, ← key, ← key, ← key]
    exact ⟨⟨(Subgroup.commutator_comm_le _ _).trans hx, (Subgroup.commutator_mono le_rfl hB).trans h⟩,
      Subgroup.commutator_le_left _ _⟩
  exact step (sup_le hU hN₁) <| step (Subgroup.zpowers_le.2 hx) <|
    (Subgroup.commutator_eq_bot_iff_le_centralizer.2 (Subgroup.le_centralizer _)).le.trans bot_le

variable {p g k : ℕ} {G : ProfiniteGrp.{0}} {X : Level p g k G}

theorem finite_covers {N : Subgroup X.group} [N.Normal] (hN : IsOpenIn N X.kernel) :
    {U : Cover X | N ≤ U.subgroup}.Finite := by
  have := hN.finiteIndex X.isClosed_kernel
  refine Set.Finite.of_finite_image (f := fun U : Cover X =>
    (U.subgroup.subgroupOf X.kernel).map (QuotientGroup.mk' (N.subgroupOf X.kernel))) (Set.toFinite _)
    fun U hU U' hU' h => Cover.ext ?_
  have := Subgroup.map_injective_of_ker_le _
    ((QuotientGroup.ker_mk' _).le.trans (Subgroup.subgroupOf_mono X.kernel hU))
    ((QuotientGroup.ker_mk' _).le.trans (Subgroup.subgroupOf_mono X.kernel hU')) h
  rwa [Subgroup.subgroupOf_inj, inf_of_le_left U.le_kernel, inf_of_le_left U'.le_kernel] at this

variable [Fact p.Prime] {ρ : FullRepresentation p g G}

section Level

variable {V W : Family p X.group} (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
  (hW : IsIntegralFamily ρ X W) (hVW : IsGenericTwist X V W)

include h hk hV hW hVW

theorem eventually_member_eq (U : Cover X) : ∀ᶠ c in large p X.group,
    ∀ χ : U.subgroup →* PadicAlgCl p, IsOpen (χ.ker : Set U.subgroup) → V.member χ c = W.member χ c := by
  filter_upwards [((genericStep h hk V hV).2 W hW).1 hVW U, layerCentralizer_mem_large h U]
    with c heq hc χ hχ
  obtain ⟨χ, hχ, rfl⟩ := Layer.exists_character χ hχ
  obtain rfl | hχ₁ := eq_or_ne χ 1
  · rw [MonoidHom.one_comp, hV.member_one_eq_augmentation h U hc, hW.member_one_eq_augmentation h U hc, heq]
  · rw [← hV.eval_interpolant U hc χ hχ hχ₁, ← hW.eval_interpolant U hc χ hχ hχ₁, heq]

theorem eventually_eq_of_commutator_le {N : Subgroup X.group} [N.Normal] (hN : IsOpenIn N X.kernel)
    (hd : derived X.kernel (k - 1) ≤ N) : ∀ᶠ c in large p X.group,
      ∀ (N₁ : Subgroup X.group) [N₁.Normal], IsOpenIn N₁ X.kernel → ⁅N, X.kernel⁆ ≤ N₁ →
        ∀ x ∈ X.kernel, V N₁ (x * c) = W N₁ (x * c) := by
  filter_upwards [(finite_covers hN).eventually_all.2 fun U _ => eventually_member_eq h hk hV hW hVW U]
    with c hc N₁ _ hN₁ hcentral x hx
  obtain ⟨U, hU, hNU, hle, hx, hab⟩ := exists_commutator_le hN.le hN₁.le hcentral hx
  have hopen := hN.mono hNU hU
  rw [← hV.member_one hN₁, ← hW.member_one hN₁, ← MonoidHom.one_comp (Subgroup.inclusion hle),
    hV.member_comp_inclusion_eq_finsum hN₁ _ hU hab (by simp),
    hW.member_comp_inclusion_eq_finsum hN₁ _ hU hab (by simp)]
  refine finsum_congr fun ⟨χ, hχ⟩ => ?_
  have hker := Subgroup.isOpen_mono hχ (hN₁.of_le hle hU).isOpen
  rw [show 1 * χ = χ from one_mul χ, hV.member_mul_left hopen hker ⟨x, hx⟩,
    hW.member_mul_left hopen hker ⟨x, hx⟩]
  exact congrArg _ (hc ⟨U, hopen, hd.trans hNU⟩ hNU χ hker)

end Level

variable {Φ : Extension (SurfaceGroup p g) G} {C : Chain p g G} (c : C.Cone Φ) {V : Family p Φ.group}
  {V₀ : ∀ k, Family p (C.level k).group}

theorem exists_extends
    (h : ∀ k (N : Subgroup (C.level k).group) [N.Normal], IsOpenIn N (C.level k).kernel →
      ∀ e, V₀ (k + 1) (N.comap (C.down k).hom.toMonoidHom) e = V₀ k N ((C.down k).hom e)) :
    ∃ V, ∀ k, Extends (c.toLevel k) V (V₀ k) := by
  refine ⟨fun N e => Filter.atTop.limUnder fun j =>
    V₀ j (N.map (c.toLevel j).hom.toMonoidHom) ((c.toLevel j).hom e), fun k N _ hN => funext fun e =>
      (tendsto_atTop_of_eventually_const (i₀ := k) fun j hj => ?_).limUnder_eq⟩
  obtain ⟨M, -, -, hM, he⟩ : ∃ M : Subgroup (C.level j).group, M.Normal ∧ IsOpenIn M (C.level j).kernel ∧
      M.comap (c.toLevel j).hom.toMonoidHom = N.comap (c.toLevel k).hom.toMonoidHom ∧
      V₀ j M ((c.toLevel j).hom e) = V₀ k N ((c.toLevel k).hom e) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨N, ‹_›, hN, rfl, rfl⟩
    | succ j _ ih =>
      obtain ⟨M, _, hM, hMN, he⟩ := ih
      refine ⟨M.comap (C.down j).hom.toMonoidHom, inferInstance, (C.down j).isOpenIn_comap hM,
        .trans (Subgroup.ext fun x => by simp [c.compatible]) hMN, ?_⟩
      rw [h j M hM, c.compatible, he]
  rw [← hM, Subgroup.map_comap_eq_self_of_surjective (c.toLevel j).surjective, he]

theorem hasNonzeroWeights_of_extends (h₀ : ∀ k, HasNonzeroWeights (C.level k) (V₀ k))
    (hV : ∀ k, Extends (c.toLevel k) V (V₀ k)) : HasNonzeroWeights Φ V := by
  intro N _ hN
  obtain ⟨k, M, _, hM, rfl⟩ := Forms.exists_eq_comap c hN
  obtain ⟨n, r, hr, he⟩ := h₀ k M hM
  rw [hV k M hM]
  exact ⟨n, r.comp (c.toLevel k).hom, fun _ => hr _, (c.toLevel k).surjective.exists.1 he⟩

theorem isTwist_of_extends (h : Setting ρ Φ) (h₀ : ∀ k, IsIntegralFamily ρ (C.level k) (V₀ k))
    (htwist : ∀ k, IsGenericTwist (C.level k) (V₀ k) ((C.down k).family p))
    (hV : ∀ k, Extends (c.toLevel k) V (V₀ k)) : IsTwist ρ Φ V := by
  refine ⟨isIntegralOn_of_extends c h₀ hV, fun N _ hN => ?_⟩
  obtain ⟨k, hk⟩ := exists_derived_le hN
  have hd {j : ℕ} (hj : k + 1 ≤ j) : derived Φ.kernel j ≤ N ⊓ derived Φ.kernel 1 :=
    le_inf ((derived_antitone Φ.isClosed_kernel (by omega)).trans hk)
      (derived_antitone Φ.isClosed_kernel (by omega))
  let f := c.toLevel (k + 1)
  have hX := h.standing f (Nat.succ_pos _)
  obtain ⟨M, _, hM, rfl⟩ := exists_comap_eq f hN ((hd (Nat.le_succ _)).trans inf_le_left)
  filter_upwards [(Large.tendsto f.hom).eventually (eventually_eq_of_commutator_le hX (by omega) (h₀ _)
    (lefschetzStep hX ⟨_, C.down _⟩) (htwist _) hM
    ((derived_le_comap_iff f).1 ((hd le_rfl).trans inf_le_left)))] with e he N₁ _ hN₁ hle x hx
  obtain ⟨M₁, _, hM₁, rfl⟩ := exists_comap_eq f hN₁ ((hd (Nat.le_succ _)).trans hle)
  rw [hV _ M₁ hM₁, extends_homologyTrace c _ M₁ hM₁]
  simp only [map_mul]
  refine he M₁ hM₁ ?_ _ (f.apply_mem_kernel.2 hx)
  rw [← f.map_kernel, ← Subgroup.map_comap_eq_self_of_surjective (f := f.hom.toMonoidHom) f.surjective M,
    ← Subgroup.map_commutator, Subgroup.map_le_iff_le_comap]
  exact (le_inf (Subgroup.commutator_le_left _ _)
    ((Subgroup.commutator_mono hN.le le_rfl).trans (Subgroup.le_topologicalClosure _))).trans hle

theorem normalisationTheorem_of
    (H : ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G)
      (Φ : Extension (SurfaceGroup p g) G), Setting ρ Φ → EqualityStep ρ Φ) : NormalisationTheorem := by
  intro p g _ G ρ C V₀ hg hp hmultiplier hρ hasymmetric h₀ hcompatible k N _ hN
  have c := C.limitCone
  have h : Setting ρ C.limit := ⟨by omega, hp, (c.toLevel 0).liesOver hρ⟩
  obtain ⟨V, hV⟩ := exists_extends c hcompatible
  have heq := H p g G ρ _ h hg (((c.toLevel 1).isAsymmetric_iff le_rfl).2 hasymmetric) hmultiplier V
    (isTwist_of_extends c h (fun k => (h₀ k).1) (fun k => (h₀ k).2.2) hV)
    (hasNonzeroWeights_of_extends c (fun k => (h₀ k).2.1) hV) _ ((c.toLevel k).isOpenIn_comap hN)
  rw [hV k N hN, extends_homologyTrace c k N hN] at heq
  exact (c.toLevel k).surjective.injective_comp_right heq

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist

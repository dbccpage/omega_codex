import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.PadicSection.RationalPoint.SenLimit
import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology Filter

namespace Tame

variable {p : ℕ} [Fact p.Prime] {E n : Type} [Group E] [TopologicalSpace E] [Fintype n]
  [DecidableEq n] {N : Subgroup E} {r : E → Matrix n n ℚ_[p]}

def IsHodgeTateOn (c : E →* padicAbsGaloisGroup p) (r : E → Matrix n n ℚ_[p]) (T : Subgroup E) : Prop :=
  Submodule.span ℂ_[p] {v | ∃ k ≤ 1, ∀ᶠ x in 𝓝 1, x ∈ T → twist (r x) k (c x) v = v} = ⊤

theorem IsRepOn.exists_pullback (hr : IsRepOn N r) {c : E →* padicAbsGaloisGroup p} (hc : Continuous c)
    {H : Type} [Group H] [TopologicalSpace H] (ι : H →* padicAbsGaloisGroup p) (hι : IsOpenEmbedding ι)
    (t : H →* E) (ht : Continuous t) (hct : ∀ σ, c (t σ) = ι σ) :
    ∃ ρ, IsRepOn ((N.comap t).map ι) ρ ∧ (∀ σ, ρ (ι σ) = r (t σ)) ∧
      (IsHodgeTate (fun σ : padicInertiaSubgroup p => ρ σ) ↔ IsHodgeTateOn c r t.range) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : padicAbsGaloisGroup p → _, ∀ σ, ρ (ι σ) = r (t σ) :=
    ⟨_, hι.injective.extend_apply (r ∘ t) 1⟩
  have hρ : IsRepOn ((N.comap t).map ι) ρ := by
    refine ⟨hι.isOpenMap _ (hr.isOpen.preimage ht), hι.continuousOn_image_iff.2 ?_,
      by simpa [hr.map_one] using e 1, ?_⟩
    · exact (hr.continuousOn.comp ht.continuousOn fun _ h => h).congr fun σ _ => e σ
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← ι.map_mul, e, e, e, t.map_mul, hr.map_mul _ ha _ hb]
  have hind : IsInducing t := .of_comp ht hc (by rw [show c ∘ t = ι from funext hct]; exact hι.isInducing)
  have key (k v) : (∀ᶠ σ in 𝓝 1, twist (ρ σ) k σ v = v) ↔
      ∀ᶠ x in 𝓝 1, x ∈ t.range → twist (r x) k (c x) v = v := by
    rw [← ι.map_one, ← hι.map_nhds_eq, eventually_map, hind.nhds_eq_comap, eventually_comap, t.map_one]
    simp +contextual only [e, MonoidHom.mem_range, forall_exists_index]
    simp +contextual only [← hct]
  exact ⟨ρ, hρ, e, by simp only [hρ.isHodgeTate_iff, key, IsHodgeTateOn]⟩

theorem relIndex_subgroupOf_dvd {G : Type} [Group G] {Γ : Subgroup G} (H A : Subgroup Γ) [A.Normal]
    (I : Subgroup G) [I.Normal] :
    ((H.map Γ.subtype).subgroupOf I).relIndex ((A.map Γ.subtype).subgroupOf I) ∣ H.index := by
  have e : A.map Γ.subtype ⊓ I = (A ⊓ I.subgroupOf Γ).map Γ.subtype :=
    SetLike.coe_injective (Set.image_inter_preimage Γ.subtype A I).symm
  rw [Subgroup.subgroupOf, Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, e,
    Subgroup.relIndex_map_map_of_injective _ _ Γ.subtype_injective]
  exact relIndex_dvd_index _ _

variable [IsTopologicalGroup E] [CompactSpace E]

theorem IsRepOn.eventually_norm_sub_le (hr : IsRepOn N r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 1, ∀ x ∈ N, ∀ i j, ‖r (x * y) i j - r x i j‖ ≤ η := by
  refine (N.isClosed_of_isOpen hr.isOpen).isCompact.eventually_forall_of_forall_eventually
    fun x hx => eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have h := (hr.continuousAt_apply hx i j).tendsto
  exact ((h.comp ((continuous_snd.mul continuous_fst).tendsto' (1, x) x (mul_one x))).sub
    (h.comp (continuous_snd.tendsto (1, x)))).norm.eventually_le_const (by simpa using hη)

theorem IsRepOn.isHodgeTateOn_of_limit [TotallyDisconnectedSpace E] (hr : IsRepOn N r) (hp : p ≠ 2)
    {c : E →* padicAbsGaloisGroup p} (hc : Continuous c) {Γ : Subgroup (padicAbsGaloisGroup p)}
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {s : Γ →* E} (hs : Continuous s) (hcs : ∀ σ, c (s σ) = σ)
    (h : ∀ O : OpenNormalSubgroup E, ∃ (H : Subgroup Γ) (t : H →* E), IsOpen (H : Set Γ) ∧
      ¬ p ∣ H.index ∧ Continuous t ∧ (∀ σ, c (t σ) = σ.1.1) ∧ (∀ σ : H, (s σ)⁻¹ * t σ ∈ O) ∧
      IsHodgeTateOn c r t.range) : IsHodgeTateOn c r s.range := by
  obtain ⟨A, hA⟩ := ProPGrothendieck.SenTheoryCharts.exists_openNormalSubgroup_of_eventually_nhds_one (hr.isOpen.eventually_mem N.one_mem)
  replace hr := hr.of_le (K := A.toSubgroup) A.isOpen hA
  obtain ⟨ρ, hρ, e, hiff⟩ := hr.exists_pullback hc Γ.subtype hΓ.isOpenEmbedding_subtypeVal s hs hcs
  refine hiff.1 (IsTameLimit.isHodgeTate hp (fun η hη => ?_) (hρ.subgroupOf _))
  obtain ⟨O, hO⟩ := ProPGrothendieck.SenTheoryCharts.exists_openNormalSubgroup_of_eventually_nhds_one ((A.isOpen.eventually_mem A.one_mem).and (hr.eventually_norm_sub_le hη))
  obtain ⟨H, t, hH, hi, ht, hct, hst, hHT⟩ := h O
  obtain ⟨ρ', hρ', e', hiff'⟩ := hr.exists_pullback hc (Γ.subtype.comp H.subtype)
    (hΓ.isOpenEmbedding_subtypeVal.comp hH.isOpenEmbedding_subtypeVal) t ht hct
  let D := H.map Γ.subtype ⊓ (A.toSubgroup.comap s).map Γ.subtype
  have hD : ∀ σ ∈ D, ∃ τ : H, τ.1.1 = σ ∧ s τ ∈ A := by
    rintro _ ⟨⟨τ, hτ, rfl⟩, hτA⟩
    exact ⟨⟨τ, hτ⟩, rfl, (Subgroup.mem_map_iff_mem Γ.subtype_injective).1 hτA⟩
  refine ⟨D.subgroupOf _, fun _ h => h.2, fun σ => ρ' σ, fun hd => hi (hd.trans ?_),
    (hρ'.of_le (K := D) ((hΓ.isOpenMap_subtype_val _ hH).inter hρ.isOpen) fun σ hσ => ?_).subgroupOf _,
    hiff'.2 hHT, fun σ hσ i j => ?_⟩
  · have := AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.padicInertiaSubgroup_normal (p := p)
    exact (Subgroup.inf_relIndex_right ((H.map Γ.subtype).subgroupOf _) _).dvd.trans
      (relIndex_subgroupOf_dvd H (A.toSubgroup.comap s) _)
  · obtain ⟨τ, rfl, hτ⟩ := hD σ hσ
    exact ⟨τ, (A.toSubgroup.mul_mem_cancel_left (A.inv_mem hτ)).1 (hO _ (hst τ)).1, rfl⟩
  · obtain ⟨τ, hτσ, hτ⟩ := hD σ hσ
    have := (hO _ (hst τ)).2 _ hτ i j
    rw [mul_inv_cancel_left, ← e, ← e'] at this
    simp only [← hτσ]
    exact this

end Tame

open Tame in
theorem tameLimitStep : TameLimitStep := by
  intro p _ Γ g Δ E P E₂ _ _ _ _ _ _ _ _ _ _ _ _ M U s hp _ hΓ hs hπs h V hV
  obtain ⟨n, _, _, ⟨b⟩⟩ := exists_homologyBasis p (Set.toFinite _) (ProPGrothendieck.CuspidalExtension.liftingFiniteQuotients_DN_holds p _ _ P U.N.S) hV
  have hq : IsOpenQuotientMap U.N.π := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (U.N.π.continuous.isClosedMap.isQuotientMap U.N.π.continuous U.N.surj)
  obtain ⟨N, r, hr, hrV⟩ := b.exists_monodromy hV U.N.j.toMonoidHom
    (U.N.j.continuous.isClosedEmbedding U.N.inj).isEmbedding U.N.π.toMonoidHom hq.isOpenMap U.N.ex
  let c := Γ.subtype.comp M.π.toMonoidHom
  have key (T : Subgroup E) (ψ : V → ℂ_[p]) (hψ : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp p V ψ) :
      (∃ (k : ℤ) (O : Subgroup E₂), (k = 0 ∨ k = 1) ∧ IsOpen (O : Set E₂) ∧ ∀ e ∈ O, U.N.π e ∈ T →
        ∀ (u : V) (y : P), U.N.j y = e * U.N.j u * e⁻¹ → ∃ hy : y ∈ V,
          ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi p (c (U.N.π e)) ^ k * c (U.N.π e) • ψ u) ↔
      ψ ∘ b.elem ∈ {v | ∃ k ≤ 1, ∀ᶠ x in 𝓝 1, x ∈ T → twist (r x) k (c x) v = v} := by
    rw [← map_one U.N.π, ← hq.map_nhds_eq]
    constructor
    · rintro ⟨k, O, hk, hO, a⟩
      lift k to ℕ using by omega
      simp only [zpow_natCast] at a
      refine ⟨k, by omega, eventually_map.2 ?_⟩
      filter_upwards [hrV, hO.eventually_mem O.one_mem] with e he heO heT
      exact (he ψ hψ k _).2 (a e heO heT)
    · rintro ⟨k, hk, a⟩
      obtain ⟨O, hO⟩ := ProPGrothendieck.SenTheoryCharts.exists_openNormalSubgroup_of_eventually_nhds_one (hrV.and (eventually_map.1 a))
      refine ⟨k, O.toSubgroup, by omega, O.isOpen, fun e he heT => ?_⟩
      rw [zpow_natCast]
      exact ((hO e he).1 ψ hψ k _).1 ((hO e he).2 heT)
  refine (b.span_iff (key s.range)).2 (hr.isHodgeTateOn_of_limit hp (c := c)
    (continuous_subtype_val.comp M.π.continuous) hΓ hs (fun σ => congrArg Subtype.val (hπs σ))
    fun O => ?_)
  obtain ⟨H, t, hH, hi, ht, hπt, hst, hHT⟩ := h O.toSubgroup inferInstance O.isOpen
  exact ⟨H, t, hH, hi, ht, fun σ => congrArg Subtype.val (hπt σ), hst,
    (b.span_iff (key t.range)).1 (hHT V hV)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point

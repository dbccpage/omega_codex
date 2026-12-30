import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

private theorem exists_locallyConstant_semiInvariant (hL : ProfiniteActionLemma2) {G X A : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] [Group A] (c : G →* A) (hc : IsLocallyConstant c)
    (h : ∀ (x : G) (t : X), x • t = t → c x = 1) : ∃ ω : X → A, IsLocallyConstant ω ∧ ∀ (x : G) t, ω (x • t) = c x * ω t := by
  classical
  have hK : IsCompact {z : G × X | c z.1 ≠ 1} := by
    have : IsLocallyConstant fun z : G × X => c z.1 := hc.comp_continuous continuous_fst
    exact (this.isOpen_fiber 1).isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun V : {V : Set X // IsClopen V} => {z : G × X | z.2 ∈ V.1 ∧ z.1 • z.2 ∈ V.1ᶜ})
    (fun V => (V.2.isOpen.preimage continuous_snd).inter (V.2.compl.isOpen.preimage continuous_smul))
    (fun z hz => by
      have hne : z.2 ≠ z.1 • z.2 := fun e => hz (h _ _ e.symm)
      obtain ⟨V, hV, h1, h2⟩ := exists_isClopen_of_totally_separated hne
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, h1, h2⟩)
  have hφ : IsLocallyConstant fun (t : X) (V : s) => (t ∈ V.1.1 : Prop) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have : ∀ V : s, ∀ᶠ y in nhds t, (y ∈ V.1.1) = (t ∈ V.1.1) := fun V => by
      by_cases ht : t ∈ V.1.1
      · filter_upwards [V.1.2.isOpen.mem_nhds ht] with y hy
        exact propext (iff_of_true hy ht)
      · filter_upwards [V.1.2.compl.isOpen.mem_nhds ht] with y hy
        exact propext (iff_of_false hy ht)
    filter_upwards [Filter.eventually_all.2 this] with y hy
    exact funext hy
  obtain ⟨Y, _, _, π, hπ, hsu, he, hf⟩ := hL G X _ _ hφ
  have hY : ∀ (x : G) (y : Y), x • y = y → c x = 1 := by
    intro x y hy
    obtain ⟨t, rfl⟩ := hsu y
    by_contra hx
    have := hs (show (x, t) ∈ _ from hx)
    simp only [Set.mem_iUnion] at this
    obtain ⟨V, hV, h1, h2⟩ := this
    have e := congrFun (hf _ _ ((he x t).trans hy)) ⟨V, hV⟩
    exact h2 (e.symm ▸ h1)
  have hr : ∀ y : Y, ∃ g : G, g • (Quotient.mk (MulAction.orbitRel G Y) y).out = y := fun y =>
    (MulAction.orbitRel G Y).symm (Quotient.mk_out (s := MulAction.orbitRel G Y) y)
  choose r hr using hr
  refine ⟨fun t => c (r (π t)), hπ.comp fun y => c (r y), fun x t => ?_⟩
  simp only [he]
  have e : Quotient.mk (MulAction.orbitRel G Y) (x • π t) = Quotient.mk (MulAction.orbitRel G Y) (π t) :=
    Quotient.sound (MulAction.mem_orbit _ x)
  have h1 := hr (x • π t)
  rw [e] at h1
  have := hY ((r (x • π t))⁻¹ * (x * r (π t))) (Quotient.mk (MulAction.orbitRel G Y) (π t)).out (by
    rw [mul_smul, mul_smul, hr, inv_smul_eq_iff, h1])
  rwa [map_mul, map_inv, inv_mul_eq_one, map_mul] at this

private theorem exists_padicInt_toZModPow_eq {p : ℕ} [Fact p.Prime] (a : ∀ k, ZMod (p ^ k))
    (h : ∀ k, ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) (a (k + 1)) = a k) :
    ∃ x : ℤ_[p], ∀ k, PadicInt.toZModPow k x = a k := by
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => PadicInt.toZModPow (p := p) k ⁻¹' {a k})
    (fun k x hx => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [← h k, ← hx, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ k.le_succ])
    (fun k => by
      obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) (a k)
      exact ⟨x, hx⟩)
    ((isLocallyConstant_toZModPow₉ 0).isClosed_fiber _).isCompact (fun k => (isLocallyConstant_toZModPow₉ k).isClosed_fiber _)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, fun k => Set.mem_iInter.1 hx k⟩

theorem limitOfLevels_OW_of_LV : ProfiniteActionLemma2 → ProfiniteActionLemma3 := by
  intro hL p _ G X _ _ _ _ _ _ _ _ _ χ hχ h
  let c : ∀ k, G →* (ZMod (p ^ k))ˣ := fun k => (Units.map (PadicInt.toZModPow k).toMonoidHom).comp χ
  have hcv : ∀ k x, (c k x : ZMod (p ^ k)) = PadicInt.toZModPow k (χ x : ℤ_[p]) := fun _ _ => rfl
  have hc : ∀ k, IsLocallyConstant (c k) := fun k =>
    IsLocallyConstant.desc _ Units.val ((isLocallyConstant_toZModPow₉ k).comp_continuous (Units.continuous_val.comp hχ)) Units.val_injective
  let T : ℕ → Type := fun k => {ω : X → (ZMod (p ^ k))ˣ // IsLocallyConstant ω ∧ ∀ (x : G) t, ω (x • t) = c k x * ω t}
  have h0 : ∀ k, Nonempty (T k) := fun k => by
    obtain ⟨ω, hω⟩ := exists_locallyConstant_semiInvariant hL (X := X) (c k) (hc k) (fun x t e => by simp [c, h x t e])
    exact ⟨⟨ω, hω⟩⟩
  let ρ : ∀ k, (ZMod (p ^ (k + 1)))ˣ →* (ZMod (p ^ k))ˣ := fun k => ZMod.unitsMap (pow_dvd_pow p k.le_succ)
  have hρ : ∀ k x, ρ k (c (k + 1) x) = c k x := fun k x => by
    refine Units.ext ?_
    rw [hcv, ← PadicInt.cast_toZModPow _ _ k.le_succ]
    rfl
  have h1 : ∀ k (ω : T k), ∃ ω' : T (k + 1), ∀ t, ρ k (ω'.1 t) = ω.1 t := by
    intro k ω
    haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨s, hs⟩ := (ZMod.unitsMap_surjective (pow_dvd_pow p k.le_succ)).hasRightInverse
    obtain ⟨η⟩ := h0 (k + 1)
    refine ⟨⟨fun t => η.1 t * s ((ρ k (η.1 t))⁻¹ * ω.1 t), η.2.1.comp₂ ω.2.1 fun a b => a * s ((ρ k a)⁻¹ * b), fun x t => ?_⟩, fun t => ?_⟩
    · simp only [η.2.2, ω.2.2, map_mul, hρ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · have := hs ((ρ k (η.1 t))⁻¹ * ω.1 t)
      simp only [map_mul]
      rw [show ρ k (s _) = _ from this, mul_inv_cancel_left]
  choose N hN using h1
  let w : ∀ k, T k := fun k => Nat.rec (h0 0).some N k
  have hw : ∀ k t, ρ k ((w (k + 1)).1 t) = (w k).1 t := fun k t => hN k (w k) t
  choose a ha using fun t => exists_padicInt_toZModPow_eq (fun k => ((w k).1 t : ZMod (p ^ k))) fun k => congrArg Units.val (hw k t)
  choose b hb using fun t => exists_padicInt_toZModPow_eq (fun k => (((w k).1 t)⁻¹ : (ZMod (p ^ k))ˣ).1) fun k =>
    congrArg Units.val (((ρ k).map_inv _).trans (congrArg (·⁻¹) (hw k t)))
  have hab : ∀ t, a t * b t = 1 := fun t => PadicInt.ext_of_toZModPow.1 fun k => by
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨fun t => ⟨a t, b t, hab t, (mul_comm _ _).trans (hab t)⟩, Units.continuous_iff.2 ⟨?_, ?_⟩, fun x t => Units.ext ?_⟩
  · refine continuous_of_isLocallyConstant_toZModPow₂ a fun k => ?_
    simp only [ha]
    exact (w k).2.1.comp Units.val
  · refine continuous_of_isLocallyConstant_toZModPow₂ b fun k => ?_
    simp only [hb]
    exact (w k).2.1.comp fun u => (u⁻¹ : (ZMod (p ^ k))ˣ).1
  · change a (x • t) = χ x * a t
    refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    rw [map_mul, ha, ha, (w k).2.2, Units.val_mul, hcv]
end ProPGrothendieck.CuspidalExtension

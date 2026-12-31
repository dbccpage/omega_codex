import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.BaseLayers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.LocalInvariants
noncomputable section
namespace ArtinSoluble.R.LayerTower
open Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B : D.Layer} {Z S : Set (Place p)}

abbrev loc (B : D.Layer) (v : Place p) : Subgroup D.GK := (v.D ⊓ B.U).subgroupOf D.K

theorem loc_conj (g : D.GK) {v : Place p} {x : D.GK} (hx : x ∈ loc B ((g : 𝔾 p) • v)) : g⁻¹ * x * g ∈ loc B v :=
  ⟨Place.mem_D_smul.1 hx.1, (inferInstance : B.sub.Normal).conj_mem' x hx.2 g⟩

theorem inertiaOff_conj (hS : IsStable D.K S) {t : D.GK} (ht : t ∈ inertiaOff D S) (g : D.GK) :
    g⁻¹ * t * g ∈ inertiaOff D S :=
  let ⟨w, hw, ht⟩ := ht
  ⟨(g : 𝔾 p)⁻¹ • w, by rwa [hS.smul_mem_iff (inv_mem g.2)], by simpa [Place.mem_I_smul, mul_assoc] using ht⟩

theorem inertiaOff_union {t : D.GK} (ht : t ∈ inertiaOff D (S ∪ Z)) : t ∈ inertiaOff D S :=
  let ⟨w, hw, ht⟩ := ht; ⟨w, fun e => hw (.inl e), ht⟩

theorem level_union (hZ : IsPrimeSet D.Kc Z) : IsLevel D.K (pPlaces p ∪ Z) :=
  (isLevel_pPlaces _).union (hZ.mono D.setting_le_conjugationFixedField)

theorem base_step (hB : T.Bot B) (hZ : IsPrimeSet D.Kc Z) {c : D.GK → D.GK → ZMod p} (hc : Coc B.U c)
    (hJ : Inv2 (inertiaOff D (pPlaces p ∪ Z)) B.sub c) (β : Place p → D.GK → ZMod p)
    (hβ : ∀ v ∈ Z, Triv (v.D ⊓ B.U) c (β v)) :
    ∃ B', T.Ext Z B B' ∧ ∃ b, Triv B'.U c b ∧ Inv1 (inertiaOff D (pPlaces p ∪ Z)) B'.sub b ∧
      ∀ w ∈ Z, ∃ v ∈ Z, ∃ g ∈ B.sub, g • v = w ∧
        ∀ x ∈ loc B w, b x = β v (g⁻¹ * x * g) + c x g - c g (g⁻¹ * x * g) := by
  obtain ⟨B₁, h₁, hdeg⟩ := exists_degree hB hZ
  have l₁ : B₁.sub ≤ B.sub := fun _ h => h₁.le h
  obtain ⟨S₁, hS₁, hu⟩ := B₁.U.exists_level
  have hS : IsLevel D.K (S₁ ∪ (Z ∪ T.Φ)) := (hS₁.mono le_top).union ((primeSet_Φ T hZ).mono D.setting_le_conjugationFixedField)
  have hc₁ : Coc B₁.U c := ⟨hc.1, fun x hx y hy z hz => hc.2 x (l₁ hx) y (l₁ hy) z (l₁ hz)⟩
  have hJ₁ : Inv2 (inertiaOff D (pPlaces p ∪ Z)) B₁.sub c := fun t ht h x hx y hy => hJ t ht (l₁ h) x (l₁ hx) y (l₁ hy)
  have hβ₁ : ∀ v ∈ Z, Triv (v.D ⊓ B₁.U) c (β v) := fun v hv => h₁.D_eq hv ▸ hβ v hv
  obtain ⟨Q₁, hQ₁, hn₁, b₀, hb₀, hb₀I⟩ := hc₁.triv_of_local B₁.le_K ((level_union hZ).mono B₁.le_K) hS.1 hJ₁
    fun v hv => (em (v ∈ Z)).elim (fun e => ⟨_, hβ₁ v e⟩) fun e =>
      hc.triv_of_degree B.le_K h₁.le (hdeg v (hv.resolve_right e) e)
  obtain ⟨Q₂, hQ₂, hn₂, hon⟩ := gw B₁.le_K (hS.mono B₁.le_K) (pow_one p).symm
  have hZ₁ : IsPrimeSet B₁.U Z := hZ.mono (B₁.le_K.trans D.setting_le_conjugationFixedField)
  obtain ⟨n, v, hv⟩ := hZ₁.exists_reps
  let ι (i : Fin n) : ↥((v i).D ⊓ B₁.U) →* D.GK := Subgroup.inclusion fun _ h => B₁.le_K h.2
  obtain ⟨F, hF, -, hFI⟩ := hon.anti hZ₁.stable (fun _ h => .inr (.inl h)) v hv.mem hv.inj fun i =>
    ⟨MonoidHom.mk' (fun x => .ofAdd (β (v i) (ι i x) - b₀ (ι i x))) fun x y => by
      rw [← ofAdd_add, map_mul]; congr 1
      linear_combination hb₀.2 (ι i x) x.2.2 (ι i y) y.2.2 - (hβ₁ _ (hv.mem i)).2 (ι i x) x.2 (ι i y) y.2,
      continuous_ofAdd.comp (((hβ₁ _ (hv.mem i)).1.sub hb₀.1).comp (continuous_subtype_val.subtype_mk _))⟩
  obtain ⟨χ, hχc, hχ⟩ := exists_extension (D := D) (continuous_toAdd.comp F.continuous)
  have hχm : ∀ x ∈ B₁.sub, ∀ y ∈ B₁.sub, χ (x * y) = χ x + χ y := fun x hx y hy => by
    rw [hχ x hx, hχ y hy, hχ (x * y) (B₁.sub.mul_mem hx hy)]; exact map_mul F ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨b, hb, hbv, hbI⟩ : ∃ b, Triv B₁.U c b ∧ (∀ i, ∀ x ∈ loc B₁ (v i), b x = β (v i) x) ∧
      ∀ w ∉ pPlaces p ∪ Z, w ∉ Q₁ ∪ Q₂ → ∀ t ∈ B₁.sub, (t : 𝔾 p) ∈ w.I → b t = b 1 := by
    refine ⟨fun x => b₀ x + χ x, ⟨hb₀.1.add hχc, fun x hx y hy => ?_⟩, fun i x hx => ?_, fun w hw hQ t ht htI => ?_⟩
    · linear_combination hb₀.2 x hx y hy - hχm x hx y hy
    · have : χ x = β (v i) x - b₀ x := (hχ x hx.2).trans (hF i ⟨x, hx.2⟩ hx.1)
      linear_combination this
    · have : χ t = 0 := (hχ t ht).trans (hFI w (fun e => e.elim (hw <| .inr ·) (hQ <| .inr ·)) ⟨t, ht⟩ htI)
      have h1 : χ 1 = 0 := by simpa using hχm 1 (one_mem _) 1 (one_mem _)
      linear_combination this - h1 + hb₀I t ⟨w, fun e => e.elim hw (hQ <| .inl ·), htI⟩ ht
  have hn : ∀ w ∈ Q₁ ∪ Q₂, D.Good w ∧ w.IsMoving ∧ w ∉ S₁ ∪ (Z ∪ T.Φ) := fun w hw => hw.elim (hn₁ w) (hn₂ w)
  obtain ⟨B₂, h₂, hroot⟩ := absorb h₁.bot hZ (hQ₁.union hQ₂).finite fun w hw =>
    ⟨(hn w hw).1, (hn w hw).2.1, fun e => (hn w hw).2.2 (.inr (.inr e)), fun e => (hn w hw).2.2 (.inr (.inl e))⟩
  have l₂ : B₂.sub ≤ B₁.sub := fun _ h => h₂.le h
  have key : ∀ t ∈ inertiaOff D (pPlaces p ∪ Z), t ∈ B₁.sub → ∀ x ∈ B₁.sub, b (x * t) = b x + (b t - b 1) := by
    intro t ht htB x hx
    have e1 := (hJ₁ t ht htB x hx 1 (one_mem _)).2
    have e2 := hb.2 x hx 1 (one_mem _)
    rw [one_mul] at e1; rw [mul_one] at e2
    linear_combination e2 - e1 - hb.2 x hx t htB
  refine ⟨B₂, h₁.trans h₂, b, ⟨hb.1, fun x hx y hy => hb.2 x (l₂ hx) y (l₂ hy)⟩, ?_, fun w hw => ?_⟩
  · rintro t ⟨w, hw, ht⟩ htB x hx
    by_cases hQ : w ∈ Q₁ ∪ Q₂
    · obtain ⟨y, hy, e⟩ := hroot w hQ t ht htB
      have hyB := hu w (fun e => (hn w hQ).2.2 (.inl e)) hy
      obtain ⟨y, rfl⟩ : ∃ y' : D.GK, ↑y' = y := ⟨⟨y, B₁.le_K hyB⟩, rfl⟩
      obtain rfl : y ^ p = t := Subtype.ext e
      have : ∀ k : ℕ, b (x * y ^ k) = b x + k * (b y - b 1) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← mul_assoc, key y ⟨w, hw, hy⟩ hyB _ (mul_mem (l₂ hx) (B₁.sub.pow_mem hyB k)), ih]
          push_cast; ring
      simp [this]
    · simp [key t ⟨w, hw, ht⟩ (l₂ htB) x (l₂ hx), hbI w hw hQ t (l₂ htB) ht]
  · obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
    obtain ⟨g, rfl⟩ : ∃ g' : D.GK, ↑g' = g := ⟨⟨g, B₁.le_K hg⟩, rfl⟩
    refine ⟨v i, hv.mem i, g, l₁ hg, rfl, fun x hx => ?_⟩
    rw [loc, ← h₁.D_eq hw] at hx
    have hx' := loc_conj g hx
    rw [← hbv i _ hx', ← hb.2 x hx.2 g hg, ← hb.2 g hg (g⁻¹ * x * g) hx'.2, show g * (g⁻¹ * x * g) = x * g by group]
    ring

theorem sys (hZ : IsPrimeSet D.Kc Z) {B₁ : D.Layer} (h₁ : T.Ext Z B B₁) :
    Sys p (loc B) Z (inertiaOff D (pPlaces p ∪ Z)) B₁.sub fun H => ∃ B', T.Ext Z B₁ B' ∧ H = B'.sub where
  le := by rintro _ ⟨B', h, rfl⟩ x hx; exact h.le hx
  loc_le := by rintro _ ⟨B', h, rfl⟩ v hv x hx; exact (h₁.trans h).split v hv hx
  loc_conj g _ _ _ hx := loc_conj g hx
  inertia_conj _ ht g _ := inertiaOff_conj (level_union hZ).stable ht g
  base := by
    rintro _ ⟨B', h, rfl⟩ c hcc hc hJ Λ hne hconj
    choose! β hβΛ hβ using hne
    obtain ⟨B'', h', b, hb, hbJ, hbZ⟩ := base_step h.bot hZ ⟨hcc, hc⟩ hJ β fun v hv => by
      rw [(h₁.trans h).D_eq hv]; exact hβ v hv
    refine ⟨_, ⟨B'', h.trans h', rfl⟩, fun _ hx => h'.le hx, b, hb.1, hb.2, hbJ, fun w hw => ?_⟩
    obtain ⟨v, hv, g, hg, rfl, e⟩ := hbZ w hw
    rw [loc, (h₁.trans h).D_eq hw] at e
    exact hconj v hv _ (hβΛ v hv) g hg b e

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] {ρ : Representation A D.GK M}

theorem exists_inst (hρ : T.IsModule ρ) : ∃ (_ : TopologicalSpace M) (_ : DistribMulAction D.GK M),
    DiscreteTopology M ∧ ContinuousSMul D.GK M ∧ ∀ g m, ρ g m = g • m := by
  let _ : TopologicalSpace M := ⊥
  have hd : DiscreteTopology M := ⟨rfl⟩
  let a := DistribMulAction.compHom M ρ
  refine ⟨⊥, a, hd, continuousSMul_iff_stabilizer_isOpen.2 fun m => ?_, fun _ _ => rfl⟩
  obtain ⟨L, -, h⟩ := hρ.fixed m
  exact Subgroup.isOpen_mono (H₁ := L.sub) (fun g hg => h g hg) (L.U.isOpen.preimage continuous_subtype_val)

theorem exists_unram (hρ : T.IsModule ρ) (hB : T.Bot B) {s : Set M} (hs : s.Finite) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∀ t ∈ inertiaOff D (pPlaces p), t ∈ B'.sub → ∀ m ∈ s, ρ t m = m :=
  let ⟨_, _, hL, h⟩ := module_finite hρ hs
  let ⟨B', e, o⟩ := mem_exists_over hL hB
  ⟨B', e, fun t ⟨w, hw, ht⟩ htB m hm => (h m hm).2 t (o.unram w hw ⟨ht, htB⟩).1⟩

theorem solve [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction D.GK M] [ContinuousSMul D.GK M]
    (hs : ∀ g m, ρ g m = g • m) (hρ : T.IsModule ρ) (hB : T.Bot B) (hZ : IsPrimeSet D.Kc Z)
    (hram : Z ⊆ pPlaces p ∨ ∀ v ∉ pPlaces p, DiscreteCohomology.TrivialOn ρ (v.I ⊓ B.U))
    (N : AddSubgroup M) (hN : ∀ g : D.GK, ∀ a ∈ N, g • a ∈ N) (c : D.GK → D.GK → M)
    (hcc : Continuous (Function.uncurry c)) (hcN : ∀ x ∈ B.sub, ∀ y ∈ B.sub, c x y ∈ N) (hc : IsTwoCocycleOn₂ B.sub c)
    (hJ : Inv2 (inertiaOff D (pPlaces p ∪ Z)) B.sub c) (Λ : Place p → Set (D.GK → M))
    (hΛ : LocCond (loc B) Z B.sub N c Λ) :
    ∃ B', T.Ext Z B B' ∧ ∃ b : D.GK → M, Continuous b ∧ (∀ x, b x ∈ N) ∧
      (∀ x ∈ B'.sub, ∀ y ∈ B'.sub, d1 b x y = c x y) ∧ Inv1 (inertiaOff D (pPlaces p ∪ Z)) B'.sub b ∧
      ∀ v ∈ Z, b ∈ Λ v := by
  obtain ⟨n, v, hv⟩ := (hZ.mono (B.le_K.trans D.setting_le_conjugationFixedField) : IsPrimeSet B.U Z).exists_reps
  obtain ⟨W, hWN, hW, hst, hcW, hΛW⟩ := hΛ.exists_finite hN hcN
    (fun m => let ⟨k, hk⟩ := hρ.torsion m
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, hk⟩)
    (Set.finite_range v) (Set.range_subset_iff.2 hv.mem)
    (fun w hw => let ⟨i, g, hg, e⟩ := hv.surj w hw; ⟨⟨g, B.le_K hg⟩, hg, _, ⟨i, rfl⟩, e⟩)
    (fun _ _ h => h.2) (fun g _ _ _ hx => loc_conj g hx) hcc hc
  obtain ⟨B₁, h₁, hu⟩ : ∃ B', T.Ext Z B B' ∧ ∀ t ∈ inertiaOff D (pPlaces p), t ∈ B'.sub → ∀ m ∈ W, ρ t m = m :=
    hram.elim (fun l => (exists_unram hρ hB hW).imp fun _ h => ⟨h.1.anti l, h.2⟩)
      fun h => ⟨B, hB.ext_self, fun t ⟨w, hw, ht⟩ htB m _ => h w hw t ⟨ht, htB⟩ m⟩
  have l : B₁.sub ≤ B.sub := fun _ h => h₁.le h
  obtain ⟨_, L, -, hL⟩ := module_finite hρ hW
  obtain ⟨k, hk⟩ := (Layer.isGalPExt (le_top : L ≤ ⊤)).pow_mem
  simp only [hs] at hu hL
  obtain ⟨_, ⟨B', h', rfl⟩, -, b, hbc, hbW, r⟩ := (sys hZ h₁).solve ⟨one_smul _, fun x _ y _ => mul_smul x y⟩ W
    ⟨hW, fun g _ => hst g, fun a _ => hρ.torsion a, fun g hg => ⟨k, fun a ha => (hL a ha).2 _ (hk g (B₁.le_Kω hg))⟩,
      fun t ht => hu t (inertiaOff_union ht)⟩ B₁.sub ⟨_, h₁.bot.ext_self, rfl⟩ c hcc
    (fun x hx y hy => hcW x (l hx) y (l hy)) (fun x hx y hy z hz => hc x (l hx) y (l hy) z (l hz))
    (fun t ht h x hx y hy => hJ t ht (l h) x (l hx) y (l hy)) Λ (hΛW _ l)
  exact ⟨B', h₁.trans h', b, hbc, fun x => hWN (hbW x), r⟩

end ArtinSoluble.R.LayerTower

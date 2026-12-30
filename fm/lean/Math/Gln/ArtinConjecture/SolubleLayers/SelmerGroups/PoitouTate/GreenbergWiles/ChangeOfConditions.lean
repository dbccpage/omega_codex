import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.LocalConditions
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace} {n : ℕ}
  {inv : Subgroup GQ → QPlace → InvMap GQ} [Fintype ι] [Fintype κ]

variable (p inv) in
structure Base : Prop where
  loc : ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → ∀ v, LocalDuality (ratCyclotomicCharacter p) (v.D ⊓ U) (inv U v)
  euler : LocalEuler p
  sum : ∀ {U : Subgroup GQ} {ι : Type} [Fintype ι] {v : ι → QPlace}, ALevel p U v → ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A →
    ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) U c → IsRightInvariantTwoCochainOn U (InertiaOutsidePlaces U v) c → ∑ i, inv U (v i) A c = 0

variable (inv U v ρ ρ' B) in
def OneAt (x : ι → GQ → M) : Prop := (∀ i, Z1 ρ ((v i).D ⊓ U) (x i)) →
  (∀ h', Z1 ρ' U h' → (∀ j ∈ InertiaOutsidePlaces U v, h' j = 0) → ∑ i, inv U (v i) A (cupOneOne B (x i) h') = 0) →
  ∃ h, Z1 ρ U h ∧ (∀ j ∈ InertiaOutsidePlaces U v, h j = 0) ∧ ∀ i, OneCoboundary ρ ((v i).D ⊓ U) (h - x i)

variable (U v ρ) in
abbrev LevelCocycles : AddSubgroup (U → M) := Z (fil U (InertiaOutsidePlaces U v)) (res U ρ)
variable (U v ρ) in
abbrev ZcS : Set ((U → M) × (ι → M)) := TrivialisedCocycles (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ)

theorem card_ZcS_eq_card_levelCocycles_mul : Nat.card (ZcS ρ U v) =
    Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ (cob _ ρ).range} * ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) := by
  simp only [card_trivialisedCocycles, h0_dec, lz_mem_range_cob_iff_oneCoboundary]; rfl

theorem Base.switch (b : Base p inv) (hv : ALevel p U v) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v))
    {β : ∀ i, Loc ((v i).D ⊓ U) ρ →+ Loc ((v i).D ⊓ U) ρ' →+ A} (hβ : ∀ i, IsPair (inv U (v i)) B (β i))
    {L : ∀ i, AddSubgroup (↥((v i).D ⊓ U) → M)} {L' : ∀ i, AddSubgroup (↥((v i).D ⊓ U) → M')} (hL : ∀ i, Perp (β i) (L i) (L' i)) :
    ∃ r ≠ 0, Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i} * Nat.card M ^ Fintype.card ι * Nat.card (LevelCocycles ρ' U v) * r =
      Nat.card {h // h ∈ LevelCocycles ρ' U v ∧ ∀ i, lz (v i) h ∈ L' i} * (∏ i, Nat.card (L i)) * Nat.card (ZcS ρ U v) ∧
      (r = 1 ↔ ∀ x : ι → GQ → M, (∀ i, res _ (x i) ∈ L i) → OneAt ρ ρ' B U v inv x) := by
  have := d.finiteA; have := d.cyclic
  have := finite_Z hv.isOpen (dual_res d t (out_eps hv)).right
  have (i : ι) := finite_loc b.euler hv.isOpen (d.mono inf_le_right) (hL i).le
  obtain ⟨S, hS⟩ : ∃ S : AddSubgroup (U → M), ∀ h, h ∈ S ↔ h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i :=
    ⟨LevelCocycles ρ U v ⊓ ⨅ i, (L i).comap (lz (v i)), by simp⟩
  obtain ⟨f, hf⟩ : ∃ f : S × (ι → M) →+ ∀ i, L i, ∀ x i, (f x i).1 = lz (v i) x.1.1 - cob _ ρ (x.2 i) :=
    ⟨.mk' (fun x i => ⟨_, sub_mem (((hS _).1 x.1.2).2 i) ((hL i).cob (x.2 i))⟩)
      fun x y => funext fun i => Subtype.ext (by simp; abel), fun _ _ => rfl⟩
  let loc (i : ι) : LevelCocycles ρ' U v →+ Loc ((v i).D ⊓ U) ρ' := .mk' (fun h => ⟨_, localization_mem_Loc h.2⟩) fun _ _ => rfl
  obtain ⟨γ, hγ⟩ : ∃ γ : (∀ i, L i) →+ LevelCocycles ρ' U v →+ A, ∀ x h, γ x h = ∑ i, β i (AddSubgroup.inclusion (hL i).le (x i)) (loc i h) :=
    ⟨∑ i, (((β i).compl₂ (loc i)).comp (AddSubgroup.inclusion (hL i).le)).comp (Pi.evalAddMonoidHom _ i), by simp⟩
  have ker (y : ∀ i, L i) (x : ι → GQ → M) (z : ∀ i, Z1 ρ ((v i).D ⊓ U) (x i)) (e : ∀ i, res _ (x i) = (y i).1) :
      y ∈ γ.ker ↔ ∀ h', Z1 ρ' U h' → (∀ j ∈ InertiaOutsidePlaces U v, h' j = 0) → ∑ i, inv U (v i) A (cupOneOne B (x i) h') = 0 := by
    have (F : GQ → M') (z' : Z1 ρ' U F) (m) : γ y ⟨res U F, m⟩ = ∑ i, inv U (v i) A (cupOneOne B (x i) F) :=
      (hγ _ _).trans (Finset.sum_congr rfl fun i _ => (hβ i).eq _ _ (z i) (z'.mono inf_le_right) (e i) rfl)
    refine ⟨fun h F z' l => by rw [← this F z' (res_mem d.right.act.one z' l), h]; rfl, fun h => AddMonoidHom.ext fun ⟨k, hk⟩ => ?_⟩
    obtain ⟨F, z', l, rfl⟩ := exists_z1 hk
    exact (this F z' hk).trans (h F z' fun j hj => l j hj hj.1)
  have ran (y : ∀ i, L i) (x : ι → GQ → M) (e : ∀ i, res _ (x i) = (y i).1) :
      y ∈ f.range ↔ ∃ h, Z1 ρ U h ∧ (∀ j ∈ InertiaOutsidePlaces U v, h j = 0) ∧ ∀ i, OneCoboundary ρ ((v i).D ⊓ U) (h - x i) := by
    have r (F : GQ → M) (i : ι) : res ((v i).D ⊓ U) (F - x i) = lz (v i) (res U F) - (y i).1 := by rw [← e]; rfl
    simp only [← mem_cob, r]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨F, z, l, e⟩ := exists_z1 ((hS _).1 k.1.2).1
      exact ⟨F, z, fun j hj => l j hj hj.1, fun i => ⟨k.2 i, by rw [hf, e, sub_sub_cancel]⟩⟩
    · rintro ⟨F, z, l, h⟩
      choose m hm using h
      exact ⟨(⟨res U F, (hS _).2 ⟨res_mem d.left.act.one z l, fun i => eq_sub_iff_add_eq.1 (hm i) ▸ add_mem ((hL i).cob _) (y i).2⟩⟩, m),
        funext fun i => Subtype.ext (by rw [hf, hm, sub_sub_cancel])⟩
  have le : f.range ≤ γ.ker := by
    rintro _ ⟨⟨h, m⟩, rfl⟩
    rw [← Prod.fst_add_snd (h, m), map_add]
    have hh := ((hS _).1 h.2).1
    obtain ⟨F, z, -, e⟩ := exists_z1 hh
    refine add_mem ((ker _ (fun _ => F) (fun _ => z.mono inf_le_right) fun i => by simp [hf, ← e]; rfl).2 fun F' z' l =>
      b.sum hv d.tors (z.cup z' d.equiv) fun a ha c hc j hj => ?_) (AddMonoidHom.ext fun k => (hγ _ _).trans
        (Finset.sum_eq_zero fun i _ => ((hβ i).left _).2 ⟨-m i, by simp [hf]⟩ _))
    have hh' := res_mem d.right.act.one z' l
    rw [← e] at hh
    obtain ⟨Δ, _, _, φ, G, -, h1, hG⟩ := factor (v := v) (fun g => (res U F g, res U F' g)) (by
      filter_upwards [hh.2, hh'.2] with j h h' a; simp only [hh.1, hh'.1, h, h', map_zero, add_zero])
    have (a c : U) : cupOneOne B F F' a c = cupOneOne B (fun g => (G g).1) (fun g => (G g).2) (φ a) (φ c) := by
      simp only [cupOneOne, ← map_mul, hG]; rfl
    lift a to U using ha; lift c to U using hc; lift j to U using hj.1
    simp only [← Subgroup.coe_mul, this, map_mul, (ev_fil.1 h1).2 j hj, mul_one, and_self]
  have k0 (x : S × (ι → M)) : x ∈ f.ker ↔ ∀ i, lz (v i) x.1.1 = cob _ ρ (x.2 i) :=
    funext_iff.trans (forall_congr' fun i => by rw [Subtype.ext_iff, hf]; exact sub_eq_zero)
  have k1 (x : ZcS ρ U v) (i : ι) : lz (v i) x.1.1 = cob _ ρ (x.1.2 i) := funext fun g => x.2.2 i ⟨g, g.2.2⟩ g.2.1
  have c1 : Nat.card f.ker = Nat.card (ZcS ρ U v) := Nat.card_congr
    ⟨fun x => ⟨(x.1.1.1, x.1.2), ((hS _).1 x.1.1.2).1, fun i g hg => congrFun ((k0 _).1 x.2 i) ⟨g, hg, g.2⟩⟩,
      fun x => ⟨(⟨x.1.1, (hS _).2 ⟨x.2.1, fun i => k1 x i ▸ (hL i).cob _⟩⟩, x.1.2), (k0 _).2 (k1 x)⟩, fun _ => rfl, fun _ => rfl⟩
  have c2 : Nat.card γ.flip.ker = Nat.card {h // h ∈ LevelCocycles ρ' U v ∧ ∀ i, lz (v i) h ∈ L' i} := by
    classical
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun h => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _))
    refine ⟨fun H i => ((hL i).iff (loc i h)).2 fun x hx => ?_, fun H => AddMonoidHom.ext fun x => (hγ x h).trans
      (Finset.sum_eq_zero fun i _ => ((hL i).iff (loc i h)).1 (H i) _ (x i).2)⟩
    have : γ (Pi.single i ⟨x, hx⟩) h = 0 := DFunLike.congr_fun (AddMonoidHom.mem_ker.1 H) _
    rwa [hγ, Fintype.sum_eq_single i fun j e => by simp [e], Pi.single_eq_same] at this
  have c3 := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, c1, Nat.card_prod, Nat.card_fun, Nat.card_congr (Equiv.subtypeEquivRight hS), Nat.card_eq_fintype_card (α := ι)] at c3
  refine ⟨f.range.relIndex γ.ker, AddSubgroup.index_ne_zero_of_finite, ?_, AddSubgroup.relIndex_eq_one.trans ⟨fun H x m z h =>
    (ran (fun i => ⟨_, m i⟩) x fun _ => rfl).1 (H ((ker _ x z fun _ => rfl).2 h)), fun H y hy => ?_⟩⟩
  · rw [← c3, ← c2, ← Nat.card_pi, ← card_ker_pairing_mul_eq_card_ker_flip_mul, ← γ.ker.relIndex_bot_left, ← AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le le,
      AddSubgroup.relIndex_bot_left]; ring
  · choose x z _ e using fun i => exists_z1 ((hL i).le (y i).2)
    exact (ran y x e).2 (H x (fun i => e i ▸ (y i).2) z ((ker y x z e).1 hy))

theorem Base.relaxed (b : Base p inv) (hv : ALevel p U v) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v)) :
    ∃ r ≠ 0, Nat.card (LevelCocycles ρ' U v) * Nat.card (LevelCocycles ρ U v) * r = Nat.card (ZcS ρ U v) * Nat.card (ZcS ρ' U v) * Nat.card M ^ U.index ∧
      (r = 1 → ∀ x, OneAt ρ ρ' B U v inv x) := by
  choose β hβ using fun i => exists_pair (b.loc U hv.isOpen (v i)) (d.mono inf_le_right)
  obtain ⟨r, r0, e, h⟩ := b.switch hv d t hβ fun i => (hβ i).relaxed (d.mono inf_le_right)
  have := d.left.finite
  refine ⟨r, r0, Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.card_pos (α := M)) (Fintype.card ι)) ?_,
    fun e x z => h.1 e x (fun i => res_mem d.left.act.one (z i) nofun) z⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ LevelCocycles ρ U v)) fun h => and_iff_left_of_imp fun h i => localization_mem_Loc (w := v i) h)] at e
  simp only [card_loc b.euler hv.isOpen (d.mono inf_le_right), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_deg hv,
    Finset.prod_const, Finset.card_univ] at e
  rw [card_ZcS_eq_card_levelCocycles_mul (ρ := ρ')]
  linear_combination e

variable {w : κ → QPlace}

omit [Fintype ι] [Fintype κ] in
theorem out_subset : InertiaOutsidePlaces U (Sum.elim v w) ⊆ InertiaOutsidePlaces U v := fun _ ⟨h, x, hx, hI⟩ => ⟨h, x, fun i => hx (.inl i), hI⟩

omit [Fintype ι] [Fintype κ] hp in
theorem mem_out (hw : ALevel p U (Sum.elim v w)) (k : κ) : ↑(w k).I ∩ ↑U ⊆ InertiaOutsidePlaces U v :=
  fun _ h => ⟨h.2, w k, fun i g hg e => Sum.inl_ne_inr (hw.inj (.inl i) (.inr k) g hg e), h.1⟩

omit [Fintype ι] [Fintype κ] hp in
theorem mem_levelCocycles_iff_unramified (hw : ALevel p U (Sum.elim v w)) (t : Triv ρ (InertiaOutsidePlaces U v)) (h) :
    h ∈ LevelCocycles ρ U v ↔ h ∈ LevelCocycles ρ U (Sum.elim v w) ∧ ∀ k, lz (w k) h ∈ Z (fil _ (w k).I) (res _ ρ) := by
  refine ⟨fun z => ⟨⟨z.1, ev_fil.2 ((ev_fil.1 z.2).imp_right fun h g hg => h g (out_subset hg))⟩, fun k =>
    ⟨(localization_mem_Loc z).1, ev_fil.2 ⟨(ev_fil.1 (localization_mem_Loc z).2).1, fun g hg => (ev_fil.1 z.2).2 ⟨g, g.2.2⟩ (mem_out hw k ⟨hg, g.2.2⟩)⟩⟩⟩,
    fun ⟨z, l⟩ => ⟨z.1, ev_fil.2 ⟨(ev_fil.1 z.2).1, fun j hj => ?_⟩⟩⟩
  obtain ⟨x, hx, hI⟩ := hj.2
  by_cases! e : ∀ k, ∀ g ∈ U, g • w k ≠ x
  · exact (ev_fil.1 z.2).2 j ⟨j.2, x, Sum.forall.2 ⟨hx, e⟩, hI⟩
  obtain ⟨k, g, hg, rfl⟩ := e
  lift g to U using hg
  rw [QPlace.mem_I_smul] at hI
  have h0 : h (g⁻¹ * j * g) = 0 := (ev_fil.1 (l k).2).2 ⟨_, (w k).I_le_D hI, (g⁻¹ * j * g).2⟩ hI
  have := z.1 g (g⁻¹ * j * g)
  rw [h0, show g * (g⁻¹ * j * g) = j * g by group, z.1, t j hj] at this
  simpa using this

theorem Base.descend (b : Base p inv) (hv : ALevel p U v) (hw : ALevel p U (Sum.elim v w)) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B)
    (t : Triv ρ (InertiaOutsidePlaces U v)) (one : ∀ x, OneAt ρ ρ' B U (Sum.elim v w) inv x)
    (H : Nat.card (ZcS ρ U (Sum.elim v w)) * n = Nat.card (LevelCocycles ρ' U (Sum.elim v w))) : Nat.card (ZcS ρ U v) * n = Nat.card (LevelCocycles ρ' U v) := by
  choose β hβ using fun x => exists_pair (b.loc U hv.isOpen x) (d.mono inf_le_right)
  have un (k : κ) := (hβ (w k)).unram (b.loc U hv.isOpen _).toIsInv b.euler hv.isOpen
    (fun e => let ⟨i, g, hg, e⟩ := hv.over_p _ e; Sum.inl_ne_inr (hw.inj (.inl i) (.inr k) g hg e)) (d.mono inf_le_right)
    fun j hj => t j (mem_out hw k hj)
  have t₁ : Triv ρ (InertiaOutsidePlaces U (Sum.elim v w)) := fun j hj => t j (out_subset hj)
  let L : ∀ i, AddSubgroup (↥((Sum.elim v w i).D ⊓ U) → M) := Sum.rec (fun _ => (cob _ ρ).range) fun k => Z (fil _ (w k).I) (res _ ρ)
  let L' : ∀ i, AddSubgroup (↥((Sum.elim v w i).D ⊓ U) → M') := Sum.rec (fun _ => ⊤) fun k => Z (fil _ (w k).I) (res _ ρ')
  obtain ⟨r, -, e, h⟩ := b.switch hw d t₁ (fun i => hβ _) (L := L) (L' := L')
    (Sum.rec (fun i => (hβ (v i)).strict (d.mono inf_le_right)) fun k => (un k).1)
  have e1 (h : U → M) : (h ∈ LevelCocycles ρ U (Sum.elim v w) ∧ ∀ i, lz _ h ∈ L i) ↔ h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ (cob _ ρ).range := by
    rw [mem_levelCocycles_iff_unramified hw t, Sum.forall, and_assoc]; exact and_congr_right' and_comm
  have e2 (h : U → M') : (h ∈ LevelCocycles ρ' U (Sum.elim v w) ∧ ∀ i, lz _ h ∈ L' i) ↔ h ∈ LevelCocycles ρ' U v := by
    rw [mem_levelCocycles_iff_unramified hw (triv_dual d t (out_eps hv)), Sum.forall]; exact and_congr_right' (and_iff_right fun _ => trivial)
  have e3 : (∏ i : ι ⊕ κ, Nat.card {x // x ∈ L i}) * ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) = Nat.card M ^ Fintype.card (ι ⊕ κ) := by
    rw [Fintype.prod_sum_type, mul_right_comm, ← Finset.prod_mul_distrib, Fintype.card_sum, pow_add]
    exact congrArg₂ _ (Finset.prod_eq_pow_card fun i _ => card_cob) (Finset.prod_eq_pow_card fun k _ => (un k).2)
  rw [h.2 fun x _ => one x, Nat.card_congr (Equiv.subtypeEquivRight e1), Nat.card_congr (Equiv.subtypeEquivRight e2), ← e3, ← H] at e
  have := d.left.finite
  have := finite_Z hv.isOpen (dual_res d t₁ (out_eps hw)).right
  refine mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul (H.trans_ne Nat.card_pos.ne'))
    (left_ne_zero_of_mul (e3.trans_ne (pow_pos Nat.card_pos _).ne'))) ?_
  rw [card_ZcS_eq_card_levelCocycles_mul (v := v)]
  linear_combination e

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃

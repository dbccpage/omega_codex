import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ClearedRules

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Diagonal.Pairing

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {S : Pairing X} {D : P → ℝ} {T U U' Z : Set Site} {κ : ℝ} {p q : ℕ × ℕ × ℕ → S.Rule}

local notation "𝔽" => X.self.Fn
local notation "I" => ℕ × ℕ × ℕ

def choices : Filter (I → I) := ⟨{S | ∃ A : I → Set I, (∀ i, A i ∈ tripleUltrafilter) ∧ ∀ j, (∀ i, j i ∈ A i) → j ∈ S}, ⟨_, fun _ => univ_mem, fun _ _ => trivial⟩,
  fun ⟨A, a, b⟩ l => ⟨A, a, fun j m => l (b j m)⟩, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun i => inter_mem (a i) (c i), fun j m => ⟨b j (m · |>.1), d j (m · |>.2)⟩⟩⟩

theorem of_choices {p : I → I → Prop} (h : ∀ᶠ j in choices, ∃ i, p i (j i)) : ∃ i, ∀ᶠ j in tripleUltrafilter, p i j := by
  obtain ⟨A, a, h⟩ := h
  by_contra no
  choose j no m using fun i => ((not_eventually.1 (not_exists.1 no i)).and_eventually (a i)).exists
  exact (h j m).elim no

theorem eventually_choice {s : 𝔽} {σ α : I → 𝔽} {ρ σ' α' : I → I → 𝔽} (e : lim₃ α = lim₃ σ * diagonalUltrapowerEmbedding s) (x : ∀ i, lim₃ (σ' i) = lim₃ (ρ i) * diagonalUltrapowerEmbedding (σ i))
    (y : ∀ i, lim₃ (α' i) = lim₃ (ρ i) * diagonalUltrapowerEmbedding (α i)) : ∀ᶠ j in choices, lim₃ (fun i => α' i (j i)) = lim₃ (fun i => σ' i (j i)) * diagonalUltrapowerEmbedding s := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  simp only [diagonalUltrapowerEmbedding_mk, ← map_mul, UltraPower.mk_eq_mk] at e ⊢
  have this (i) (a : X.F) : ‖lim₃ (α' i - σ' i * fun _ => X.self.embed a)‖ ≤ ‖α i - σ i * X.self.embed a‖ := by
    grw [map_sub, map_mul, x, y, show lim₃ (fun _ => X.self.embed a) = diagonalUltrapowerEmbedding (X.self.embed a) from (diagonalUltrapowerEmbedding_mk fun _ => a).symm, mul_assoc, ← mul_sub, rank_mul_le_right,
      ← map_mul, ← map_sub, OpHom.rank_map]
  exact ⟨_, fun i => (UltraPower.tendsto_rank ..).eventually_le_const ((this i (z (outer i))).trans_lt (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := (outer i).1)))),
    fun j m => squeeze_zero (by simp) m (add_zero (0 : ℝ) ▸ e.add ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).comp (tendsto_fst_pairFilter.comp tendsto_outer)))⟩

def zones (Z : Set Site) : Filter (Set Site) := ⟨{S | ∃ U : Set Site, U.Countable ∧ ∀ Y : Set Site, (∀ t ∈ U, t ∈ Y ↔ t ∈ Z) → Y ∈ S}, ⟨∅, by simp⟩,
  fun ⟨U, a, b⟩ l => ⟨U, a, fun Y m => l (b Y m)⟩, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.union c, fun Y m => ⟨b Y (m · <| .inl ·), d Y (m · <| .inr ·)⟩⟩⟩

theorem eventually_on {F : Type} [OpField F] {a : I → F} (h : ∀ j, Lies Z (a j)) : ∀ᶠ Y in zones Z, ∀ j, Lies Y (a j) :=
  let ⟨U, sub, c, l⟩ := (lies_pi.2 h).exists_countable; ⟨U, c, fun _ e => (l.mono fun t m => (e t m).2 (sub m)).apply⟩

theorem eventually_off {F : Type} [OpField F] {a : I → F} (h : ∀ j, Lies Zᶜ (a j)) : ∀ᶠ Y in zones Z, ∀ j, Lies Yᶜ (a j) :=
  let ⟨U, c, k⟩ := eventually_on h; ⟨U, c, fun _ e => k _ fun t m => (e t m).not⟩

variable (X) in
def boundedDegreeSequences : Subring (I → 𝔽) where
  carrier := {s | ∃ D, IsConvex D ∧ ∀ j, s j ∈ secs X D}
  one_mem' := ⟨0, convex_zero, fun _ => one_mem_secs_of_nonneg le_rfl⟩
  zero_mem' := ⟨0, convex_zero, fun _ => zero_mem _⟩
  mul_mem' := fun ⟨_, c, a⟩ ⟨_, e, b⟩ => ⟨_, Divisors.add_mem c e, fun j => mul_mem_sections₂ (a j) (b j)⟩
  add_mem' := fun ⟨_, c, a⟩ ⟨_, e, b⟩ => ⟨_, Divisors.sup_mem c e, fun j => add_mem (sections_mono₂ le_sup_left (a j)) (sections_mono₂ le_sup_right (b j))⟩
  neg_mem' := fun ⟨_, c, a⟩ => ⟨_, c, fun j => neg_mem (a j)⟩

theorem copy_boundedDegreeSequences (γ : 𝔖) {s : I → 𝔽} : s ∈ boundedDegreeSequences X → γ • s ∈ boundedDegreeSequences X := .imp fun _ => .imp_right fun h j => smul_mem_sections₃ γ (h j)

variable (X) in
def wilds (Z : Set Site) : Submonoid (I → 𝔽) := (boundedDegreeSequences X).toSubmonoid ⊓ .pi univ fun _ => (lying 𝔽 Zᶜ).toSubmonoid

theorem copy_wilds (γ : 𝔖) {s : I → 𝔽} (m : s ∈ wilds X Z) : γ • s ∈ wilds X (γ '' Z) := ⟨copy_boundedDegreeSequences γ m.1, fun j k => γ.image_compl Z ▸ Lies.image (m.2 j k) γ⟩

theorem eventually_wilds {s : I → 𝔽} (m : s ∈ wilds X Z) : ∀ᶠ Y in zones Z, s ∈ wilds X Y := (eventually_off (m.2 · trivial)).mono fun _ h => ⟨m.1, fun j _ => h j⟩

variable (X) in
def fixedElements (Z : Set Site) : Submonoid (I → 𝔽) where
  carrier := {α | α ∈ boundedDegreeSequences X ∧ ∃ σ ∈ boundedDegreeSequences X, ∃ s ∈ allDegreeSections X, (∀ j, Lies Z (σ j)) ∧ Lies Zᶜ s ∧ lim₃ α = lim₃ σ * diagonalUltrapowerEmbedding s}
  one_mem' := ⟨one_mem _, 1, one_mem _, 1, one_mem _, fun _ => .of_fixed smul_one, .of_fixed smul_one, by simp⟩
  mul_mem' := fun ⟨a, _, b, _, c, on, off, e⟩ ⟨a', _, b', _, c', on', off', e'⟩ => ⟨mul_mem a a', _, mul_mem b b', _, mul_mem c c', fun j => (lying 𝔽 Z).mul_mem (on j) (on' j),
    (lying 𝔽 Zᶜ).mul_mem off off', by simpa only [map_mul, e, e'] using (commute_of_lies (UltraPower.lies_mk tripleUltrafilter on') (diagonalUltrapowerEmbedding.lies_iff.2 off)).symm.mul_mul_mul_comm ..⟩

theorem copy_fixedElements (γ : 𝔖) {α : I → 𝔽} : α ∈ fixedElements X Z → γ • α ∈ fixedElements X (γ '' Z) := fun ⟨a, _, b, _, c, on, off, e⟩ =>
  ⟨copy_boundedDegreeSequences γ a, _, copy_boundedDegreeSequences γ b, _, copy_mem_allDegreeSections γ c, (on · |>.image γ), γ.image_compl Z ▸ off.image γ, by
    simp only [Pi.smul_def, ← UltraPower.smul_mk, e, smul_mul', map_smul diagonalUltrapowerEmbedding]⟩

theorem eventually_fixedElements {α : I → 𝔽} : α ∈ fixedElements X Z → ∀ᶠ Y in zones Z, α ∈ fixedElements X Y := fun ⟨a, σ, b, s, c, on, off, e⟩ =>
  ((eventually_on on).and (eventually_off fun _ => off)).mono fun _ h => ⟨a, σ, b, s, c, h.1, h.2 0, e⟩

variable (X) in
structure Alphabet extends Letters X where
  ring : Set Site → Subring (I → 𝔽)
  bounded (Z : Set Site) : ring Z ≤ boundedDegreeSequences X
  isOpen {Z : Set Site} {a : I → 𝔽} : a ∈ ring Z → ∀ᶠ Y in zones Z, a ∈ ring Y
  moved (γ : 𝔖) {Z : Set Site} {a : I → 𝔽} : a ∈ ring Z → γ • a ∈ ring (γ '' Z)
  null (Z : Set Site) {c : I → X.self.C} : lim₃ (emb _ 𝔽 <| c ·) = 0 → (emb _ 𝔽 <| c ·) ∈ ring Z
  again {A : Set (𝔽 × (P → ℝ))} {T : Set Site} {κ : ℝ} : A.Finite → T.Countable → 0 < κ → ∃ Z ⊆ Tᶜ, Z.Countable ∧ ∃ ρ : I → 𝔽, IsUnit (lim₃ ρ) ∧ Lies Z (lim₃ ρ) ∧
    ∀ p ∈ A, p.1 ∈ sec p.2 → ∃ a ∈ ring Z, lim₃ a = lim₃ ρ * diagonalUltrapowerEmbedding p.1 ∧ ∀ j, a j ∈ sec (p.2 + κ • X.first)

namespace Alphabet

variable (𝒞 : Alphabet X)

theorem exists_again {A : Set (𝔽 × (P → ℝ))} (f : A.Finite) (c : T.Countable) (pos : 0 < κ) : ∃ Z ⊆ Tᶜ, ∃ ρ : I → 𝔽, ∀ ⦃s D U⦄, (s, D) ∈ A → s ∈ 𝒞.sec D → U ⊆ T → Lies Uᶜ s →
    ∃ a ∈ 𝒞.ring Z, lim₃ a = lim₃ ρ * diagonalUltrapowerEmbedding s ∧ ∀ j, (IsUnit s ∧ 0 ≤ D → IsUnit (a j)) ∧ a j ∈ 𝒞.sec (D + κ • X.first) ∧ Lies Uᶜ (a j) := by
  obtain ⟨Z, sub, cZ, ρ, unit, on, h⟩ := 𝒞.again f c pos
  refine ⟨Z, sub, ρ, fun s D U m k le l => ?_⟩
  obtain ⟨a, m, e, deg⟩ := h _ m k
  obtain ⟨⟨R, off, cR, l⟩, V, cV, k⟩ := And.intro l.exists_countable (exists_lies a)
  obtain ⟨γ, fix, into⟩ := Grand.Transport.exists_perm_into (O := Tᶜ) (cZ.union cR) cV fun k => sites_large (by simpa using k.union c)
  replace m := (image_congr (g := id) (fix · <| .inl ·)).trans (image_id Z) ▸ 𝒞.moved γ m
  replace e : lim₃ (γ • a) = lim₃ ρ * diagonalUltrapowerEmbedding s := by
    rw [Pi.smul_def, ← UltraPower.smul_mk, e, smul_mul', ← map_smul diagonalUltrapowerEmbedding, on.fixed (fix · <| .inl ·), l.fixed (fix · <| .inr ·)]
  replace k (j) : Lies Uᶜ (γ • a j) := ((k.apply j).image γ).mono <| image_subset_iff.2 fun t m => by
    by_cases h : t ∈ Z ∪ R
    exacts [mem_of_eq_of_mem (s := Uᶜ) (fix t h) (h.elim (sub · ∘ @le t) (off ·)), (into ⟨t, ⟨m, h⟩, rfl⟩).1 ∘ @le _]
  by_cases h : IsUnit s ∧ 0 ≤ D
  swap; exact ⟨_, m, e, fun j => ⟨(absurd · h), 𝒞.copy γ (deg j), k j⟩⟩
  obtain ⟨_, good, same, x, rfl⟩ := 𝒞.exists_units (a := γ • a) (𝒞.copy γ <| deg ·) (add_nonneg h.2 (X.isBig_first.smul pos).2) (e ▸ unit.mul (h.1.map _)) (c.mono le) k
  exact ⟨_, add_mem m (𝒞.null Z (by rwa [map_add, add_eq_left] at same)), same.trans e, fun j => (good j).imp_left fun u _ => u⟩

variable (S) in
def polys (Z : Set Site) : AddSubmonoid (I → S.E) := .closure (image2 (fun a t j => S.x (a j) * S.y (t j)) (𝒞.ring Z : Set (I → 𝔽)) (wilds X Z : Set (I → 𝔽)))

structure Spells (Z : Set Site) (q : I → S.Rule) : Prop where
  σ : (q · |>.σ.1) ∈ 𝒞.ring Z
  τ : (q · |>.τ.1) ∈ wilds X Z
  B : ∃ B ⊆ (𝒞.polys S Z : Set (I → S.E)), B.Finite ∧ ∀ j, (q j).B = (· j) '' B

def Shaped (U : Set Site) (q : I → S.Rule) : Prop := U.Countable ∧ (∀ j, (q j).RuleLiesOnSites U) ∧ ∃ Z : Set Site, ∀ Y : Set Site, (∀ t ∈ U, t ∈ Y ↔ t ∈ Z) → 𝒞.Spells Y q

variable {𝒞}

namespace Spells

theorem mul (h : 𝒞.Spells Z p) (k : 𝒞.Spells Z q) : 𝒞.Spells Z (p * q) := ⟨mul_mem h.σ k.σ, mul_mem h.τ k.τ,
  let ⟨_, a, b, c⟩ := h.B; let ⟨_, x, y, z⟩ := k.B; ⟨_, union_subset a x, b.union y, fun j => (congrArg₂ _ (c j) (z j)).trans (image_union ..).symm⟩⟩

theorem copy (h : 𝒞.Spells Z q) (γ : 𝔖) : 𝒞.Spells (γ '' Z) (q · |>.copy γ) := by
  obtain ⟨B, sub, f, e⟩ := h.B
  refine ⟨𝒞.moved γ h.σ, copy_wilds γ h.τ, _, image_subset_iff.2 (sub.trans ?_), f.image (γ • ·), fun j => show (γ • ·) '' (q j).B = _ by rw [e, image_image, image_image]; rfl⟩
  exact (AddSubmonoid.closure_le (S := (𝒞.polys S (γ '' Z)).comap (DistribSMul.toAddMonoidHom _ γ))).2 (image2_subset_iff.2 fun a m t k =>
    AddSubmonoid.subset_closure ⟨_, 𝒞.moved γ m, _, copy_wilds γ k, by ext; simp [map_smul]⟩)

theorem eventually (h : 𝒞.Spells Z q) : ∀ᶠ Y in zones Z, 𝒞.Spells Y q := by
  obtain ⟨B, sub, f, e⟩ := h.B
  have this (g) (m : g ∈ B) : ∀ᶠ Y in zones Z, g ∈ 𝒞.polys S Y := AddSubmonoid.closure_induction (forall_mem_image2.2 fun a m t k =>
    ((𝒞.isOpen m).and (eventually_wilds k)).mono fun _ h => AddSubmonoid.subset_closure ⟨a, h.1, t, h.2, rfl⟩) (by simp)
      (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) (sub m)
  filter_upwards [𝒞.isOpen h.σ, eventually_wilds h.τ, f.eventually_all.2 this] with Y a b c using ⟨a, b, B, c, f, e⟩

theorem deg (h : 𝒞.Spells Z q) : ∃ D, IsConvex D ∧ ∀ j, (q j).den.1 ∈ S.poly D D :=
  let ⟨_, c, a⟩ := 𝒞.bounded Z h.σ; let ⟨_, e, b⟩ := h.τ.1
  ⟨_, Divisors.sup_mem c e, fun j => AddSubmonoid.subset_closure ⟨_, sections_mono₂ le_sup_left (a j), _, sections_mono₂ le_sup_right (b j), rfl⟩⟩

theorem exists_shaped (h : 𝒞.Spells Z q) : ∃ U, 𝒞.Shaped U q := by
  obtain ⟨U, c, k⟩ := h.eventually
  choose T t on using fun j => (q j).exists_on
  exact ⟨_, c.union (countable_iUnion t), fun j => (on j).mono (subset_union_of_subset_right (subset_iUnion ..) _), Z, fun Y e => k Y (e · <| .inl ·)⟩

end Spells

namespace Shaped

theorem spells (h : 𝒞.Shaped U q) : ∃ Z, 𝒞.Spells Z q := h.2.2.imp fun Z k => k Z fun _ _ => .rfl

theorem one : 𝒞.Shaped ∅ (1 : I → S.Rule) := ⟨countable_empty, fun _ => .one, ∅, fun _ _ => ⟨one_mem _, one_mem _, ∅, empty_subset _, finite_empty, fun _ => (image_empty _).symm⟩⟩

theorem mul (h : 𝒞.Shaped U p) (k : 𝒞.Shaped U' q) (d : U' ⊆ Uᶜ) : 𝒞.Shaped (U ∪ U') (p * q) :=
  ⟨h.1.union k.1, fun j => ((h.2.1 j).mono (by simp)).mul ((k.2.1 j).mono (by simp)),
    let ⟨Z, a⟩ := h.2.2; let ⟨Z', b⟩ := k.2.2; ⟨Z ∩ U ∪ Z' ∩ U', fun Y e => (a Y (by grind)).mul (b Y (by grind))⟩⟩

theorem copy (h : 𝒞.Shaped U q) (γ : 𝔖) : 𝒞.Shaped (γ '' U) (q · |>.copy γ) := ⟨h.1.image _, (h.2.1 · |>.copy γ),
  let ⟨Z, a⟩ := h.2.2; ⟨γ '' Z, fun Y e => γ.image_preimage Y ▸ (a (γ ⁻¹' Y) fun t m => (e _ ⟨t, m, rfl⟩).trans γ.injective.mem_set_image).copy γ⟩⟩

theorem exists_odd (h : 𝒞.Shaped U q) (c : T.Countable) : ∃ γ : 𝔖, γ '' U ⊆ range TestsBoundedBy.odd \ T :=
  (Near.Diagonal.exists_into (S := range TestsBoundedBy.odd \ T) countable_empty h.1 (empty_subset _) (by simpa using Rule.infinite_odd c)).imp fun _ => And.right

end Shaped

end Alphabet

end FormsAsCovers.Summit.Far

import Gln.GaussianModel.AllRanks.Twisted.PhasesAndCells
import Gln.GaussianModel.AllRanks.Twisted.FrameMatching
import Gln.GaussianModel.MaassForms.RichFields.CancellationPoints

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Values

variable {k L Ω : Lin} [Tensor k] [World L] [Tensor Ω] {ι : Type} [Finite ι] {R O : Set Site}

section
variable {N : k.Sub Unit} (c : Cancel R ⊥ N) (e : SitedFieldEmbedding k Ω)

def mapCancel : Cancel R ⊥ (e N) := c.transport (e.toPHom ⊤) 1 ⟨trivial, trivial⟩ trivial trivial (by simp) (by simp) e.map_bot rfl

@[simp] theorem mapCancel_new : (mapCancel c e).new = c.new := c.map_new e

theorem map_down (X : k.Sub ι) : e (c.down X) = (mapCancel c e).down (e X) := by
  rw [c.map_down, Cancel.down, Cancel.down]; congr; exact e.map_bot

theorem mapCancel_in {P : Class Ω} (h : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), P (e X)) : (mapCancel c e).In P :=
  ⟨(congrArg (P ·) (e.map_graph (f := c.ψ))).mp (h c.ψ.graph), h c.Q⟩

theorem down_eq_preimage (X : Ω.Sub ι) : (mapCancel c e).down X = (e (c.along ι).graph).relPreimage (X.left _) := by
  rw [Cancel.down, pow_bot, sup_bot_eq, e.map_graph]; simp only [Cancel.along, Hom.onMap_comp, Hom.onMap_right, Hom.onMap_ofMat]; rfl

variable {e} {j : SitedFieldEmbedding k L}

theorem Values.Follows.down {I : Type*} {l : Filter I} {x : Values L Ω l} {X : L.Sub ι} {Y} (h : x.Follows 0 X Y) (ov : ∀ i, (x.val i).Over j e) :
    x.Follows 0 ((mapCancel c j).down X) fun i => (mapCancel c e).down (Y i) := by
  have l {Ω : Lin} (X : Ω.Sub ι) : X.left (Fin c.n) = Finset.univ.inf fun a => X.comap (.pull (·, a)) := by ext; simp
  simp only [down_eq_preimage, l]
  exact ((((Follows.finsetInf fun a _ => h.comap (.pull (·, a))).comap .snd).inf (follows_of_eq fun i => (ov i).1 _)).map .fst).mono (by simp)

end

variable [Complete Ω] [IsRich Ω] [Tame L] {G : HaarGroup} [Points G G] [Waves G] {J : Type} [AddCommGroup J] [Fintype J] {V : Set G} {W δ η : ℝ}
  {S : Finset (PhaseProfile G)} {θ : AddChar J Circle} {C : Curve Ω G G}

theorem Values.like_smul {I Λ : Type} {l : Filter I} (x : Values L Ω l) (f : C.IsFull) {s : Finset Λ} {E : I → Λ → Profile G} {X : Λ → L.Sub Unit}
    (h : ∀ᶠ i in l, Like C W s δ (E i) (x.val i <| X ·)) (a : Auto L) (p : δ < η) : ∀ᶠ i in l, Like C W s η (E i) (x.val i <| a • X ·) := by
  classical
  filter_upwards [h, x.eventually_auto (a := a) Set.countable_empty (by simp) (s.image X) (sub_pos.2 p)] with i h ⟨b, _, k⟩
  simpa using h.smul f b fun χ m => k _ (Finset.mem_image_of_mem X m)

structure Wide (x : Values L Ω (cocompact G)) (C : Curve Ω G G) (W : ℝ) (F : Profile G → L.Sub Unit) (O : Set Site) (S : Finset (PhaseProfile G)) (δ : ℝ)
    (K : PhaseProfile G → L.Sub Unit) : Prop where
  off : ∀ χ ∈ S, On Oᶜ (K χ)
  like : ∀ᶠ ξ in cocompact G, Like C W S δ (·.profileAtFrequency ξ) (x.val ξ <| K ·)
  flat {ψ} : .flat ψ ∈ S → dist (K (.flat ψ)) (F ψ) ≤ δ

omit [IsRich Ω] [Tame L] in
theorem Wide.mono {x : Values L Ω (cocompact G)} {F K S'} (h : Wide x C W F O S δ K) (o : R ⊆ O) (l : S' ⊆ S) (l' : δ ≤ η) : Wide x C W F R S' η K :=
  ⟨fun χ m => On.mono (h.off χ (l m)) (by simpa), h.like.mono fun _ h => h.mono l l', fun m => (h.flat (l m)).trans l'⟩

theorem exists_wide (hV : V ∈ 𝓝 1) (pl : Plain V C) (x : Values L Ω (cocompact G)) {T} (t : Whole C W T) {F : Profile G → L.Sub Unit}
    (n : ∀ ψ, Neutral (F ψ)) (v : ∀ ξ ψ, x.val ξ (F ψ) = T.K ψ) (c : O.Countable) (o : ∀ ψ, On Oᶜ (F ψ)) (S) (p : 0 < δ) :
    ∃ S' ⊇ S, ∃ δ' > 0, ∀ K : PhaseProfile G → L.Sub Unit, (∀ χ ∈ S, On Oᶜ (K χ)) → (∀ᶠ ξ in cocompact G, Like C W S' δ' (·.profileAtFrequency ξ) (x.val ξ <| K ·)) →
      ∃ a : Auto L, On Oᶜ a.1.graph ∧ Wide x C W F O S δ (a • K ·) ∧ ((∀ ψ, .flat ψ ∈ S' → cost (K (.flat ψ)) ≤ δ') → cost a.1.graph ≤ 2 * δ) := by
  classical
  obtain ⟨S', δ', z, A, z', 𝒢, m, h⟩ := exists_links hV (S.image (W⁻¹ • ·)) p
  obtain ⟨b, mb⟩ := Filter.nonempty_of_mem m
  have mem {χ} (m : χ ∈ S') : .flat (W • χ.profileAtFrequency b) ∈ S ∪ S'.image fun χ => .flat (W • χ.profileAtFrequency b) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)
  refine ⟨S ∪ S'.image fun χ => .flat (W • χ.profileAtFrequency b), Finset.subset_union_left, min δ' (min (δ / A) (δ / 2)), by positivity, fun K off like => ?_⟩
  obtain ⟨s, s₁, s₂⟩ : ∃ s ≥ 0, (∀ χ ∈ S', cost (K (.flat (W • χ.profileAtFrequency b))) ≤ s) ∧ ((∀ χ ∈ S', cost (K (.flat (W • χ.profileAtFrequency b))) ≤ δ / A) → A * s ≤ δ) := by
    by_cases k : ∀ χ ∈ S', cost (K (.flat (W • χ.profileAtFrequency b))) ≤ δ / A
    exacts [⟨_, by positivity, k, fun _ => (mul_div_cancel₀ _ z'.ne').le⟩, ⟨1, zero_le_one, fun _ _ => cost_sizeBound_le_one _, fun h => (k h).elim⟩]
  obtain ⟨a, a₁, a₂⟩ := h pl x W s (fun χ => K (.flat (W • χ.profileAtFrequency b))) (fun χ => F (W • χ.profileAtFrequency b)) (fun _ => b) trivial
    (like.mono fun ξ ⟨U, u, l⟩ => ⟨mb, ⟨U, u, fun χ m => (l _ (mem m)).trans (min_le_left ..)⟩, T, t, by simp [v, z.le]⟩)
    fun χ m => ⟨s₂.1 χ m, (cost_sizeBound_eq_zero_of_neutral (n _)).trans_le s₁⟩
  obtain ⟨g, og, eg⟩ := exists_copy_dist (I := S) c (fun χ => off χ χ.2) (fun χ => o (χ.1.profileAtFrequency b)) a
  refine ⟨_, og, ⟨fun χ m => Auto.smul_mem og (off χ m), x.like_smul pl.full (like.mono fun _ h => h.mono Finset.subset_union_left (by simp)) _
    (half_lt_self p), fun {ψ} m => (eg ⟨_, m⟩).trans_le ?_⟩, fun l => ?_⟩
  · simpa [show W • W⁻¹ • ψ = ψ by ext; simp [t.pos.le, t.pos.ne']] using a₂ _ (Finset.mem_image_of_mem _ m)
  · rw [cost_sizeBound_graph_copy]; linarith [s₂.2 fun χ m => (l _ (mem m)).trans (by simp)]

variable (V W δ S θ) in
structure Design where
  (ε δ₁ δ₂ price : ℝ)
  (α E : Profile G)
  A : J → PhaseProfile G
  (S₁ S₂ : Finset (PhaseProfile G))
  cells : Cells V W δ S θ α E (ε • A ·)
  mass : α.mass = ε
  ε_pos : 0 < ε
  δ₂_pos : 0 < δ₂
  δ₂_le : δ₂ ≤ δ₁
  card_le : Fintype.card J * δ₁ ≤ δ
  subset : S₁ ⊆ S₂
  disjoint : ∀ χ ∈ S₂, ∀ ξ, Disjoint E (ε • χ.profileAtFrequency ξ)
  rigid : ∀ᶠ ξ in cocompact G, Rigid V W ε A S₁ (6 * δ₁) δ ξ
  links : ∃ 𝒢 ∈ cocompact G, LinksIf (fun _ _ => True) V S₁ δ₁ S₂ δ₂ price 𝒢

namespace Design
variable (D : Design V W δ S θ)

theorem δ₁_le : D.δ₁ ≤ δ := (le_mul_of_one_le_left (D.δ₂_pos.le.trans D.δ₂_le) (Nat.one_le_cast.2 Fintype.card_pos)).trans D.card_le

def glued (T U : Frame Ω G G) (ξ : G) (χ : PhaseProfile G) (i : J) : Ω.Sub Unit :=
  glue (fun j => T.D U (D.ε • (D.A j).profileAtFrequency ξ)) fun j => T.K ((χ.turn (θ (i + j))).profileAtFrequency ξ)

def Glued (C : Curve Ω G G) (R : Set Site) (𝒯 : Set (Frame Ω G G)) (ξ : G) (X : PhaseProfile G → Ω.Sub Unit) (Y : PhaseProfile G → J → Ω.Sub Unit) : Prop :=
  ∃ U, Whole C D.ε U ∧ Disjoint R U.sites ∧ (∀ χ ∈ D.S₁, dist (U.K (D.ε • χ.profileAtFrequency ξ)) (X χ) ≤ 3 * D.δ₁) ∧
    ∀ T ∈ 𝒯, ∀ χ ∈ S, ∀ i, dist (D.glued T U ξ χ i) (Y χ i) ≤ 90 * δ

def _root_.Grand.Twisted.nearby (C : Curve Ω G G) (W : ℝ) (R : Set Site) (T : Frame Ω G G) (s : Finset (Profile G)) (η : ℝ) : Set (Frame Ω G G) :=
  {U | Whole C W U ∧ U.sites ⊆ R ∧ ∀ ψ ∈ s, dist (U.K ψ) (T.K ψ) ≤ η}

theorem exists_glued (pl : Plain V C) {T T' N} (t : Whole C W T) (t' : Whole C W T') (c : Cancel T'.sites ⊥ N) (e : T'.K D.E = N) (cR : R.Countable)
    (l : T.sites ⊆ R) (d : Disjoint R (T'.sites ∪ c.new)) (p : 0 < η) : ∃ (s : _) (S₀ : Finset (PhaseProfile G)), ∃ δ₀ > 0, ∀ᶠ ξ in cocompact G,
      ∀ Y : PhaseProfile G → Ω.Sub Unit, (∀ χ ∈ S₀, On (R ∪ c.new)ᶜ (Y χ)) → Like C W S₀ δ₀ (·.profileAtFrequency ξ) Y → (∀ ψ, .flat ψ ∈ S₀ → dist (Y (.flat ψ)) (T'.K ψ) ≤ δ₀) →
        ∃ U, Whole C D.ε U ∧ Disjoint R U.sites ∧ (∀ χ ∈ D.S₂, dist (U.K (D.ε • χ.profileAtFrequency ξ)) (c.down (Y (D.ε • χ))) ≤ η) ∧
          ∀ T₁ ∈ nearby C W R T s δ₀, ∀ χ ∈ S, ∀ i, dist (D.glued T₁ U ξ χ i) (induced c (T.K D.E) (T.D T' D.α) (Y (χ.turn (θ i)))) ≤ 87 * δ + η := by
  classical
  have z := c.pos
  obtain ⟨r, r₀, r₁⟩ := exists_pos_mul_lt (mul_pos p z) 5
  obtain ⟨s, ρ, ρ₀, cont⟩ := t.exists_near_D t' (by sites) D.α r₀
  obtain ⟨δ₀, z₀, z₁⟩ := exists_between (show 0 < min r (ρ / 4) by positivity)
  obtain ⟨z₁, z₂⟩ := lt_min_iff.1 z₁
  obtain ⟨S₀, m₁, m₂, m₃⟩ : ∃ S₀ : Finset (PhaseProfile G), (∀ ψ ∈ insert D.E s, .flat ψ ∈ S₀) ∧ (∀ χ ∈ D.S₂, D.ε • χ ∈ S₀) ∧ ∀ χ ∈ S, ∀ i, χ.turn (θ i) ∈ S₀ :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, Finset.eventually_all, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
  have mE := m₁ _ (Finset.mem_insert_self ..)
  refine ⟨insert D.E s, S₀, δ₀, z₀, ?_⟩
  filter_upwards [D.cells.parts, D.cells.room] with ξ parts room Y off like flat
  obtain ⟨T₂, t₂, d₂, n₂⟩ := like.off (cR.union c.countable) off
  have dc := c.disjoint
  obtain ⟨b, -, ob, eb, nb⟩ := exists_smul_eq (X := T₂.K D.E) (Y := T'.K D.E) rich_top trivial trivial (by rw [t₂.rk_K, t'.rk_K]) (cR.union c.countable)
    (On.compl (T₂.on_K _) d₂) (On.compl (T'.on_K _) (by sites))
  obtain ⟨T₃, t₃, d₃, e₃⟩ := t₂.exists_smul_off pl.full b ob d₂
  have n₃ (χ) (m : χ ∈ S₀) : dist (T₃.K (χ.profileAtFrequency ξ)) (Y χ) ≤ 3 * δ₀ := by
    have := dist_smul_le_graph b 1 (T₂.K (χ.profileAtFrequency ξ)); rw [one_smul, ← e₃] at this
    linarith [dist_triangle (T₃.K (χ.profileAtFrequency ξ)) (T₂.K (χ.profileAtFrequency ξ)) (Y χ), n₂ χ m, dist_triangle (T₂.K D.E) (Y (.flat D.E)) (T'.K D.E), flat _ mE,
      show dist (T₂.K D.E) (Y (.flat D.E)) ≤ δ₀ from n₂ (.flat D.E) mE]
  have eN : T₃.K D.E = N := by rw [e₃, eb, e]
  obtain ⟨U, u, sU, kU⟩ := t₃.exists_down pl.full c eN T'.countable (by sites)
  rw [← eq_sub_of_add_eq' D.cells.mass] at u
  have dU : Disjoint R U.sites := by rw [sU]; sites
  have o₃ (A) : On c.newᶜ (T₃.K A) := On.compl (T₃.on_K A) (by sites)
  have oY {χ} (m : χ ∈ S₀) : On c.newᶜ (Y χ) := On.mono (off χ m) (by simp)
  refine ⟨U, D.mass ▸ u, dU, fun χ m => ?_, fun T₁ ⟨t₁, l₁, n₁⟩ χ m i => ?_⟩
  · have := c.down_inf_source (T₃.K (D.ε • χ.profileAtFrequency ξ)); rw [pow_unit] at this
    grw [kU, T₃.K_add (D.disjoint χ m ξ), eN, inf_comm, this, c.dist_down_le (o₃ _) (oY (m₂ χ m)), div_le_iff₀ z, ← χ.frequency_smul, n₃ _ (m₂ χ m)]; linarith
  · grw [dist_triangle_left _ _ (induced c (T₁.K D.E) (T₁.D T₃ D.α) (T₃.K ((χ.turn (θ i)).profileAtFrequency ξ)))]
    refine add_le_add (D.cells.dist_induced pl t₁ t₃ (by sites) parts c eN (by sites) (by sites) u (by sites) kU (D.cells.turns χ m ξ i) fun _ => room χ m _) ?_
    grw [induced, induced, c.dist_down_le (by sites [T₁.on_K D.E, T₁.on_D T₃ D.α]) (by sites [T.on_K D.E, T.on_D T' D.α, oY (m₃ χ m i)]), div_le_iff₀ z,
      dist_sup_sup, dist_inf_inf, n₁ _ (Finset.mem_insert_self ..), n₃ _ (m₃ χ m i),
      cont t₁ t₃ (by sites) (fun ψ m => by linarith [n₁ ψ (Finset.mem_insert_of_mem m)]) fun ψ m => ?_]
    · linarith
    have m := m₁ ψ (Finset.mem_insert_of_mem m)
    linarith [dist_triangle (T₃.K ψ) (Y (.flat ψ)) (T'.K ψ), flat ψ m, show dist (T₃.K ψ) (Y (.flat ψ)) ≤ 3 * δ₀ from n₃ (.flat ψ) m]

def Matches {N : L.Sub Unit} (c : Cancel O ⊥ N) (R : Set Site) (K Z : PhaseProfile G → L.Sub Unit) (a : Auto L) : Prop :=
  On Rᶜ a.1.graph ∧ ∀ χ ∈ D.S₁, dist (a • c.down (K (D.ε • χ))) (Z χ) ≤ D.δ₁

theorem exists_marks [Complete k] (pl : Plain V C) (x : Values L Ω (cocompact G)) {j : SitedFieldEmbedding k L} {e : SitedFieldEmbedding k Ω} (ov : ∀ ξ, (x.val ξ).Over j e)
    {T T' : Frame k G G} (t : Whole C W (T.map e)) (t' : Whole C W (T'.map e)) (c : Cancel T'.sites ⊥ (T'.K D.E)) (cR : R.Countable) (l : T.sites ⊆ R)
    (d : Disjoint R (T'.sites ∪ c.new)) {Z : PhaseProfile G → L.Sub Unit} (oZ : ∀ χ ∈ D.S₂, On Rᶜ (Z χ))
    (lZ : ∀ᶠ ξ in cocompact G, Like C D.ε D.S₂ D.δ₂ (D.ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·)) :
    ∃ s S₀, ∃ δ₀ > 0, ∀ K, Wide x C W (j <| T'.K ·) (R ∪ c.new) S₀ δ₀ K →
      (∀ r, (∀ χ ∈ D.S₂, cost ((mapCancel c j).down (K (D.ε • χ))) ≤ r ∧ cost (Z χ) ≤ r) →
        ∃ a, D.Matches (mapCancel c j) R K Z a ∧ cost a.1.graph ≤ D.price * r + δ) ∧
      ∀ a, D.Matches (mapCancel c j) R K Z a → ∀ᶠ ξ in cocompact G, D.Glued C R (nearby C W R (T.map e) s δ₀) ξ (x.val ξ <| Z ·)
        fun χ i => x.val ξ (a • induced (mapCancel c j) (j (T.K D.E)) (j (T.D T' D.α)) (K (χ.turn (θ i)))) := by
  classical
  have p := half_pos D.δ₂_pos; have := D.δ₂_le; have := D.δ₁_le
  obtain ⟨s, S₀, δ₀, z, h⟩ := D.exists_glued pl t t' (mapCancel c e) rfl cR l (by simpa using d) p
  refine ⟨s, S₀ ∪ D.S₂.image (D.ε • ·), δ₀, z, fun K w => ?_⟩
  have w₀ := w.mono le_rfl Finset.subset_union_left le_rfl
  have fc {X : k.Sub Unit} : x.Follows 0 (j X) fun _ => e X := follows_of_eq fun ξ => (ov ξ).1 X
  have key : ∀ᶠ ξ in cocompact G, ∃ U, Whole C D.ε U ∧ Disjoint R U.sites ∧
      (∀ χ ∈ D.S₂, dist (U.K (D.ε • χ.profileAtFrequency ξ)) (x.val ξ ((mapCancel c j).down (K (D.ε • χ)))) ≤ D.δ₂) ∧ ∀ T₁ ∈ nearby C W R (T.map e) s δ₀, ∀ χ ∈ S, ∀ i,
        dist (D.glued T₁ U ξ χ i) (x.val ξ (induced (mapCancel c j) (j (T.K D.E)) (j (T.D T' D.α)) (K (χ.turn (θ i))))) ≤ 88 * δ := by
    filter_upwards [h, w₀.like, D.S₂.eventually_all.2 fun χ _ => (x.follows_self (K (D.ε • χ))).down c ov _ p,
      S.eventually_all.2 fun χ _ => eventually_all.2 fun i =>
        ((((fc (X := T.K D.E)).inf (x.follows_self (K (χ.turn (θ i))))).sup (fc (X := T.D T' D.α))).mono (by simp)).down c ov _ p] with ξ h like a b
    obtain ⟨U, u, dU, thin, thick⟩ := h _ (fun χ m => by simpa using (x.val ξ).on (w₀.off χ m)) like fun ψ m => by
      rw [Frame.map_K, ← (ov ξ).1]; exact ((x.val ξ).dist_le ..).trans (w₀.flat m)
    refine ⟨U, u, dU, fun χ m => (dist_triangle_right ..).trans ((add_le_add (thin χ m) (a χ m)).trans (by linarith)), fun T₁ m₁ χ m i => ?_⟩
    have := thick T₁ m₁ χ m i; rw [Frame.D_map] at this
    exact (dist_triangle_right ..).trans ((add_le_add this (b χ m i)).trans (by linarith))
  refine ⟨fun r co => ?_, fun a ⟨og, eg⟩ => ?_⟩
  · obtain ⟨𝒢, m, link⟩ := D.links
    obtain ⟨a, a₁, a₂⟩ := link pl x D.ε r _ Z id trivial (by filter_upwards [m, key, lZ] with ξ m ⟨U, u, _, h, _⟩ l using ⟨m, ⟨U, u, h⟩, l⟩) co
    have sub := Set.union_subset_iff.1 d.subset_compl_left
    obtain ⟨g, og, eg⟩ := exists_copy_dist (I := D.S₁) (X := fun χ => (mapCancel c j).down (K (D.ε • χ.1))) cR (fun χ =>
      (mapCancel c j).on_down_of_subset (On.mono (w.off _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (D.subset χ.2)))) (by simp)) sub.1
        (by simpa using sub.2)) (fun χ => oZ χ (D.subset χ.2)) a
    exact ⟨_, ⟨og, fun χ m => (eg ⟨χ, m⟩).trans_le (a₂ χ m)⟩, by rw [cost_sizeBound_graph_copy]; linarith⟩
  filter_upwards [key, x.eventually_auto cR og (D.S₁.image (fun χ => (mapCancel c j).down (K (D.ε • χ))) ∪
    (S ×ˢ .univ).image fun p : _ × J => induced (mapCancel c j) (j (T.K D.E)) (j (T.D T' D.α)) (K (p.1.turn (θ p.2)))) D.δ₂_pos]
    with ξ ⟨U, u, dU, thin, thick⟩ ⟨b, ob, nb⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at nb
  obtain ⟨U', u', dU', eU⟩ := u.exists_smul_off pl.full b ob dU
  refine ⟨U', u', dU', fun χ m => ?_, fun T₁ m₁ χ m i => ?_⟩
  · have h₁ := thin χ (D.subset m); rw [← dist_smul b, ← eU] at h₁
    have h₂ := add_le_add_three h₁ (nb.1 m) (((x.val ξ).dist_le _ (Z χ)).trans (eg χ m))
    exact (le_trans (dist_triangle4 ..) h₂).trans (by linarith)
  · have fix (A) : b • T₁.K A = T₁.K A := Auto.smul_of_off ob (On.mono (T₁.on_K A) m₁.2.1)
    rw [show D.glued T₁ U' ξ χ i = b • D.glued T₁ U ξ χ i by simp only [glued, smul_glue, fix, smul_D b (fun A => (fix A).symm) eU]]
    have h₁ := thick T₁ m₁ χ m i; rw [← dist_smul b] at h₁
    have h₂ := add_le_add h₁ (nb.2 (Finset.mk_mem_product m (Finset.mem_univ i)))
    exact (le_trans (dist_triangle ..) h₂).trans (by linarith)

end Design
end Grand.Twisted

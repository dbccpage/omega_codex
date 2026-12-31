import Gln.GaussianModel.AllRanks.Twisted.FarCrossRatioValues
import Gln.GaussianModel.AllRanks.Twisted.Conjugation

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Values
open GaussianFoundations.Integers (constants)

variable {k L Ω : Lin} [Tensor k] [Complete k] [IsRich k] [World L] [Tame L] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} [Points G G] [Waves G]
  {V : Set G} {η r δ W : ℝ} {A : Curve k G G} {q : Quad G} {C : Curve Ω G G} {b : G} {O : Set Site} {j : SitedFieldEmbedding k L} {e : SitedFieldEmbedding k Ω}
  (x : Values L Ω (cocompact G))

def Crossed (C : Curve Ω G G) (c : PhaseProfile G → ℝ) (q : Quad G) (good : Auto L → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] (θ : I → Circle) (Q : Partition L I) (O : Set Site), O.Countable → Q.In Neutral → Q.In (On O) → ∀ S : Finset (PhaseProfile G), ∀ δ > 0,
    ∃ K : PhaseProfile G → L.Sub Unit, (∀ χ ∈ S, On Oᶜ (K χ)) ∧ (∀ᶠ ξ in cocompact G, Like C q.width S δ (·.profileAtFrequency ξ) (x.val ξ <| K ·)) ∧
      (∀ ψ, .flat ψ ∈ S → cost (K (.flat ψ)) ≤ δ) ∧ (∀ χ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, t • χ ∈ S → cost (K (t • χ)) ≤ c χ * t ^ 2 + δ) ∧
        ∃ a, good a ∧ Presents (constants L) δ (Q.mix fun i => q.cross K (θ i)) a

theorem exists_sites_off {Λ : Type*} {S : Finset Λ} {Ω : Lin} [Tensor Ω] {X : Λ → Ω.Sub Unit} (o : ∀ i ∈ S, On Oᶜ (X i)) :
    ∃ R : Set Site, R.Countable ∧ Disjoint O R ∧ ∀ i ∈ S, On R (X i) :=
  (exists_sites_finset S X).elim fun R h => ⟨R ∩ Oᶜ, h.1.mono Set.inter_subset_left, Set.disjoint_sdiff_right, fun i m => On.inter (h.2 i m) (o i m)⟩

variable {x} (ov : ∀ ξ, (x.val ξ).Over j e)
include ov

omit [Complete k] [IsRich k] [Tame L] [IsRich Ω] in
theorem Wide.frames {T : Frame k G G} {S K} (w : Wide x C W (j <| T.K ·) O S δ K) (c : O.Countable) : ∀ᶠ ξ in cocompact G, ∃ U, Whole C W U ∧ Disjoint O U.sites ∧
    (∀ χ ∈ S, dist (U.K (χ.profileAtFrequency ξ)) (x.val ξ (K χ)) ≤ δ) ∧ ∀ ψ, .flat ψ ∈ S → dist (U.K ψ) (e (T.K ψ)) ≤ δ + δ :=
  w.like.mono fun ξ h => by
    obtain ⟨U, u, d, n⟩ := h.off c fun χ m => (x.val ξ).on (w.off χ m)
    refine ⟨U, u, d, n, fun ψ m => ?_⟩
    have a := ((x.val ξ).dist_le (K (.flat ψ)) (j (T.K ψ))).trans (w.flat m); rw [(ov ξ).1] at a
    exact (dist_triangle _ (x.val ξ (K (.flat ψ))) _).trans (add_le_add (n (.flat ψ) m) a)

omit [Tame L] [IsRich k] in
theorem exists_split (pl : Plain V C) {T U : Frame k G G} {J : Type} [Fintype J] {α} {B : J → Profile G} (p : Parts α δ B) (t : Whole C W (T.map e))
    (u : Whole C α.mass (U.map e)) (d : Disjoint T.sites U.sites) (s : α.mass ≤ δ * W) (z : 0 < δ) (c : O.Countable) (l : U.sites ⊆ O) :
    ∃ S₀, ∃ δ₀ > 0, ∀ S ⊇ S₀, ∀ K, Wide x C W (j <| T.K ·) O S δ₀ K → ∀ χ ∈ S, split (fun i => j (T.D U (B i))) (K χ) ≤ 2 * δ := by
  classical
  obtain ⟨r, r₀, r₁⟩ := exists_pos_mul_lt z (3 * Fintype.card J + 1)
  choose s₀ ρ ρ₀ cont using fun i => t.exists_near_D u d (B i) r₀
  obtain ⟨δ₀, ⟨z₁, z₂⟩, z₀⟩ := (((eventually_le_nhds r₀).and (eventually_all.2 fun i => eventually_le_nhds (half_pos (ρ₀ i)))).and_frequently
    (frequently_gt_nhds 0)).exists
  refine ⟨(Finset.univ.biUnion s₀).image .flat, δ₀, z₀, fun S sub K w χ m => ?_⟩
  obtain ⟨ξ, ⟨T₂, t₂, d₂, n₁, n₂⟩, g⟩ := ((w.frames ov c).and (eventually_all.2 fun i => x.eventually_excess_le_val (K χ) (j (T.D U (B i))) r₀)).exists
  have d₂ := (d₂.mono_left l).symm
  have a := Finset.univ.sum_le_sum fun i _ => g i
  have b := split_le (fun i => e (T.D U (B i))) (fun i => T₂.D (U.map e) (B i)) (x.val ξ (K χ)) (T₂.K (χ.profileAtFrequency ξ))
  grw [p.split_le t₂ u d₂ pl s, dist_comm, n₁ χ m, z₁, Finset.sum_le_card_nsmul _ _ r fun i _ => ?_] at b
  · simp only [split, (ov ξ).1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, (x.val ξ).rk_eq] at a b ⊢; linarith
  rw [dist_comm, ← Frame.D_map]
  exact cont i t₂ u d₂ (fun ψ m => (n₂ ψ (sub (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨i, by simpa⟩)))).trans (by linarith [z₂ i]))
    (by simp [(ρ₀ i).le])

namespace ShearData
variable (P : ShearData V A q η)

theorem exists_match (plA : Plain V A) (pl : Plain V C) (ext : ∀ {w T}, Whole A w T → Whole C w (T.map e))
    (nj : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Neutral (j X)) (parts : Parts P.D.α P.δ fun i => P.D.ε • (P.D.A i).profileAtFrequency b)
    (room : ∀ χ ∈ P.S, ∀ i, ((χ.turn (P.θ i)).profileAtFrequency b).mass + P.D.α.mass ≤ q.width) :
    ∃ O ⊇ P.sites ∪ P.c.new, O.Countable ∧ Disjoint O P.T'.sites ∧ ∃ S₀, ∃ δ₀ > 0, ∀ K, Wide x C q.width (j <| P.T'.K ·) O S₀ δ₀ K →
      ∃ n : Auto L, On P.dials.S₁ᶜ n.1.graph ∧ cost n.1.graph ≤ 504 * P.δ ∧ ∀ χ ∈ P.S,
        (∀ i, dist (n • K (χ.turn (P.θ i))) (induced (mapCancel P.c j) (j (P.T.K P.D.E)) (j (P.T.D P.T' P.D.α)) (K (χ.turn (P.θ i)))) ≤ 188 * P.δ) ∧
        dist (n • (P.dials.map j).snd.Q.mix fun i => j (P.T'.K ((χ.turn (P.θ i)).profileAtFrequency b)))
          ((P.dials.map j).snd.Q.mix fun i => j (P.T.K ((χ.turn (P.θ i)).profileAtFrequency b))) ≤ 243 * P.δ := by
  classical
  have cO := P.countable.union P.c.countable
  obtain ⟨c, dc⟩ := exists_cancel (E' := ⊥) (bot_lt_iff_ne_bot.2 (P.T.K_eq_bot.not.2 (by
    linarith [P.whole.width, P.D.cells.mass, P.D.mass, P.D.ε_pos]))) P.T.countable (Class.bot _) (P.T.on_K P.D.E) (cO.union P.T'.countable)
  obtain ⟨U, u, sU, kU⟩ := P.whole.exists_down plA.full c rfl P.T.countable c.disjoint.symm
  obtain ⟨dT, dU, dO, d₁, d₂, lU, far⟩ : Disjoint P.T.sites P.T'.sites ∧ Disjoint P.T'.sites U.sites ∧ Disjoint (P.sites ∪ P.c.new ∪ c.new) P.T'.sites ∧
      Disjoint P.T'.sites (P.T.sites ∪ c.new) ∧ Disjoint (P.dials.S₁ ∪ P.dials.S₂) (P.T'.sites ∪ U.sites) ∧ U.sites ⊆ P.sites ∪ P.c.new ∪ c.new ∧
      ∀ R, Disjoint (P.sites ∪ P.c.new ∪ c.new) R → Disjoint (P.T.sites ∪ P.T'.sites ∪ R) (c.new ∪ P.c.new) ∧
        Disjoint (P.dials.S₁ ∪ P.dials.S₂) (P.T.sites ∪ P.T'.sites ∪ R ∪ c.new ∪ P.c.new) ∧ Disjoint R P.T.sites := by
    simp only [sU, sites] at dc ⊢; clear * - dc; have := P.apart; have := P.apart'; have := c.disjoint; have := P.c.disjoint
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun R _ => ⟨?_, ?_, ?_⟩⟩ <;> sites
  rw [← eq_sub_of_add_eq' P.D.cells.mass] at u
  have light := P.D.cells.light.trans P.D.cells.sq_le; have p := P.δ_pos
  obtain ⟨S₀, δ₀, z, sp⟩ := exists_split ov pl parts (ext P.whole') (ext u) dU light p (cO.union c.countable) lU
  obtain ⟨S, l, mem⟩ := ((eventually_ge_atTop S₀).and (P.S.eventually_all.2 fun χ _ => eventually_all.2 fun i =>
    eventually_finset_mem_atTop (χ.turn (P.θ i)))).exists
  refine ⟨_, Set.subset_union_left, cO.union c.countable, dO, S, δ₀, z, fun K w => ?_⟩
  have off {X : k.Sub Unit} (h : On (P.T'.sites ∪ U.sites) X) : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ (j X) := j.on (On.compl h d₂)
  have o₁ {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ X) : On P.dials.S₁ᶜ X := On.mono h (by simp)
  have o₂ {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ X) : On P.dials.S₂ᶜ X := On.mono h (by simp)
  have od := (P.dials.map j).on_snd
  have sp' (X) : split (fun i => j (P.T'.D U (P.D.ε • (P.D.A i).profileAtFrequency b))) (j (P.T'.K X)) ≤ 2 * P.δ := by
    have := parts.split_le P.whole' u dU plA light X
    simp only [split, j.excess_hom_eq, j.rk_eq] at this ⊢; linarith
  obtain ⟨g, ng, og, -, mix, fix⟩ := (P.dials.map j).snd.exists_swap Tame.rich (Dial.In.map (P := ⊤) ⟨fun _ => trivial, fun _ => trivial⟩ j fun _ => nj _)
    (fun _ => nj _) od (fun _ => o₂ (off (P.T'.on_D U _))) (Set.countable_union.1 P.dials.countable).1 P.dials.disjoint (fun _ => o₁ (off (P.T'.on_D U _)))
    (by rw [← j.map_finsetInf, j.rk_eq]; linarith [parts.rk_inf_le P.whole' u dU]) (by simpa only [P.whole'.top, j.map_top] using sp' 0)
    (D := fun i => j (P.T'.D U (P.D.ε • (P.D.A i).profileAtFrequency b))) (δ := 2 * P.δ)
  obtain ⟨R, cR, dR, oR⟩ := exists_sites_off w.off
  obtain ⟨π, oπ, cπ, fwd, bwd⟩ := ((P.D.cells.tied plA P.whole P.whole' dT).map j).exists_auto (mapCancel c j) (mapCancel P.c j) (mapCancel_in _ _ nj)
    (mapCancel_in _ _ nj) (nj _) (nj _) (nj _) ((P.T.countable.union P.T'.countable).union cR) Set.subset_union_left
    (by simpa only [mapCancel_new] using (far R dR).1) (j.on (On.inl (P.T.on_D P.T' _))) P.dials.countable (by simpa only [mapCancel_new] using (far R dR).2.1)
  refine ⟨π * g, Auto.mul_mem (o₁ oπ) og, by linarith [cost_complexity_graph_mul_le π g, cost_sizeBound_eq_zero_of_neutral ng], fun χ m => ⟨fun i => ?_, ?_⟩⟩
  · have m := mem χ m i
    exact (Auto.dist_mul_smul ..).trans ((add_le_add (fix _ (o₂ (On.mono (w.off _ m) fun s n h => n (.inl (.inl (.inr h))))) (sp S l K w _ m))
      (fwd _ (On.mono (oR _ m) (Set.subset_sdiff.2 ⟨Set.subset_union_right, (far R dR).2.2⟩)))).trans (by linarith))
  have oT' (X) := off (On.inl (P.T'.on_K X))
  refine (Auto.dist_mul_smul ..).trans ((add_le_add (mix _ (fun _ => o₂ (oT' _)) fun _ => sp' _) (?_ : _ ≤ 87 * P.δ + 5 * (28 * P.δ))).trans (by linarith))
  rw [smul_mix od.1 (o₂ oπ)]
  refine Partition.dist_mix_le _ (fun _ => od.1.off (o₂ (Auto.smul_mem oπ (glue_mem (fun _ => off (P.T'.on_D U _)) fun _ => oT' _))))
    (fun _ => od.1.off (o₂ (j.on (P.off_K le_rfl _)))) fun i => (dist_triangle_left ..).trans (add_le_add ((dist_smul π _ _).trans_le ?_)
      (bwd _ (j.on (On.mono (P.T.on_K _) (Set.subset_sdiff.2 ⟨fun s h => .inl (.inl h), dT⟩)))))
  have := P.D.cells.dist_induced plA P.whole' P.whole dT.symm parts c rfl d₁ c.disjoint.symm u dU kU (P.D.cells.turns χ m b i) fun _ => room χ m _
  rw [← P.T'.D_symm, P.D.cells.star, ← j.dist_eq] at this
  simpa only [induced, glue, map_down, Hom.map_sup, Hom.map_inf, Hom.map_finsetInf] using this

omit [Complete k] [IsRich k] [Tame L] [IsRich Ω] in
theorem dist_sheared {S K χ} {χ' : PhaseProfile G} (w : Wide x C q.width (j <| P.T'.K ·) (P.dials.S₁ ∪ P.dials.S₂) S P.δ K) (m : χ ∈ q.pair)
    (eq : ∀ θ ξ, (χ'.turn θ).profileAtFrequency ξ = (χ.turn θ).profileAtFrequency (ξ * b)) (room : ∀ᶠ ξ in cocompact G, P.Room ξ b) (m₁ : ∀ a i, (P.B a).turn (P.θ i) ∈ S)
    (m₂ : ∀ a i, .flat (P.slice b χ a i) ∈ S) (m₃ : ∀ p, χ'.turn (P.phase p) ∈ S) :
    dist ((P.dials.map j).sheared (fun a i => K ((P.B a).turn (P.θ i))) fun a i => j (P.T'.K (P.slice b χ a i)))
      ((P.dials.map j).Q.mix fun p => K (χ'.turn (P.phase p))) ≤ 4 * η := by
  have o (X) : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ (j (P.T'.K X)) := j.on (On.compl (P.T'.on_K X) (P.apart'.mono Set.subset_union_right Set.subset_union_left))
  rw [Dials.sheared_eq _ (fun a i => w.off _ (m₁ a i)) fun _ _ => o _]
  refine Partition.dist_mix_le _ (fun _ => (P.dials.map j).on_Q.off (glue_mem (fun _ => o _) fun a => w.off _ (m₁ a _)))
    (fun p => (P.dials.map j).on_Q.off (w.off _ (m₃ p))) fun p => ?_
  obtain ⟨U, h⟩ := (w.frames ov P.dials.countable).choice
  have f {χ} (m : χ ∈ S) := follows_of_le (h.mono fun ξ h => h.2.2.1 χ m)
  have g {ψ} (m : .flat ψ ∈ S) : x.Follows (P.δ + P.δ) (j (P.T'.K ψ)) fun ξ => (U ξ).K ψ := 
    follows_of_le (h.mono fun ξ h => by rw [(ov ξ).1]; exact h.2.2.2 ψ m)
  refine (((Follows.finsetInf (s := .univ) fun a _ => (f (m₁ a p.1)).sup (g (m₂ a p.2))).move (δ' := η) ?_).dist_le (f (m₃ p))).trans ?_
  · filter_upwards [h, room] with ξ h room; rw [eq]; exact P.marks.dist_le m h.1 (room χ m p.1 p.2)
  · rw [Finset.card_univ]; linarith [P.small, P.δ_pos]

theorem eventually_crossed (hV : V ∈ 𝓝 1) (plA : Plain V A) (pl : Plain V C) (ext : ∀ {w T}, Whole A w T → Whole C w (T.map e))
    (nj : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Neutral (j X)) {Z : PhaseProfile G → L.Sub Unit} {Y : PhaseProfile G → P.J → L.Sub Unit} {c : PhaseProfile G → ℝ}
    (hZ : ∀ χ ∈ P.D.S₂, On P.sitesᶜ (Z χ) ∧ cost (Z χ) ≤ r ∧ c χ * P.D.ε * q.width ≤ r / 2) (ε₁ : P.D.ε ≤ 1) (r₀ : 0 < r) (r₁ : P.D.price * r ≤ P.δ)
    (lZ : ∀ᶠ ξ in cocompact G, Like C P.D.ε P.D.S₂ P.D.δ₂ (P.D.ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·)) (oY : ∀ a i, On P.dials.S₁ᶜ (Y (P.B a) i))
    (gl : ∀ᶠ ξ in cocompact G, P.D.Glued C P.sites {P.T.map e} ξ (x.val ξ <| Z ·) (x.val ξ <| Y · ·)) :
    ∀ᶠ b in cocompact G, ∀ good, Crossed x C c (q.shear b) good →
      ∃ (a n : Auto L) (X : _), good a ∧ Presents (constants L) η X a ∧ cost n.1.graph ≤ 600 * η ∧ dist (n • X) (P.ratio j Y b) ≤ 3000 * η := by
  classical
  obtain ⟨𝒢, m𝒢, room⟩ := P.exists_room
  filter_upwards [m𝒢, P.D.cells.parts, P.D.cells.room] with b mb parts room' good lang
  have p := P.δ_pos; have le := P.δ_le; have := P.D.ε_pos; have := q.width_pos
  obtain ⟨O, lO, cO, dO, S₁, δ₁, z₁, h₁⟩ := P.exists_match ov plA pl ext nj parts room'
  obtain ⟨s, S₂, δ₂, z₂, h₂⟩ := P.D.exists_marks pl x ov (ext P.whole) (ext P.whole') P.c P.countable Set.subset_union_left P.apart' (fun χ m => (hZ χ m).1) lZ
  obtain ⟨S, l₁, l₂, m₀, m₁, m₂, m₃, m₄, m₅, m₆⟩ : ∃ S, S₁ ≤ S ∧ S₂ ≤ S ∧ (∀ χ ∈ P.D.S₂, P.D.ε • χ ∈ S) ∧ (∀ a i, (P.B a).turn (P.θ i) ∈ S) ∧
      (∀ χ ∈ q.pair, ∀ a i, .flat (P.slice b χ a i) ∈ S) ∧ (∀ p, (q.shear b).zeros.turn (P.phase p) ∈ S) ∧ (∀ p, (q.shear b).cell.turn (P.phase p) ∈ S) ∧
      .flat q.ψ ∈ S ∧ .flat q.β ∈ S := Eventually.exists (f := atTop) (by
    simp only [eventually_and, Finset.eventually_all, eventually_all, eventually_finset_mem_atTop, eventually_ge_atTop, implies_true, and_self])
  obtain ⟨δ, z, t⟩ := exists_between (show 0 < min (min δ₁ δ₂) (min P.δ (P.D.ε / q.width * r / 6)) by positivity)
  simp only [lt_min_iff] at t
  obtain ⟨S', l', δ', z', h⟩ := exists_wide hV pl x (ext P.whole') (fun ψ => nj (P.T'.K ψ)) (fun ξ _ => (ov ξ).1 _) cO (fun ψ => j.on (On.compl (P.T'.on_K ψ) dO)) S z
  have dl : P.dials.S₁ ∪ P.dials.S₂ ⊆ O := fun s h => lO (.inl (.inr h))
  have oQ := (P.dials.map j).on_Q.subset dl
  obtain ⟨K₀, off, like, flat, deg, a, ga, τ, Q, pr⟩ := lang _ P.phase (P.dials.map j).Q O cO (.prod (fun _ => nj _) fun _ => nj _) oQ S' _ (lt_min z z')
  obtain ⟨a₀, o₀, w, c₀⟩ := h K₀ (fun χ m => off χ (l' m)) (like.mono fun _ h => h.mono le_rfl (min_le_right ..))
  replace c₀ := c₀ fun ψ m => (flat ψ m).trans (min_le_right ..)
  obtain ⟨n, o₁, cn, hn⟩ := h₁ _ (w.mono le_rfl l₁ t.1.1.le)
  obtain ⟨ex, gl'⟩ := h₂ _ (w.mono lO l₂ t.1.2.le)
  obtain ⟨a₁, mt, c₁⟩ := ex r fun χ m => ⟨le_of_mul_le_mul_left (a := P.D.ε / q.width) (by
    have k := cost_rank_mul_complexity_down_le (mapCancel P.c j) (mapCancel_in _ _ nj) (On.mono (w.off _ (m₀ χ m)) fun s n h => n (lO (.inr (by simpa using h))))
    grw [j.rk_eq, P.D.cells.rk_K P.whole', P.D.mass, cost_complexity_smul_le a₀ (K₀ _), deg χ _ ⟨P.D.ε_pos, ε₁⟩ (l' (m₀ χ m)), min_le_left] at k
    have : c χ * P.D.ε ^ 2 ≤ P.D.ε / q.width * (r / 2) := by grw [← (hZ χ m).2.2]; exact le_of_eq (by field_simp)
    linarith) (by positivity), (hZ χ m).2.1⟩
  have same (χ) (m : χ ∈ P.S) (i) :
      dist (a₁ • induced (mapCancel P.c j) (j (P.T.K P.D.E)) (j (P.T.D P.T' P.D.α)) (a₀ • K₀ (χ.turn (P.θ i)))) (Y χ i) ≤ 181 * P.δ := by
    refine ((x.follows_self _).dist_le (follows_of_le ?_)).trans (zero_add _).le
    filter_upwards [gl, gl' a₁ mt, P.D.rigid] with ξ ⟨U, u, d, n₁, n₂⟩ ⟨U', u', d', n₃, n₄⟩ rig
    have k := rig pl (ext P.whole) u' u (d'.mono_left Set.subset_union_left) (d.mono_left Set.subset_union_left) fun χ m =>
      (dist_triangle_right ..).trans ((add_le_add (n₃ χ m) (n₁ χ m)).trans (by linarith))
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_comm ..).trans_le (n₄ _ ⟨ext P.whole, Set.subset_union_left, by simp [z₂.le]⟩ χ m i))
      ((dist_glue ..).trans k) (n₂ _ rfl χ m i)).trans (by linarith))
  have oa₁ : On P.dials.S₁ᶜ a₁.1.graph := On.mono mt.1 fun s n h => n (.inr (.inl h))
  have oa₂ : On P.dials.S₂ᶜ a₁.1.graph := On.mono mt.1 fun s n h => n (.inr (.inr h))
  have snd (χ) (m : χ ∈ P.S) : dist ((a₁ * n) • (P.dials.map j).snd.Q.mix fun i => j (P.T'.K ((χ.turn (P.θ i)).profileAtFrequency b)))
      ((P.dials.map j).snd.Q.mix fun i => j (P.T.K ((χ.turn (P.θ i)).profileAtFrequency b))) ≤ 243 * P.δ := by
    refine (Auto.dist_mul_smul ..).trans ((add_le_add (hn χ m).2 (dist_le_zero.2 ?_)).trans (add_zero _).le)
    simp only [smul_mix (P.dials.map j).on_snd.1 oa₂, Auto.smul_of_off mt.1 (j.on (On.inl (P.T.on_K _)))]
  have oK {χ} (m : χ ∈ S) := oQ.off (w.off χ m)
  have ker {χ χ'} (m : χ ∈ q.pair) (eq) (m') := (dist_triangle_left _ (P.kernel j Y b χ) _).trans (add_le_add ((dist_smul (a₁ * n) _ _).trans_le
    (P.dist_sheared (χ' := χ') ov (w.mono dl le_rfl t.2.1.le) m eq (mem_of_superset m𝒢 fun ξ h => room ξ h b mb) m₁ (m₂ χ m) m')) (show _ ≤ 612 * η by
      have od := (P.dials.map j).on_fst.1; have oan := Auto.mul_mem oa₁ o₁
      rw [Dials.sheared, smul_glue]
      refine (dist_finsetInf ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => (dist_sup_sup ..).trans
        (add_le_add (?_ : _ ≤ 188 * P.δ + 181 * P.δ) (snd _ (P.mem_turn χ m a)))).trans (by rw [Finset.card_univ, nsmul_eq_mul]; linarith [P.small]))
      beta_reduce; rw [smul_mix od oan]
      exact Partition.dist_mix_le _ (fun i => od.off (Auto.smul_mem oan (On.mono (w.off _ (m₁ a i)) fun s n h => n (dl (.inl h))))) (fun i => od.off (oY a i))
        fun i => (Auto.dist_mul_smul ..).trans (add_le_add ((hn _ (P.mem_B a)).1 i) (same _ (P.mem_B a) i))))
  have fl {ψ} (m : .flat ψ ∈ P.S) (m' : .flat ψ ∈ S) : dist ((a₁ * n) • a₀ • K₀ (.flat ψ)) (j (P.T.K ψ)) ≤ δ + 243 * P.δ := by
    have k := snd _ m; have od := (P.dials.map j).on_snd.1
    simp only [show ∀ θ, ((PhaseProfile.flat ψ).turn θ).profileAtFrequency b = ψ from fun _ => rfl] at k
    rw [Partition.mix_const _ (od.off (j.on (On.compl (P.T'.on_K ψ) (dO.mono_left fun s h => dl (.inr h))))),
      Partition.mix_const _ (od.off (j.on (On.mono (P.off_K le_rfl ψ) (by simp))))] at k
    exact (dist_triangle ..).trans (add_le_add ((dist_smul ..).trans_le (w.flat m')) k)
  refine ⟨a, a₁ * n * a₀, _, ga, ⟨τ, Q, pr.1, pr.2.1, pr.2.2.1, pr.2.2.2.1, pr.2.2.2.2.trans
    (mul_le_mul_of_nonneg_right ((min_le_left ..).trans (by linarith)) (rk_nonneg _))⟩, by linarith [cost_complexity_graph_mul_le (a₁ * n) a₀, cost_complexity_graph_mul_le a₁ n], ?_⟩
  rw [mul_smul, smul_mix oQ o₀]; simp only [Quad.cross, smul_cross, Quad.shear_ψ, Quad.shear_β]
  grw [mix_cross _ (fun p => oK (m₃ p)) (fun _ => oK m₅) (fun p => oK (m₄ p)) fun _ => oK m₆, Partition.mix_const _ (oK m₅), Partition.mix_const _ (oK m₆),
    smul_cross, ratio, dist_cross, fl P.mem_flat.1 m₅, fl P.mem_flat.2 m₆, ker (by simp [Quad.pair]) (fun θ ξ => (q.frequency_turn_shear b θ ξ).1) m₃,
    ker (by simp [Quad.pair]) (fun θ ξ => (q.frequency_turn_shear b θ ξ).2) m₄]
  linarith

end ShearData
end Grand.Twisted

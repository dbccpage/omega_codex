import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeRows

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding Native
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {H U : P → ℝ} {l : Filter I} {β : Set (X.self.Fn →ₒ X.self.Fn)} {N K K' J : ℕ} {δ θ σ : ℝ} {m m' M η e ζ ξ : ℝ≥0}

structure Native.Extends (A : Native X) {h : (convex P).Convex} (p : Module.End A.R A.N → Prop) (K : ℕ) (δ : ℝ) (ξ : ℝ≥0) (Φ : ℝ × ℝ → A.Sub) (Γ Z O : Deg h → A.Sub) : Prop where
  maps : ∃ π : Module.End A.R A.N, p π ∧ (∀ D, (Z D).map π = Z D ∧ (O D).map π = ⊥) ∧ (Φ (δ, δ)).map π ≤ Γ ((3 * d + δ) • (convex P).polar h) ∧
    𝔤 (Γ ((3 * d : ℝ) • (convex P).polar h)) ((Φ 0).map π) ≤ ξ
  short : ∀ n ≤ K, letI D := (n + 3 * d : ℝ) • (convex P).polar h; 𝔤 (Φ (n + δ, n + δ) ⊔ (Z D ⊔ O D)) ⊥ ≤ 𝔤 (Γ D) ⊥ + 𝔤 (O D) ⊥ + ξ

theorem MatrixSequenceModule.TranslatesApproximateTest.mono {A : MatrixSequenceModule X} {h} {T : Test (X.self.all.axes h)} {Γ ℓ a} (c : A.TranslatesApproximateTest T H β K' δ m η Γ ℓ a) (l : K ≤ K') : A.TranslatesApproximateTest T H β K δ m η Γ ℓ a :=
  fun g m => (c g m).imp fun _ => And.imp_left (·.mono l)

theorem Deep.Loose.le {S : Deep B H l} {wide τ Z} {m m' : ℝ} (h : S.Loose wide τ m Z) (le : m ≤ m') : S.Loose wide τ m' Z :=
  { h with bounded := h.bounded.mono fun _ k => k.trans (ENNReal.ofReal_le_ofReal le) }

theorem IsSlowFamily.shorten {𝔅 E h} {A : I → Native X} {τ τ' m Z} (k : IsSlowFamily 𝔅 H l E h A τ m Z) (up : ∀ i, 0 ≤ (h i).1) (pos : 0 ≤ τ') (le : τ' ≤ τ) :
    IsSlowFamily 𝔅 H l E h A τ' m Z :=
  ⟨pos, k.mono, k.full, k.bounded.mono fun i ⟨Γ, a, b, c⟩ => ⟨Γ, a, (k.mono i (Prod.mk_le_mk.2 ⟨le, le⟩)).trans b,
    (Gauge.mono_left _ (a.mono (smul_le_smul_of_nonneg_right (add_le_add_left le 1) (up i)))).trans c⟩,
    k.base.mono fun _ o _ _ _ _ a b c e f => o ⟨a.1, a.2.trans le⟩ b c e (f.trans le), fun a b c e => k.takes a b c (e.trans (Prod.mk_le_mk.2 ⟨le, le⟩))⟩

theorem Scales.IsSmall.mono' {S : Scales κ B H l} (h : S.IsSmall N) (pos : 0 < K) (le : K ≤ N) : S.IsSmall K :=
  Eventually.mono h fun i k j => (k j).imp_right <| .imp_right <| .imp_right (dominates_mono (B.convex (S.E i).2) (by gcongr))

theorem Scales.dom (S : Scales κ B H l) (cv : IsConvex H) {i} {g : Deg (S.h i)} (k : (convex P).Dominates ((N : ℝ)⁻¹ • (S.E i).1) g) :
    (convex P).Dominates ((N : ℝ)⁻¹ • (S.h i).1) g := by
  rw [congrArg ((N : ℝ)⁻¹ • ·) (S.eq i)]
  have c := Divisors.smul_mem (c := (N : ℝ)⁻¹) (by positivity) cv
  exact k.imp (fun k => (congrArg IsConvex (by module)).mp (Divisors.add_mem k c)) fun k => (congrArg IsConvex (by module)).mp (Divisors.add_mem k c)

variable [NeZero d]

set_option maxHeartbeats 800000 in
theorem Scales.IsLatticeEnlargement.joins {S : Scales κ B H l} {A : I → Native X} {L : ∀ i, (A i).Limit} {i cv Γ Z O Γ' Z' x Φ} {Φ' : ℝ × ℝ → (L i).host.Sub}
    (f : S.IsLatticeEnlargement β L J δ θ σ m' η e i (S.fat L cv U i) U Γ Z Γ' Z' x) (q : (A i).Quotient (S.T i) (S.g i) N (5 * δ) m η ζ Γ Z x) (o : (A i).Lattice O)
    (other : ∀ n ≤ J, ∀ t ∈ Set.Icc 0 (n + δ), 𝔤 (S.fat L cv U i O (t, t)) ((L i).lim (O ((n + 3 * d : ℝ) • (convex P).polar (S.h i)))) ≤ ↑(η + η))
    (rel : (A i).Extends (L i).Lifts K δ ξ Φ Γ Z O) (mono : Monotone Φ) (large : IsLarge H) (far : K + K' ≤ J) (top : J + 3 * d + 2 ≤ N) (mem : θ ∈ Set.Ioc 0 (δ / 2)) (error : η + η ≤ e / 2) (bound : m + e ≤ M)
    (mean : ∀ a ≥ 0, letI F (a) := (L i).lim (Φ a) ⊔ (S.fat L cv U i Z a ⊔ S.fat L cv U i O a); F a ≤ Φ' a ∧ Φ' a ≤ (𝔤).closure (F (a + (θ, θ)))) :
    letI W (Z : Deg (S.h i) → _) := (L i).hull (Z (d • (convex P).polar (S.h i))) (U + (2 * d : ℝ) • (S.E i).1)
    (L i).host.even.Joins H β K K' θ σ M m' e (ξ + 4 * η) (S.T i) Φ' Γ' Z' (W Z) (W O) (lengths Γ) (lengths Z) (lengths O) x := by
  obtain ⟨⟨π, comm, same, into, onto⟩, ⟨_, u, v⟩, pθ, half⟩ := And.intro rel.maps (And.intro q.tame mem)
  obtain ⟨⟨p, commutes, image⟩, b, b', calm, calm', close⟩ := And.intro comm f.calm
  have pδ : 0 ≤ δ := by linarith
  have big : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  have rise : Monotone (S.fat L cv U i Γ) := ((L i).wide_enlargement big u.1).mono large.nonneg (S.up i)
  have len {V} (k : (A i).Lattice V) (n : ℕ) : 𝔤 (V ((n + 3 * d : ℝ) • (convex P).polar (S.h i))) ⊥ = lengths V n := (ENNReal.coe_toNNReal (k.finite _)).symm
  have size {V} {W : (L i).host.Sub} (k : (A i).Lattice V) {n : ℕ} (l : 𝔤 W ((L i).lim (V ((n + 3 * d : ℝ) • (convex P).polar (S.h i)))) ≤ ↑(η + η)) : 𝔤 W ⊥ ≤ lengths V n + ↑(e / 2) :=
    (Gauge.triangle ..).trans ((add_le_add (l.trans (ENNReal.coe_le_coe.2 error)) (((L i).gauge_bot _).trans (len k n).le)).trans_eq (add_comm ..))
  have first := (f.near 0 bot_le 0 (by simpa)).1
  have low := S.hull_le_enlargement L cv U i
  refine ⟨MatrixSequenceModule.Full.even (A := (L i).host) fun c => LatticeTranslates.spanned_keeps (by simpa using! wild_const c), ne_top_of_le_ne_top (by finiteness) (size u.1 first),
    le_inf (le_inf ?_ ((le_sup_of_le_right (le_sup_of_le_left (low Z))).trans (mean 0 le_rfl).1)) ((low Z).trans (f.bot 0 le_rfl)), ⟨p, fun _ => commutes _, ?_,
      ((L i).map_hull commutes image).trans (by rw [(same _).1]), ((L i).map_hull commutes image).trans (by simp [(same _).2, Limit.hull, (L i).bot, LatticeTranslates.spanned]), ?_⟩,
    ⟨b, b', calm.mono (by omega), calm'.mono (by omega), close⟩, fun n l => ?_⟩
  · exact (((((L i).hull_mono (q.le _)).trans (low Γ)).trans (rise (b := (δ, δ)) ⟨pδ, pδ⟩)).trans (Gauge.le_closure ..)).trans f.top
  · have le : 0 + (θ, θ) ≤ (δ, δ) := by rw [zero_add]; gcongr <;> linarith
    refine le_trans ((Submodule.map_mono (mean 0 le_rfl).2).trans (PartialClassEmbedding.map_closure (Gauge.eq_zero _ ?_))) f.top
    simp only [Submodule.map_sup, image]
    refine sup_le (le_sup_of_le_left (le_trans ((L i).mono (((Submodule.map_mono (mono le)).trans into).trans (u.mono (le_of_eq ?_)))) (((L i).isLimit u.1).le_plus big _)))
      (le_trans (sup_le ((L i).map_enlargement_le commutes image (fun D => (same D).1.trans_le (q.le D)) _) ((L i).map_enlargement_le commutes image (fun D => (same D).2.trans_le bot_le) _)) (rise le))
    change (3 * d + δ) • (S.h i).1 = δ • H + δ • (S.E i).1 + ((3 * d : ℝ) • (S.h i).1 - 0)
    rw [S.eq]; module
  · rw [Nat.cast_zero, zero_add] at first
    exact (Gauge.triangle ..).trans ((add_le_add first (((Gauge.anti_right _ ((image _).ge.trans (Submodule.map_mono (le_sup_left.trans (mean 0 le_rfl).1)))).trans
      ((L i).gauge ..)).trans onto)).trans (ENNReal.coe_le_coe.2 ((le_self_add (a := η + η + ξ) (b := 2 * η)).trans_eq (by ring))))
  have near := f.near n (by omega) (n + θ) ⟨by positivity, by linarith⟩
  refine ⟨le_trans (add_le_add (ENNReal.coe_le_coe.1 ((len u.1 n).ge.trans ((Gauge.mono_left _ (u.mono (smul_le_smul_of_nonneg_right (by norm_cast; omega) big.nonneg))).trans u.bounded)))
    le_rfl) bound, size u.1 near.1, size v.1 near.2, ?_⟩
  have t : n + θ + θ ∈ Set.Icc 0 (n + δ) := ⟨by positivity, by linarith⟩
  have sups (a b c e : (L i).host.Sub) : 𝔤 (a ⊔ b) (c ⊔ e) ≤ 𝔤 a c + 𝔤 b e := by simpa using gauge_map_sup 𝔤 .id a b c e
  have short := ((L i).gauge_bot _).trans (rel.short n l)
  rw [len u.1, len o, (L i).sup, (L i).sup] at short
  refine ((Gauge.mono_left _ (mean (n + θ, n + θ) (Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩)).2).trans ((Gauge.closure_left ..).trans_le (Gauge.triangle ..))).trans
    ((add_le_add ((sups ..).trans (add_le_add (Gauge.eq_zero _ ((L i).mono (mono (b := (n + δ, n + δ)) ⟨t.2, t.2⟩))).le ((sups ..).trans (add_le_add
      ((Gauge.mono_left _ (f.bot (n + θ + θ, n + θ + θ) ⟨t.1, t.1⟩)).trans (f.near n (by omega) _ t).2) (other n (by omega) _ t))))) short).trans_eq (by push_cast; ring))

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_sides (K K' : ℕ) : ∃ (N : ℕ) (C : ℝ≥0), 0 < C ∧ 0 < N ∧ ∀ {P : Type} (κ : Type) [Divisors P] [Fintype κ] {X : Model P d} {H}, IsConvex H → IsLarge H →
    ∀ δ ∈ Set.Ioc (0 : ℝ) 5⁻¹, ∀ m, ∀ η > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε > 0, ∀ {I : Type} {B : Base X} {l : Filter I} {𝔅 wide β s a} (S : Scales κ B H l), B.Spans 𝔅 wide → S.IsSmall N →
      S.IsSteady β ε s a → 1 ≤ s → a ∈ Set.Ioc 0 1 → ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : Bool → ∀ i, Deg (S.h i) → _} {x : Bool → I → ℝ} {Φ} {ζ ξ m' : ℝ≥0},
        (∀ k i, (A i).Lattice (Γ k i) ∧ (A i).Lattice (Z k i)) →
        (∀ k, ∀ᶠ i in l, (A i).Quotient (S.T i) (S.g i) N (5 * δ) m η ζ (Γ k i) (Z k i) (x k i) ∧ ∀ D, (L i).Keeps (Γ k i D)) → IsSlowFamily 𝔅 H l (S.E ·) S.h A (K + 2 + 5) m' Φ →
        (∀ᶠ i in l, ∀ k, (A i).Extends (L i).Lifts K δ ξ (Φ i) (Γ k i) (Z k i) (Z (!k) i)) → ∀ᶠ M : ℝ≥0 in atTop, ∃ (Φ' : _) (Γ' Z' : Bool → _),
          letI R := (S.limit L).even.Rows wide (K + 2) M (2 * M / θ * ·)
          R Φ' ∧ (∀ k, R (Γ' k)) ∧ (∀ k, R (Z' k)) ∧ ∀ᶠ i in l, 
            (∀ k, letI U := (L i).lim (Γ k i ((3 * d : ℝ) • (convex P).polar (S.h i))); U ≤ Γ' k 0 i ∧ 𝔤 (Γ' k 0 i) U ≤ ↑(C * η)) ∧
            (∀ j k, ∀ t ≥ (0 : ℝ), ∀ s ∈ secs X (t • (S.E i).1 - S.g i j), Γ' k 0 i ≤ (Z' k (0, t) i).comap ((L i).host.even.y (raise s))) ∧ ∃ (W : Bool → _) (ℓ ℓ' : Bool → _), ∀ k,
              (L i).host.even.Joins H β K K' θ (s * C * (η + a * ζ)) M (m / η) (C * η) (ξ + 4 * η) (S.T i) (Φ' · i) (Γ' k · i) (Z' k · i) (W k) (W !k) (ℓ k) (ℓ' k) (ℓ' !k) (x k i) := by
  refine (exists_isLatticeEnlargement d (K + K' + 7)).imp fun N => .imp fun C ⟨four, far, fattens⟩ => ⟨by positivity, by omega, fun {P} κ _ _ X H cv large δ narrow m η pos => ?_⟩
  obtain ⟨θ, mem, ε, pε, fattens⟩ := fattens κ (X := X) cv large δ narrow m η pos
  have one : θ ≤ 1 := by linarith only [mem.2, narrow.2]
  refine ⟨θ, ⟨mem.1, one⟩, ε, pε, fun {I B l 𝔅 wide β s a} S spans little steady ls la => ?_⟩
  obtain ⟨U, fattens⟩ := fattens S spans little steady ls la
  intro A L Γ Z x Φ ζ ξ m' lattice q slow rel
  have window : (K + 2 + 5 : ℝ) ∈ Set.Icc (0 : ℝ) ↑(K + K' + 7) := ⟨by positivity, by norm_cast; omega⟩
  filter_upwards [eventually_ge_atTop (m' + ((η + η + m + C * η) + (η + η + m + C * η)))] with M bound
  have above := le_of_add_le_right (le_of_add_le_right bound)
  choose Γ' Z' rows facts using fun k => fattens L (lattice k · |>.1) (lattice k · |>.2) (q k) (le_self_add.trans above) window
  have big (i) : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  have near (k) := (facts k).mono fun i f n o t (w : t ∈ Set.Icc 0 _) => (Gauge.mono_left _ (f.bot (t, t) ⟨w.1, w.1⟩)).trans (f.near n o t w).2
  have loose (k) := spans.loose (τ := K + 2 + 5) (m := ↑(η + η + m + C * η)) (W := fun i => S.fat L cv U i (Z k i)) large S.eq S.deep S.up (fun i => (L i).wide_enlargement (H := S.fibre cv i) (E := S.base cv i) (big i) (lattice k i).2) <|
    ((near k).and (q k)).mono fun i ⟨e, ⟨⟨_, _, tame⟩, _, _, _⟩, _⟩ => (Gauge.triangle ..).trans ((add_le_add (e _ le_rfl _ ⟨window.1, le_add_of_le_of_nonneg window.2 narrow.1.le⟩) (((L i).gauge_bot _).trans
      ((Gauge.mono_left _ (tame.mono (smul_le_smul_of_nonneg_right (by norm_cast; omega) (big i).nonneg))).trans tame.bounded))).trans
        (by rw [ENNReal.ofReal_coe_nnreal]; exact ENNReal.coe_le_coe.2 le_self_add))
  obtain ⟨n, top⟩ := spans.top
  obtain ⟨Φ', slow', mean⟩ := ((slow.loose spans large S.eq S.deep L).sup ((loose true).sup (loose false) NNReal.zero_le_coe NNReal.zero_le_coe) m'.coe_nonneg (by positivity)).le (m' := M) bound |>.exists_rows
    (top.comp S.deep) (by positivity) mem.1 one
  refine ⟨Φ', Γ', Z', slow', (rows · _ (by simp)), (rows · _ (by simp)), ?_⟩
  filter_upwards [eventually_all.2 facts, eventually_all.2 near, rel, mean, eventually_all.2 q] with i f near rel mean q
  refine ⟨fun k => ⟨(f k).low, le_trans (by simpa only [Nat.cast_zero, zero_add] using! ((f k).near 0 bot_le 0 (by simpa using narrow.1.le)).1)
      (ENNReal.coe_le_coe.2 ((two_mul η).ge.trans (mul_le_mul_left (four.trans' (by norm_num)) η)))⟩,
    fun j k => (f k).kills j, fun k => (L i).hull (Z k i (d • (convex P).polar (S.h i))) (U + (2 * d : ℝ) • (S.E i).1), (lengths <| Γ · i), (lengths <| Z · i), fun k =>
    (f k).joins (q k).1 (lattice (!k) i).2 (near !k) (rel k) (slow.mono i) large le_self_add far mem (by grw [← four]; exact le_of_eq (by ring))
      ((add_le_add le_add_self le_rfl).trans above) ?_⟩
  cases k; exacts [by simpa only [sup_comm (S.fat L cv U i (Z false i) _)] using! mean, mean]

end FormsAsCovers.Summit.Diagonal

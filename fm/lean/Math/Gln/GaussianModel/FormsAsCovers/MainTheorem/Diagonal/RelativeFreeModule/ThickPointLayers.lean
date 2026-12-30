import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ExactCovering

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Square
open Pairing (gen_le_all)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} {S : B.Square} {C : S.Slight} {D R : P → ℝ} {L ε : ℝ} [OpField K] [Consts K S.G]
  {j : K →ₒ X.F} {F₀ : Set X.F} {β : Set (X.F →ₒ X.F)}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter
local notation "𝒦" => (span Kᵐᵒᵖ (S.x '' range j) : Set S.G)
local notation "J₁" => Function.Embedding.trans even even
local notation "J₂" => Function.Embedding.trans even (Function.Embedding.trans odd even)

variable (S D) in
abbrev Square.poly : AddSubmonoid S.E := .closure (image2 (twice S.x · * twice S.y ·) (secs X D) (secs X D))

theorem Square.poly_le (c : IsConvex D) : S.poly D ≤ S.polys := AddSubmonoid.closure_le.2 (image2_subset_iff.2 fun _ a _ b => term_mem (.of_mem ⟨D, c, a⟩) (.of_mem ⟨D, c, b⟩))

namespace Square.Slight.Action

variable (H : C.Action) (core : S.IsCore j F₀)
include core

theorem exists_cleared (c : IsConvex D) (p : 0 < ε) (J) : ∃ δ > 0, ∀ ⦃g⦄, g ⊆ 𝒦 → C.Clears δ D g → ∃ p : S.G → S.E, MapsTo p g (S.poly D) ∧
    letI Y := ⨆ f ∈ g, (H.val (move J (p f))).range; Rk Y (H.row J g ⊤) ≤ .ofReal ε ∧ Rk (H.row J g ⊤) Y ≤ .ofReal ε := by
  obtain ⟨δ, z, small⟩ := H.modulus p
  refine ⟨δ, z, fun g sub ⟨σ, τ, p, mσ, mτ, h, slight⟩ => ⟨p, (h · · |>.2), ?_⟩⟩
  let u (f) := H.x (move J σ.1) * H.at' J f * H.y (raise (move J τ.1))
  have value {f} (m : f ∈ g) : letI e := moveHom J (twice S.x σ * S.embed f * twice S.y τ - p f); e ∈ S.polys ∧ H.val e = u f - H.val (move J (p f)) := by
    have := H.val_both ((IsTight.of_mem mσ).move J) ((IsTight.of_mem mτ).move J) (H.fixed_mem core (sub m) J)
    simpa only [hom_move, map_sub, map_mul] using! (H.val_sub this.1 (move_mem (poly_le c (h f m).2) J)).imp_right (·.trans (congrArg (· - _) (this.2.trans (rfl : _ = u f))))
  have same : ⨆ f ∈ g, (u f).range = H.row J g ⊤ := biSup_congr fun f m => by
    obtain ⟨T, a, b⟩ := (h f m).1
    simp only [u, ← (H.commute_x (H.fixed_mem core (sub m) J) ((IsTight.of_mem mσ).move J) (S.embed.apart ((lies_move J a).apart (lies_move J b)
      ((disjoint_image_iff J.injective).2 disjoint_compl_right)))).eq, at', mul_assoc (H.val _), Submodule.map_top]
    have unit : IsUnit (H.x (move J σ.1)) := H.acts.unit (σ := .map (moveHom J : 𝔽 →+* 𝔽).toMonoidHom σ) (mσ.imp fun _ h => ⟨h.1, move_mem_sections J h.2⟩)
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ((Module.End.isUnit_iff _).1 (unit.mul (((τ.isUnit.map (moveHom J)).map raise).map H.y))).2)
  obtain ⟨γ, e⟩ := exists_move_on J slight.finite.countable
  have := small (N := moveHom J '' _) (image_subset_iff.2 (image_subset_iff.2 fun _ m => (value m).1)) ((slight.copy γ).mono le_rfl (image_congr e).le)
  rw [iSup_image, iSup_image, biSup_congr fun _ m => congrArg LinearMap.range (value m).2] at this
  have le (u v : S.G → Module.End Φᵐᵒᵖ H.M) : Rk (⨆ f ∈ g, (u f).range) (⨆ f ∈ g, (v f).range) ≤ Rk (⨆ f ∈ g, (u f - v f).range) ⊥ := by
    refine le_trans (Rk.mono_left ?_) ((Rk.sup_self ..).trans_le (Rk.anti_right bot_le))
    simp only [← iSup_sup_eq]; exact iSup₂_mono fun f _ => by simpa using LinearMap.range_add_le (u f - v f) (v f)
  exact same ▸ ⟨(le ..).trans (by simpa only [← neg_sub (u _), LinearMap.range_neg] using this), (le ..).trans this⟩

theorem exists_layers {n : ℕ} {E : ℕ → Set S.G} (onto : ∀ {A : Finset X.F}, ↑A ⊆ range j → ∀ (z : B.Mix A) (J : Site ↪ Site), Rk ⊤ (H.mix (J.trans even) z).range = 0)
    (cover : H.Covers K (range j) R L 1) (z : 0 ≤ ε) (l : ε ≤ 1 / 4) (c : IsConvex D) (hE : ∀ i, (E i).Finite ∧ E i ⊆ 𝒦)
    (cert : ∀ δ > 0, ∃ g : ℕ → Set S.G, (∀ i, (g i).Finite ∧ g i ⊆ 𝒦) ∧ 1 ∈ g 0 ∧ C.Is δ (g n) ∧ (∀ i < n, C.Clears δ D (g i)) ∧
      ∀ U ∈ X.systems R, C.Certifies K (range j) U ε δ n g E) {r : ℝ≥0∞} (p : 0 < r) :
    ∃ g : ℕ → Finset S.E, 1 ∈ g 0 ∧ (∀ i, (g i : Set S.E) ⊆ insert 1 (S.poly D)) ∧ letI Y (i) := ⨆ f ∈ g i, (H.val (move J₂ f)).range
      Rk (Y n) ⊥ ≤ r ∧ ∑ i ∈ .range n, Rk (H.row J₁ (E i) (Y i)) (⨆ k ∈ Finset.Ioc i n, Y k) ≤ 2 * .ofReal (ε * L) + r := by
  classical
  obtain ⟨θ, θ0, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * n + ∑ i ∈ .range n, ((E i).ncard * 2 + (Finset.Ioc i n).card : ℝ≥0∞) + 1)
    (by simp [ENNReal.mul_eq_top]) p.ne'
  obtain ⟨⟨δ, δ0, small⟩, ζ, ζ0, clear⟩ := And.intro (H.exists_row_le core (NNReal.coe_pos.2 θ0)) (H.exists_cleared core c (NNReal.coe_pos.2 θ0) J₂)
  simp only [ENNReal.ofReal_coe_nnreal] at small clear
  replace small ⦃N⦄ (J f s) (h : C.Is (min δ ζ) N) := small J f s (C.mono (min_le_left ..) le_rfl h)
  obtain ⟨g, hg, one, last, clears, cert⟩ := cert _ (lt_min δ0 ζ0)
  replace last := small J₂ (hg n).1 (hg n).2 last
  have this (i) : ∃ p : Finset S.E, (1 ∈ g i → 1 ∈ p) ∧ (p : Set S.E) ⊆ insert 1 (S.poly D) ∧ letI Y := ⨆ f ∈ p, (H.val (move J₂ f)).range
      Rk Y (H.row J₂ (g i) ⊤) ≤ (if i < n then θ else 0) ∧ (i ≤ n → Rk (H.row J₂ (g i) ⊤) Y ≤ θ) := by
    obtain ⟨p, a, b, c⟩ : ∃ p : Finset S.E, (p : Set S.E) ⊆ S.poly D ∧ letI Y := ⨆ f ∈ p, (H.val (move J₂ f)).range
        Rk Y (H.row J₂ (g i) ⊤) ≤ (if i < n then θ else 0) ∧ (i ≤ n → Rk (H.row J₂ (g i) ⊤) Y ≤ θ) := by
      split_ifs with l
      · obtain ⟨σ, τ, p, a, b, c, e⟩ := clears i l
        obtain ⟨p, maps, a, b⟩ := clear (hg i).2 ⟨σ, τ, p, a, b, c, e.mono (min_le_right ..)⟩
        refine ⟨((hg i).1.image p).toFinset, ?_⟩
        simp only [Finite.coe_toFinset, Finite.mem_toFinset, iSup_image]; exact ⟨maps.image_subset, a, fun _ => b⟩
      · exact ⟨∅, by simp, by simp, fun k => (Rk.anti_right bot_le).trans ((show i = n by omega) ▸ last)⟩
    by_cases m : 1 ∈ g i
    · refine ⟨insert 1 p, by simp, by simpa only [Finset.coe_insert] using insert_subset_insert a, ?_⟩
      simp only [Finset.iSup_insert]
      exact ⟨(Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (Rk.eq_zero (le_iSup₂_of_le 1 m (by rw [at', hom_move, map_one, Submodule.map_top]))).le b),
        fun l => (Rk.anti_right le_sup_right).trans (c l)⟩
    · exact ⟨p, (absurd · m), a.trans (subset_insert ..), b, c⟩
  choose p first poly down up using this
  obtain ⟨η, η0, less⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := ∑ i ∈ .range n, ((g i).ncard : ℝ≥0∞)) (b := θ) (by simp) (mod_cast θ0.ne')
  obtain ⟨A, w, Y, sub, -, -, -, near, sum⟩ := H.exists_frame core cover z l (NNReal.coe_pos.2 η0) small hg hE cert even
  replace near := (Rk.triangle ..).trans (add_le_of_nonpos_of_le (onto sub w (odd.trans odd)).le (near.trans_eq ENNReal.ofReal_coe_nnreal))
  refine ⟨p, first 0 one, poly, (Rk.triangle ..).trans (add_le_of_nonpos_of_le ((down n).trans (by simp)) (last.trans ((le_mul_of_one_le_right' le_add_self).trans tiny.le))),
    (Finset.sum_le_sum fun i m => ?_).trans (Finset.sum_add_distrib.trans_le ((add_le_add sum (Finset.mul_sum _
      (fun i => ((E i).ncard * 2 + (Finset.Ioc i n).card : ℝ≥0∞)) θ).ge).trans (by grw [← tiny]; exact le_iff_exists_add.2 ⟨θ, by ring⟩)))⟩
  have a := (H.Rk_row_row (J := J₁) (hE i).1 ..).trans (mul_le_mul_right ((Rk.triangle ..).trans (add_le_add ((down i).trans_eq (congrArg _ (ite_eq_left (Finset.mem_range.1 m))))
    ((H.Rk_row_row (J := J₂) (hg i).1 ..).trans ((mul_le_mul' (Finset.single_le_sum (f := fun i => ((g i).ncard : ℝ≥0∞)) (by simp) m) near).trans
      ((mul_comm ..).trans_le less.le))))) _)
  have b : Rk (H.row J₂ (⋃ k ∈ Ioc i n, g k) Y) (⨆ k ∈ Finset.Ioc i n, ⨆ f ∈ p k, (H.val (move J₂ f)).range) ≤ (Finset.Ioc i n).card • θ :=
    le_trans (Rk.mono_left (iSup₂_le fun f m => let ⟨k, a, b⟩ := mem_iUnion₂.1 m
      Finset.le_sup_of_le (Finset.mem_Ioc.2 a) (le_iSup₂_of_le f b (Submodule.map_mono le_top))))
      ((Rk.finsetSup_le _ (fun k => H.row J₂ (g k) ⊤) _).trans (Finset.sum_le_card_nsmul _ _ (θ : ℝ≥0∞) fun k m =>
        (Rk.anti_right (le_iSup₂_of_le k m le_rfl)).trans (up k (Finset.mem_Ioc.1 m).2)))
  exact (Rk.triangle ..).trans ((add_le_add a ((Rk.triangle ..).trans (add_le_add le_rfl b))).trans_eq (by simp only [nsmul_eq_mul]; ring))

theorem exists_letters (p : 0 < ε) : ∃ η > 0, ∀ (s : Finset (Letter (X.self.embed '' F₀))), ∑ a ∈ s, ‖a.sum‖ ≤ η → ∀ (n : ℕ) (g : ℕ → Finset S.E) (h : ℕ → X.F →ₒ X.F),
    (∀ i, (g i : Set S.E) ⊆ S.polys) → (∀ i, MapsTo (h i) F₀ (range j)) → letI Y (i) := ⨆ f ∈ g i, (H.val (move J₂ f)).range
    ∑ i ∈ .range n, Rk (⨆ a ∈ s, (Y i).map (∑ l, H.y (raise (move J₁ (twice (h i) (a.a l)))) * H.x (move J₁ (a.τ l)))) (⨆ k ∈ Finset.Ioc i n, Y k) ≤
      ∑ i ∈ .range n, Rk (H.row J₁ ((fun a => S.x a - S.y (h i a)) '' (X.self.embed ⁻¹' ⋃ a ∈ s, range a.a)) (Y i)) (⨆ k ∈ Finset.Ioc i n, Y k) + .ofReal ε := by
  obtain ⟨η, z, small⟩ := H.modulus p
  refine ⟨η, z, fun s sum n g h poly maps => ?_⟩
  have ta (a : Letter (X.self.embed '' F₀)) (l) : IsTight (move J₁ (a.a l)) := let ⟨b, m, e⟩ := a.mem l; e ▸ hom_move X.self.embed J₁ b ▸ core.move (core.subset (.inl m)) J₁
  have tτ (a : Letter (X.self.embed '' F₀)) (l) : IsTight (move J₁ (a.τ l)) := .move (.of_mem (a.deg.imp fun _ h => ⟨h.1, h.2 l⟩)) _
  have value (a : Letter (X.self.embed '' F₀)) : twice S.x (moveHom J₁ a.sum) ∈ S.polys ∧
      H.val (twice S.x (moveHom J₁ a.sum)) = ∑ l, H.x (move J₁ (a.a l)) * H.x (move J₁ (a.τ l)) := by
    simp only [map_sum, map_mul (moveHom J₁), ← H.acts.mul (ta a _) (tτ a _), ← H.val_x ((ta a _).mul (tτ a _))]
    exact ⟨sum_mem fun l _ => x_mem ((ta a l).mul (tτ a l)), H.val_eq (by rw [prod_mk_sum]; exact sum_mem fun l _ => H.mem_graph (x_mem ((ta a l).mul (tτ a l))))⟩
  obtain ⟨w, dvd, nw⟩ := exists_dvd_all s (moveHom J₁ ·.sum)
  replace small := small (image_subset_iff.2 (image_subset_iff.2 fun a _ => (value a).1))
    ((Exact.left C (s.finite_toSet.image _) (forall_mem_image.2 dvd)).mono (nw.trans (by simpa only [norm_hom])))
  simp only [iSup_image, (value _).2, Finset.mem_coe] at small
  set R := ⨆ a ∈ s, (∑ l, H.x (move J₁ (a.a l)) * H.x (move J₁ (a.τ l))).range
  let Y (i) := ⨆ f ∈ g i, (H.val (move J₂ f)).range
  have keep {a : 𝔽} (t : IsTight (move J₁ a)) (i) : Y i ≤ (Y i).comap (H.x (move J₁ a)) := iSup₂_le fun f m _ ⟨v, e⟩ => Submodule.mem_iSup_of_mem f
    (Submodule.mem_iSup_of_mem m ⟨_, (LinearMap.congr_fun (H.commute_x (move_mem (poly i m) J₂) t (move_apart (by simp) ..)) v).trans (congrArg (H.x (move J₁ a)) e)⟩)
  have anti : Antitone fun i => R ⊓ ⨆ k ∈ Finset.Icc i n, Y k := fun _ _ l => inf_le_inf_left R (biSup_mono fun _ m => Finset.Icc_subset_Icc_left l m)
  refine (Finset.sum_le_sum fun i m => le_trans (Rk.mono ?_ (sup_le le_rfl (inf_le_right.trans (by rw [Finset.Icc_add_one_left_eq_Ioc])))) (Rk.sup_sup ..)).trans
    (Finset.sum_add_distrib.trans_le (add_le_add le_rfl ((Rk.sum_chain anti n).trans_le ((Rk.mono inf_le_left bot_le).trans small))))
  refine iSup₂_le fun a k => Submodule.map_le_iff_le_comap.2 fun v (y : v ∈ Y i) => ?_
  rw [Submodule.mem_comap, ← sub_sub_cancel (∑ l, H.x (move J₁ (a.a l)) * H.x (move J₁ (a.τ l))) (∑ l, H.y _ * _), LinearMap.sub_apply]
  refine sub_mem (Submodule.mem_sup_right ⟨Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem k ⟨v, rfl⟩), Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
    (Finset.left_mem_Icc.2 (Finset.mem_range.1 m).le) ?_)⟩) (Submodule.mem_sup_left ?_)
  · rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun l _ => keep (ta a l) i (keep (tτ a l) i y)
  rw [← Finset.sum_sub_distrib, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨b, m, e⟩ := a.mem l
  refine Submodule.mem_iSup_of_mem (S.x b - S.y (h i b)) (Submodule.mem_iSup_of_mem ⟨b, mem_iUnion₂.2 ⟨a, k, l, e.symm⟩, rfl⟩ ⟨_, keep (tτ a l) i y, ?_⟩)
  rw [H.at_sub core (subset_span ⟨b, core.subset (.inl m), rfl⟩) (core.y_mem (maps i m)), H.at_x core (core.subset (.inl m)), at', ← hom_move S.y, S.embed_y,
    H.val_y (core.move (maps i m) _), ← e, ← hom_move X.self.embed, show twice (h i) (X.self.embed b) = X.self.embed (h i b) from twice_mk (h i) fun _ => b, ← hom_move X.self.embed]
  rfl

end Square.Slight.Action

namespace Seed

variable (Z : B.Seed)

theorem Shows.poly {Z : B.Seed} {H : C.Action} {W π} (sh : Z.Shows H W π) (c : IsConvex D) {f} (m : f ∈ S.poly D) (J) : Z.Lifts π (raise (move J f)) (H.val (move J f)) := by
  obtain ⟨γ, e⟩ := exists_move_eq J f
  rw [e]
  refine AddSubmonoid.closure_induction (motive := fun f _ => Z.Lifts π (raise f) (H.val f)) (forall_mem_image2.2 fun a i b k => ?_) (by simp [Lifts.zero])
    (fun _ _ m n a b => by rw [map_add, H.val_add (poly_le c m) (poly_le c n)]; exact a.add b) (Pairing.copy_mem_poly (S := Z.pairing S) γ m)
  rw [H.val_term (.of_mem ⟨D, c, i⟩) (.of_mem ⟨D, c, k⟩), map_mul, S.raise_y]; exact (sh.x ⟨D, c, i⟩).mul (sh.y _)

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.exists_return {F : Type} [OpField F] {A G : Set F} {T : Set Site} (a : A.Finite) (g : G.Countable) (c : T.Countable) (sub : T ⊆ range odd) :
    ∃ γ : 𝔖, (∀ t ∈ T, γ t = t) ∧ (∀ x ∈ A, γ • ev (move J₁ x) = ev x) ∧ ∀ f ∈ G, Lies (range odd \ T) (γ • ev (move J₂ f)) := by
  obtain ⟨⟨θ, e⟩, U, count, lies⟩ := And.intro (exists_move_on J₁ a.countable) (exists_lies_all a.countable)
  obtain ⟨J, avoid⟩ := exists_avoid (c.preimage odd.injective)
  have := g.to_subtype
  obtain ⟨γ, fix, moved⟩ := Free.exists_into (c.union (((count.image J₁).image even).image (TestsBoundedBy.spare θ⁻¹)))
    (lies_pi.2 fun f : G => (lies_move even (lies_move J₂ (Nominal.lies f.1))).image (TestsBoundedBy.spare θ⁻¹)) (J.trans odd)
  refine ⟨γ * TestsBoundedBy.spare θ⁻¹, fun t m => ?_, fun x m => ?_, fun f m => (mul_smul γ _ (ev (move J₂ f))).symm ▸ (moved.apply ⟨f, m⟩).mono (union_subset ?_ ?_)⟩
  · obtain ⟨t, rfl⟩ := sub m
    rw [Equiv.Perm.mul_apply, TestsBoundedBy.spare_odd, fix _ (.inl m)]
  · exact (mul_smul ..).trans ((((lies_move even (lies_move J₁ (lies x m))).image _).fixed (fix · <| .inr ·)).trans
      ((spare_smul ..).1.trans (by rw [e x m, inv_smul_smul])))
  · rintro _ ⟨m | m, _, ⟨_, ⟨t, -, rfl⟩, rfl⟩, rfl⟩
    exacts [absurd (sub m) (by simp [-map_inv]), absurd m (by simp [-map_inv, -mem_image_equiv])]
  · exact range_subset_iff.2 fun t => ⟨⟨_, rfl⟩, avoid ⟨t, rfl⟩⟩

open Classical in
theorem Shows.exists_moved {Z : B.Seed} {H : C.Action} {T : (Z.pairing S).Contacts} {t π A} (J : T.Point t) (sh : Z.Shows H ((Z.pairing S).ideal J.N) π) (c : IsConvex D)
    (z : 0 ≤ t) (s : Finset (Letter (X := X) A)) (g : ℕ → Finset S.E) (h : ℕ → 𝔽 →ₒ 𝔽) (poly : ∀ i, (g i : Set S.E) ⊆ S.poly D) (n : ℕ) :
    ∃ γ : 𝔖, (∀ i, ∀ f ∈ g i, Lies (range odd \ J.T) (γ • ev (move J₂ f))) ∧
      letI Y (i) := ⨆ f ∈ g i, (H.val (move J₂ f)).range; letI p (i) := (g i).image fun f => γ • ev (move J₂ f)
      Rk ((Z.pairing S).ideal (p n)) ((Z.pairing S).ideal J.N) ≤ Rk (Y n) ⊥ ∧ ∀ i ∈ Finset.range n,
        Rk (⨆ a ∈ s, ⨆ f ∈ p i, ((Z.pairing S).gen (t • X.first)).map ((Z.pairing S).act ((Z.pairing S).error (h i) a * f))) ((Z.pairing S).ideal (J.N ∪ ⋃ k ∈ Ioc i n, p k)) ≤
          Rk (⨆ a ∈ s, (Y i).map (∑ l, H.y (raise (move J₁ (h i (a.a l)))) * H.x (move J₁ (a.τ l)))) (⨆ k ∈ Finset.Ioc i n, Y k) := by
  let e (i) (a : Letter A) : S.E := ∑ l, twice S.y (h i (a.a l)) * twice S.x (a.τ l)
  have fin := (Finset.range n).finite_toSet.image2 e s.finite_toSet
  have count := countable_iUnion (g · |>.countable_toSet)
  obtain ⟨γ, fix, back, lies⟩ := exists_return fin count J.countable J.subset
  obtain ⟨θ, off, conj⟩ := Z.exists_conj S γ ((count.image (ev <| move J₂ ·)).union (fin.countable.image2 count fun x f => ev (move J₁ x * move J₂ f))) J.countable fix
  have keep (s) : twice S.y s • (Z.pairing S).all ≤ (Z.pairing S).all := Submodule.map_le_iff_le_comap.2 ((Z.isFree S).y_ring s)
  have lift {i f} (m : f ∈ g i) := sh.poly c (poly i m) J₂
  have main {U V U' V'} (a : U ≤ (Z.pairing S).all) (b : V ≤ (Z.pairing S).all) (l : U' ≤ twice S.y θ • U) (k : twice S.y θ • V ≤ V') :
      Rk U' ((Z.pairing S).ideal J.N ⊔ V') ≤ Rk (U.map π) (V.map π) := le_trans (Rk.mono l ((Submodule.map_sup ..).trans_le (sup_le (le_sup_of_le_right k)
    (le_sup_of_le_left (J.map_le (Z.isFree S) ((Z.isFree S).y_ring θ) ((twice S.y).lies_iff.2 off)))))) ((Rk.map_le ..).trans (sh.le_Rk a b))
  refine ⟨γ, fun i f m => lies f (mem_iUnion_of_mem i m), ?_, fun i m => ?_⟩
  · rw [← sup_bot_eq ((Z.pairing S).ideal J.N)]
    refine (main (U := ⨆ f ∈ g n, _) (iSup₂_le fun _ m => (lift m).le le_rfl) bot_le ?_ (Submodule.map_bot _).le).trans (Rk.mono ?_ bot_le)
    · simp only [Pairing.ideal, Finset.coe_image, iSup_image, Submodule.smul_iSup', inner_raise]
      exact iSup₂_mono fun f m => (conj _ (.inl ⟨f, mem_iUnion_of_mem n m, rfl⟩) _ keep).le
    · simp only [Submodule.map_iSup]; exact iSup₂_mono fun f m => ((lift m).map le_rfl).trans_le LinearMap.map_le_range
  have error (a : Letter A) : Z.Lifts π (raise (move J₁ (e i a))) (∑ l, H.y (raise (move J₁ (h i (a.a l)))) * H.x (move J₁ (a.τ l))) := by
    rw [show move J₁ (e i a) = _ from map_sum (moveHom J₁) .., map_sum]
    refine .sum fun l _ => ?_
    simpa only [← S.raise_y, hom_move (twice S.x), hom_move (twice S.y), map_mul] using!
      (sh.y (raise (move J₁ (h i (a.a l))))).mul (sh.x (a.deg.imp fun _ h => ⟨h.1, move_mem_sections J₁ (h.2 l)⟩))
  have all := gen_le_all (S := Z.pairing S) (convex_first X z)
  rw [Pairing.ideal_union]
  refine (main (U := ⨆ a ∈ s, ⨆ f ∈ g i, _) (V := ⨆ k ∈ Finset.Ioc i n, ⨆ f ∈ g k, _) (iSup₂_le fun a _ => iSup₂_le fun _ m => ((error a).mul (lift m)).le all)
    (iSup₂_le fun _ _ => iSup₂_le fun _ m => (lift m).le le_rfl) ?_ ?_).trans ((Rk.triangle ..).trans (add_le_of_le_of_nonpos (Rk.mono_left ?_) (le_of_eq ?_)))
  · simp only [Finset.iSup_finset_image, Submodule.smul_iSup', Prod.fst_mul, ← map_mul raise, inner_raise]
    exact iSup₂_mono fun a k => iSup₂_mono fun f l => le_of_eq_of_le (by rw [map_mul, smul_mul', back _ (mem_image2_of_mem m k)]; rfl)
      (conj _ (.inr (mem_image2_of_mem (mem_image2_of_mem m k) (mem_iUnion_of_mem i l))) _ ((Z.isFree S).y_mem · _)).le
  · simp only [Submodule.smul_iSup', inner_raise]
    exact iSup₂_le fun k l => iSup₂_le fun f m => (conj _ (.inl ⟨f, mem_iUnion_of_mem k m, rfl⟩) _ keep).ge.trans
      (Pairing.le_image (S := Z.pairing S) (mem_iUnion₂.2 ⟨k, Finset.mem_Ioc.1 l, Finset.mem_image_of_mem _ m⟩))
  · simp only [Submodule.map_iSup]
    exact iSup₂_mono fun a _ => iSup₂_mono fun f m => (((error a).mul (lift m)).map all).trans_le (LinearMap.map_le_range.trans (LinearMap.range_comp ..).le)
  · simp only [Rk.iSup_eq_zero, Submodule.map_iSup]
    exact fun k l f m => le_zero_iff.1 (le_trans (Rk.mono (Submodule.map_top _).ge (le_iSup₂_of_le k l (le_iSup₂_of_le f m ((lift m).map le_rfl).ge)))
      ((Rk.map_le ..).trans sh.dense.le))

theorem hasLayers (core : S.IsCore j F₀) (fix : ∀ h ∈ β, ∃ φ : X.F →ₒ X.F, EqOn h φ F₀ ∧ ∀ c, φ (emb B.L X.F c) = emb B.L X.F c) (maps : ∀ h ∈ β, MapsTo h F₀ (range j))
    (cert : C.HasCertificates K (range j) F₀ β) (T : (Z.pairing S).Contacts) (same : T.Slight = C.Exact) : T.HasLayers (X.self.embed '' F₀) (twice '' β) := by
  classical
  choose φ agree fix using fun h : β => fix h h.2
  have fine : C.HasCertificates K (range j) F₀ (range φ) := cert.imp fun _ => .imp_right <| .imp_right fun k ν a ε b => (k ν a ε b).imp fun _ => .imp_right fun k s sub f =>
    let ⟨n, h, k⟩ := k s sub f
    ⟨n, fun i => ⟨_, h i, rfl⟩, by simpa only [fun i => image_congr fun a (m : a ∈ s) => congrArg (S.x a - S.y ·) (agree (h i) (sub m))] using k⟩
  intro t t0 ε ε0
  have third : 0 < ε / 4 := by positivity
  have ⟨R, cR, R0, layers⟩ := cert
  obtain ⟨ν, ν0, L, cover⟩ := exists_covers (C := C) core Z t0.le cR R0 one_pos
  obtain ⟨e, e0, quarter, loss⟩ := ((eventually_le_nhds (by simp : (0 : ℝ) < 1 / 4)).and (((continuous_mul_const L).tendsto' 0 0 (zero_mul L)).eventually_le_const third)).exists_gt
  obtain ⟨D, c, layers⟩ := layers ν ν0 e e0
  have cD : IsConvex (D ⊔ 0) := Divisors.sup_mem c convex_zero
  refine ⟨_, cD, fun J => ?_⟩
  obtain ⟨H, π, sh⟩ := exists_shows C same J
  obtain ⟨η, η0, letters⟩ := H.exists_letters core third
  refine ⟨η, η0, fun s small => ?_⟩
  have sub : (X.self.embed ⁻¹' ⋃ a ∈ s, range a.a) ⊆ F₀ := fun x m => let ⟨a, _, l, e⟩ := mem_iUnion₂.1 m; X.self.embed.injective.mem_set_image.1 (e ▸ a.mem l)
  have fin := (s.finite_toSet.biUnion fun a _ => finite_range a.a).preimage X.self.embed.injective.injOn
  obtain ⟨n, h, layers⟩ := layers _ sub fin
  obtain ⟨g, one, poly, last, sum⟩ := H.exists_layers core (H.onto core (forall_mem_range.2 fix) (forall_mem_range.2 fun h => (maps h h.2).congr (agree h)) fine
    fun _ c z _ p =>
    let ⟨ν, z, L, h⟩ := exists_covers (C := C) core Z t0.le c z p; ⟨ν, z, L, h sh J.spans⟩) (cover sh J.spans) e0.le quarter c (fun i => ⟨fin.image _, by
      rintro _ ⟨a, m, rfl⟩; exact sub_mem (subset_span ⟨a, core.subset (.inl (sub m)), rfl⟩) (core.y_mem (maps _ (h i).2 (sub m)))⟩) layers (ENNReal.ofReal_pos.2 third)
  replace poly (i) : (g i : Set S.E) ⊆ S.poly (D ⊔ 0) := (poly i).trans (insert_subset (AddSubmonoid.subset_closure
    ⟨1, one_mem_secs_of_nonneg le_sup_right, 1, one_mem_secs_of_nonneg le_sup_right, by simp⟩) (Pairing.poly_mono (S := Z.pairing S) le_sup_left le_sup_left))
  replace sum := (letters s small n g (h ·) (fun i => (poly i).trans (poly_le cD)) fun i => maps _ (h i).2).trans (add_le_add sum le_rfl)
  obtain ⟨γ, lies, a, b⟩ := sh.exists_moved J cD t0.le s g (twice <| h ·) poly n
  have deg (i) : ((g i).image fun f => γ • ev (move J₂ f) : Set S.E) ⊆ (Z.pairing S).poly (D ⊔ 0) (D ⊔ 0) := by
    rw [Finset.coe_image]
    refine image_subset_iff.2 fun f m => Pairing.copy_mem_poly (S := Z.pairing S) γ ?_
    obtain ⟨θ, e⟩ := exists_move_eq (Function.Embedding.trans J₂ even) f
    exact mem_of_eq_of_mem ((move_move' ..).trans e) (Pairing.copy_mem_poly (S := Z.pairing S) θ (poly i m))
  refine ⟨n, fun i => (g i).image fun f => γ • ev (move J₂ f), fun i => ⟨_, _, (h i).2, rfl⟩, Finset.mem_image.2 ⟨1, one, ?_⟩, fun i _ => deg i,
    fun i => Finset.forall_mem_image.2 (lies i), ⟨iSup₂_le fun _ m => Submodule.map_le_iff_le_comap.2 ((Z.isFree S).poly_mem cD (deg n m)),
      a.trans (last.trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩, (Finset.sum_le_sum b).trans (sum.trans ?_)⟩
  · rw [show move J₂ (1 : S.E) = 1 from map_one (moveHom J₂), map_one, smul_one]
  · grw [loss, two_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] <;> linarith

end Seed

end FormsAsCovers.Summit.Diagonal.Fibration

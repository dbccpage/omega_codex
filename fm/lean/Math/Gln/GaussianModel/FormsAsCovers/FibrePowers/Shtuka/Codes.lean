import Gln.GaussianModel.AllRanks.Growth.Tame

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Growth Filter Topology Real Finset
open Grand.𝔸 (divisible)

variable {K : Lin} [Tensor K] {I I' α : Type} [Fintype I] [Fintype I'] {S S' : Set Site} {ν ν' η ρ R e θ : ℝ}

theorem exists_perm_join (c : S.Countable) (F : Factors I S) (F' : Factors I' S) (e : I ≃ I') :
    ∃ g, ∀ Y : I' → K.Sub Unit, (∀ i, On S (Y i)) → perm g (F.join (Y <| e ·)) = F'.join Y := by
  have := c.to_subtype
  have inj {I : Type} (F : Factors I S) : Function.Injective fun p : I × S => F.g p.1 p.2 := fun ⟨i, s⟩ ⟨j, t⟩ h => by
    obtain rfl := F.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, ⟨s, s.2, h⟩, t, t.2, rfl⟩)
    simpa [Subtype.ext_iff] using h
  obtain ⟨g, h⟩ := Site.exists_extend (Set.countable_range fun p : I × S => F.g p.1 p.2)
    (f := Function.extend (fun p : I × S => F.g p.1 p.2) (fun p => F'.g (e p.1) p.2) id) <| by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [(inj F).extend_apply, (inj F).extend_apply] at h
      rw [show p = q by simpa [Prod.ext_iff] using inj F' (a₁ := (e p.1, p.2)) (a₂ := (e q.1, q.2)) h]
  refine ⟨g, fun Y o => ?_⟩
  rw [Factors.join, Factors.join, Hom.map_finsetSup, ← univ_map_equiv_to_embedding e, sup_map]
  refine sup_congr rfl fun i _ => ?_
  have ⟨_, sub, _, fix⟩ := o (e i)
  have := fix ((F'.g (e i))⁻¹ * (g * F.g i)) fun s m => by
    simp [(h _ ⟨(i, ⟨s, sub m⟩), rfl⟩).trans ((inj F).extend_apply _ _ (i, ⟨s, sub m⟩))]
  simpa [perm_mul] using congr(perm (F'.g (e i)) $this)

def nest (G : Factors I' S') (F : Factors I S) (sub : ∀ i, F.g i '' S ⊆ S') : Factors (I' × I) S := ⟨fun p => G.g p.1 * F.g p.2, fun p q ne => by
  simp only [Equiv.Perm.coe_mul, Set.image_comp]
  by_cases h : p.1 = q.1
  · rw [h, Set.disjoint_image_iff (Equiv.injective _)]; exact F.disjoint fun e => ne (Prod.ext h e)
  · exact (G.disjoint h).mono (Set.image_mono (sub _)) (Set.image_mono (sub _))⟩

theorem join_nest (G : Factors I' S') (F : Factors I S) (sub) (Y : I' × I → K.Sub Unit) : (nest G F sub).join Y = G.join fun b => F.join fun i => Y (b, i) := by
  simp only [Factors.join, nest, Hom.map_finsetSup, ← univ_product_univ, sup_product_left, perm_mul]

variable [Complete K]

theorem corank_nonneg (X : K.Sub Unit) : 0 ≤ 1 - rk X := Count.excess_top_eq_one_sub_rk X ▸ exc_nonneg ..

theorem exists_code (F : Factors I S) {A : α → I → K.Sub Unit} {Z : I → K.Sub Unit} (a : ∀ x i, On S (A x i)) (z : ∀ i, On S (Z i)) (R1 : 1 ≤ R) (big : 1 ≤ R * ρ)
    (ν0 : 0 ≤ ν) (η0 : 0 ≤ η) (η1 : η ≤ 1) (rank : ∀ x i, 1 - rk (A x i) ≤ ρ) (co : ∀ i, 1 - rk (Z i) ≤ ν * ρ) (sh : ∀ x i, exc (Z i) (A x i) ≤ η * ρ) (t : ℕ) :
    ∃ C : K.Sub Unit, 1 - rk C ≤ ((ν + 1) * ρ) ^ Fintype.card I * R ^ t ∧ ∀ x, exc C (F.join (A x)) ≤ (2 * ρ) ^ Fintype.card I * η ^ t := by
  have ρ0 : 0 ≤ ρ := by nlinarith
  suffices ∀ s : Finset I, ∃ C : ℕ → K.Sub Unit, C 0 = ⊤ ∧ Antitone C ∧ ∀ t, On (⋃ i ∈ s, F.g i '' S) (C t) ∧ 1 - rk (C t) ≤ ((ν + 1) * ρ) ^ #s * R ^ t ∧
      ∀ x, exc (C t) (s.sup fun i => perm (F.g i) (A x i)) ≤ (2 * ρ) ^ #s * η ^ t from let ⟨_, _, _, h⟩ := this univ; ⟨_, (h t).2⟩
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun t => if t = 0 then ⊤ else ⊥, rfl, antitone_nat_of_succ_le (by simp), fun t => by
      obtain _ | t := t <;> simp only [↓reduceIte, Nat.add_one_ne_zero, sup_empty, card_empty, pow_zero, one_mul, excess_self₃, Count.excess_top_eq_one_sub_rk, rk_bot, sub_zero]
      exacts [⟨Class.top _, sub_le_self _ (rk_nonneg _), fun _ => le_rfl⟩, ⟨Class.bot _, one_le_pow₀ R1, fun _ => pow_nonneg η0 _⟩]⟩
  | cons i s n ih =>
    obtain ⟨C, top, anti, h⟩ := ih
    have off {X : K.Sub Unit} (o : On S X) : On (⋃ i ∈ s, F.g i '' S)ᶜ (perm (F.g i) X) :=
      On.mono (On.image o _) <| by rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_iUnion₂_left]; exact fun j m => F.disjoint (ne_of_mem_of_not_mem m n)
    have sub : ⋃ j ∈ s, F.g j '' S ⊆ ⋃ j ∈ cons i s n, F.g j '' S := Set.biUnion_subset_biUnion_left (subset_cons n)
    refine ⟨fun t => C t ⊔ C (t - 1) ⊓ perm (F.g i) (Z i), by simp [top], fun _ _ l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by omega))), fun t =>
      ⟨(On _).sup (On.mono (h _).1 sub) ((On _).inf (On.mono (h _).1 sub) (On.mono (On.image (z i) _) (Set.subset_iUnion₂_of_subset i (mem_cons_self ..) le_rfl))), ?_, fun x => ?_⟩⟩
    · obtain _ | t := t
      · simp [top]; positivity
      have r t : rk (C t ⊓ perm (F.g i) (Z i)) = rk (C t) * rk (Z i) := by simpa using Indep.rk_inf ⟨_, (h t).1, off (z i)⟩
      have := rk_sup_add_inf (C (t + 1)) (C t ⊓ perm (F.g i) (Z i))
      rw [← inf_assoc, inf_eq_left.2 (anti t.le_succ), r, r] at this
      simp only [card_cons, Nat.add_sub_cancel]
      linear_combination -this + mul_le_mul (h (t + 1)).2.1 (co i) (corank_nonneg _) (by positivity) + (h t).2.1 + ((ν + 1) * ρ) ^ #s * R ^ t * big +
        mul_nonneg (corank_nonneg (C t)) (corank_nonneg (Z i))
    have o : On (⋃ i ∈ s, F.g i '' S) (s.sup fun i => perm (F.g i) (A x i)) := (On _).finsetSup fun j m => On.mono (On.image (a x j) _) (Set.subset_iUnion₂_of_subset j m le_rfl)
    dsimp only
    grw [sup_cons, excess_sup_le₂, sup_comm (perm _ _), ← inf_top_eq (C t), excess_inf_sup_of_on_compl₂ (h _).1 o (by simp) (off (a x i)), excess_inf_sup_of_on_compl₂ (h _).1 o (off (z i)) (off (a x i))]
    simp only [Emb.excess_hom_eq, Count.excess_top_eq_one_sub_rk, Emb.rk_eq, card_cons]
    have : η ^ (t - 1) * η ≤ η ^ t := pow_succ η _ ▸ pow_le_pow_of_le_one η0 η1 (by omega)
    linear_combination mul_le_mul ((h t).2.2 x) (rank x i) (corank_nonneg _) (by positivity) + mul_le_mul ((h (t - 1)).2.2 x) (sh x i) (exc_nonneg ..) (by positivity) +
      (2 * ρ) ^ #s * ρ * this

variable (K α) in
structure Values where
  sites : Set Site
  countable : sites.Countable
  v : α → K.Sub Unit
  on (x) : On sites (v x)
  ψ : ℕ → SitedFieldEmbedding K K
  ψ_add (i j) (X : K.Sub Unit) : ψ j (ψ i X) = ψ (i + j) X
  base : α → ℕ
  ρ : ℝ
  pos : 0 < ρ
  le_one : ρ ≤ 1

namespace Values
variable (𝒱 : Values K α) {T T' : Set α} {a : ℕ}

def copies (a : ℕ) : Factors (Fin a) 𝒱.sites := (Factors.nonempty _ 𝒱.countable).some

def run (a : ℕ) (x : α) : K.Sub Unit := (𝒱.copies a).join fun i => 𝒱.ψ i (𝒱.v x)

def Related (T : Set α) (a : ℕ) (ν η : ℝ) : Prop := ∀ β, ∃ Z : K.Sub Unit, 1 - rk Z ≤ ν * 𝒱.ρ ^ a ∧ ∀ x ∈ T, 𝒱.base x = β → exc Z (𝒱.run a x) ≤ η * 𝒱.ρ ^ a

def Counted (T : Set α) (a : ℕ) (ν η : ℝ) : Prop := ∀ (Λ) (x : Fin Λ → α) (s : Finset (Fin Λ)) β, (∀ b ∈ s, x b ∈ T ∧ 𝒱.base (x b) = β) →
  1 - rk (s.inf fun b => 𝒱.run a (x b)) ≤ ν * 𝒱.ρ ^ a + #s * (η * 𝒱.ρ ^ a)

def Sparse (e θ : ℝ) (T : Set α) : Prop := ∃ C : ℕ, ∀ᶠ a : ℕ in divisible, 𝒱.Counted T a (C * exp (e * a)) θ

variable {𝒱}

theorem Related.counted (h : 𝒱.Related T a ν η) : 𝒱.Counted T a ν η := fun Λ x s β m => by
  obtain ⟨Z, co, sh⟩ := h β
  suffices exc Z (s.inf fun b => 𝒱.run a (x b)) ≤ #s * (η * 𝒱.ρ ^ a) by grw [← Count.excess_top_eq_one_sub_rk, excess_triangle₄ _ Z, Count.excess_top_eq_one_sub_rk, co, this]
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2 (le_top (a := Z))]
  | cons b s n ih =>
    rw [forall_mem_cons] at m
    grw [inf_cons, excess_inf_le₂, ih m.2, sh _ m.1.1 m.1.2, card_cons]; push_cast; linarith

theorem corank_split {β : Type} (s : Finset β) (p : β → Prop) [DecidablePred p] (X : β → K.Sub Unit) :
    1 - rk (s.inf X) ≤ 1 - rk ({b ∈ s | p b}.inf X) + (1 - rk ({b ∈ s | ¬p b}.inf X)) := by
  classical
  simpa only [Count.excess_top_eq_one_sub_rk, ← inf_union, filter_union_filter_not_eq] using excess_inf_le₂ ⊤ ({b ∈ s | p b}.inf X) ({b ∈ s | ¬p b}.inf X)

theorem Sparse.mono (h : 𝒱.Sparse e θ T) (l : T' ⊆ T) : 𝒱.Sparse e θ T' := h.imp fun _ h => h.mono fun _ h Λ x s β m => h Λ x s β fun b k => (m b k).imp_left (l ·)

theorem Sparse.union : 𝒱.Sparse e θ T → 𝒱.Sparse e θ T' → 𝒱.Sparse e θ (T ∪ T') | ⟨C, h⟩, ⟨C', h'⟩ => ⟨C + C', (h.and h').mono fun a h Λ x s β m => by
  classical
  grw [corank_split s (x · ∈ T), h.1 Λ x _ β (by grind), h.2 Λ x _ β (by grind), ← s.card_filter_add_card_filter_not (x · ∈ T)]
  push_cast; linarith⟩

theorem sparse_empty : 𝒱.Sparse e θ ∅ := ⟨0, .of_forall fun _ _ _ s _ m => by simp [s.eq_empty_of_forall_notMem fun b k => (m b k).1]⟩

variable (𝒱) in
theorem exists_sparse {e' : ℝ} (z : 0 ≤ e') (lt : e' < e) (θ0 : 0 < θ) (θ1 : θ ≤ 1) : ∃ η > 0, ∀ᶠ a : ℕ in atTop, ∀ T, (∀ x ∈ T, 1 - rk (𝒱.run a x) ≤ 2 * 𝒱.ρ ^ a) →
    𝒱.Related T a (exp (e' * a)) η → 𝒱.Sparse e θ T := by
  have := 𝒱.pos
  obtain ⟨p, big, p0⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 lt)).eventually_gt_atTop (-log 𝒱.ρ)).and (eventually_gt_atTop 0)).exists
  refine ⟨θ / 4 ^ p, by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 big)).eventually_ge_atTop (p * log 4), eventually_gt_atTop 0] with a long a0 T rank rel
  replace long : (4 * exp (e' * a)) ^ p * (𝒱.ρ ^ a)⁻¹ ≤ exp (e * a * p) := by
    rw [← log_le_iff_le_exp (by positivity)]; simp (disch := positivity) only [log_mul, log_pow, log_inv, log_exp]; linarith
  refine ⟨1, p * a, by positivity, fun l ne ⟨t, eq⟩ => Related.counted fun β => ?_⟩
  obtain rfl := eq.trans (mul_right_comm ..)
  obtain ⟨Z, co, sh⟩ := rel β
  obtain ⟨S, c, on⟩ := exists_on Z
  obtain ⟨G⟩ := Factors.nonempty (Fin (p * t)) (c.union (Set.countable_iUnion fun i => 𝒱.countable.image ((𝒱.copies a).g i)))
  have sub i := (Set.subset_iUnion (fun i => (𝒱.copies a).g i '' 𝒱.sites) i).trans (Set.subset_union_right (s := S))
  obtain ⟨g, move⟩ := exists_perm_join (K := K) 𝒱.countable (nest G _ sub) (𝒱.copies _) finProdFinEquiv
  have two := le_mul_of_one_le_left (pow_pos this a).le one_le_two
  obtain ⟨C, co, sh⟩ := exists_code G (A := fun (x : {x // x ∈ T ∧ 𝒱.base x = β}) b => 𝒱.ψ (a * b) (𝒱.run a x)) (Z := fun b => 𝒱.ψ (a * b) Z) (ρ := 2 * 𝒱.ρ ^ a)
    (R := (𝒱.ρ ^ a)⁻¹) (ν := exp (e' * a)) (η := θ / 4 ^ p) (fun x _ => SitedFieldEmbedding.on _ ((On _).finsetSup (s := univ) fun (i : Fin a) _ => On.mono (On.image ((𝒱.ψ i.1).on (𝒱.on x)) _) (sub i)))
    (fun _ => SitedFieldEmbedding.on _ (On.inl on)) (one_le_inv_iff₀.2 ⟨by positivity, pow_le_one₀ this.le 𝒱.le_one⟩) ((one_le_inv_mul₀ (by positivity)).2 two) (by positivity) (by positivity)
    ((div_le_self θ0.le (one_le_pow₀ (by norm_num))).trans θ1) (fun x _ => by rw [Emb.rk_eq]; exact rank x x.2.1) (fun _ => by grw [Emb.rk_eq, co, ← two])
    (fun x _ => by grw [Emb.excess_hom_eq, sh x x.2.1 x.2.2, ← two]) t
  rw [Fintype.card_fin] at co sh
  refine ⟨perm g C, ?_, fun x m b => ?_⟩
  · rw [Emb.rk_eq]
    calc _ ≤ _ := co
      _ ≤ (4 * exp (e' * a) * 𝒱.ρ ^ a) ^ (p * t) * (𝒱.ρ ^ a)⁻¹ ^ t := by gcongr ?_ ^ _ * _; linear_combination 2 * 𝒱.ρ ^ a * one_le_exp (mul_nonneg z a.cast_nonneg)
      _ = ((4 * exp (e' * a)) ^ p * (𝒱.ρ ^ a)⁻¹) ^ t * 𝒱.ρ ^ (p * t * a) := by ring
      _ ≤ _ := by grw [long, ← exp_nat_mul]; push_cast; ring_nf; rfl
  · rw [run, ← move _ fun _ => SitedFieldEmbedding.on _ (𝒱.on x), Emb.excess_hom_eq, join_nest]
    refine le_trans (le_of_eq (by simp only [run, Factors.map_join, 𝒱.ψ_add, finProdFinEquiv_apply_val])) ((sh ⟨x, m, b⟩).trans ?_)
    calc _ = (4 ^ p * (θ / 4 ^ p)) ^ t * 𝒱.ρ ^ (p * t * a) := by rw [← mul_assoc, show (2 * 2 : ℝ) = 4 by norm_num]; ring
      _ ≤ _ := by grw [mul_div_cancel₀ _ (by positivity), pow_le_of_le_one θ0.le θ1 (by grind)]

theorem exists_ultrafilter {l : Filter α} (c : T.Countable) (h : ∀ G ∈ l, ¬𝒱.Sparse e θ (T ∩ G)) :
    ∃ (f : ℕ → α) (𝒰 : Ultrafilter ℕ), Tendsto f 𝒰 l ∧ ∀ S ∈ 𝒰, ¬𝒱.Sparse e θ (f '' S) := by
  obtain ⟨f, rfl⟩ := c.exists_eq_range (Set.nonempty_iff_ne_empty.2 fun e => h _ univ_mem (sparse_empty.mono (by simp [e])))
  let ℱ := Filter.comk (𝒱.Sparse e θ <| f '' ·) (by simpa using sparse_empty) (fun _ h _ l => h.mono (Set.image_mono l)) fun _ a _ b => by simpa only [Set.image_union] using a.union b
  have : (ℱ ⊓ comap f l).NeBot := inf_neBot_iff.2 fun S m S' ⟨G, g, sub⟩ => by_contra fun e => h G g (Sparse.mono m (by rintro _ ⟨⟨i, rfl⟩, m⟩; exact ⟨i, fun k => e ⟨i, k, sub m⟩, rfl⟩))
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le (ℱ ⊓ comap f l)
  exact ⟨f, 𝒰, tendsto_comap.mono_left (le.trans inf_le_right), fun S m s => 𝒰.compl_notMem_iff.2 m (le (mem_inf_of_left (by simpa [ℱ])))⟩

end Values
end FormsAsCovers.Powers.Shtuka

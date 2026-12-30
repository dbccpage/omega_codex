import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FormulaHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PureLifting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Boxes (Faithful isConvex_add₂)
open scoped ENNReal

variable {P P₀ I J ι α K Ψ : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d d₀ n e : ℕ} [NeZero d] {X : Summit.Model P d}
  {X₀ : Summit.Model P₀ d₀} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀}
  {H L a₀ : P → ℝ} {l : Filter I} {t : ℝ} {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem word_le_of_null {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {G : Gauge R} {φ : Ψ →+* Module.End R N} {A : Subring Ψ} {Y Z} (z : G Y Z = 0) :
    word G φ A Y ≤ word G φ A Z :=
  word_le (G.closed_closure _) (((G.le_closure_iff).2 z).trans (G.closure_mono (le_times A.one_mem))) fun x m => closure_keeps G <| iSup₂_le fun y k =>
    Submodule.map_le_iff_le_comap.2 fun v i => Submodule.mem_iSup_of_mem (x * y) (Submodule.mem_iSup_of_mem (mul_mem m k) ⟨v, i, by simp⟩)

theorem word_hull {A : Native X} {Γ ρ} (free : Boxes.IsFree A Γ ρ) (M : A.Limit) [Faithful M] (φ : Ψ →+* Module.End M.R M.N) (R) {a b D : P → ℝ} (x : IsConvex a ∧ IsLarge a)
    (y : IsConvex b ∧ IsLarge b) (p : IsConvex D) (q : IsConvex (a + D - b)) : word 𝔤 φ R (M.hull (Γ a) D) = word 𝔤 φ R (M.hull (Γ b) (a + D - b)) := by
  have key {a b D E} (x : IsConvex a) (y : IsConvex b ∧ IsLarge b) (p : IsConvex D) (q : IsConvex E) (e : a + D = b + E) : 𝔤 (M.hull (Γ a) D) (M.hull (Γ b) E) = 0 := by
    have := Gauge.swap 𝔤 (X := M.lim (Γ (b + E))) (Y := M.hull (Γ b) E) bot_le bot_le
    rw [free.hull_le M y.1 q, free.size_hull M y.1 y.2 q, free.size_lim M (isConvex_add₂ y.1 q), ENNReal.add_left_inj (by simp), ← e] at this
    exact le_antisymm ((Gauge.triangle ..).trans (add_nonpos (free.hull_le M x p).le this.le)) bot_le
  exact (word_le_of_null (key x.1 y p q (by abel))).antisymm (word_le_of_null (key y.1 x q p (by abel)))

variable {π : Lined ι X₀ X} {δ : π.link.Lowering κ.S Λ} {list : Option α → Terms X₀ X} {g : Deg H₀} (s : Script list δ n g H) (f : ScaledKernel κ t)

abbrev Script.span {c} (𝓢 : κ.S.Scene (B := B) c) (Y : Submodule 𝓢.R 𝓢.N) := word 𝓢.G (s.b.base 𝓢) s.b.frame.ring Y

variable (δ) in
def IsWide : Prop := ∀ c, ∃ E : B.cone, ∀ x ∈ Λ.sec c, Diagonal.wild X (f.ψ (δ.j x)) ∈ X.self.wideSec E

variable {f} in
theorem IsWide.finite (based : IsWide δ f) {A : Native X} {Γ ρ a D} (free : Boxes.IsFree A Γ ρ) (M : A.Limit) [Faithful M] (first : IsConvex a ∧ IsLarge a) (cv : IsConvex D)
    {Y} (le : Y ≤ M.hull (Γ a) D) : 𝔤 (show M.host.Sub from s.span (f.scene M.host) Y) ⊥ ≠ ∞ := by
  obtain ⟨c, tame⟩ := s.b.frame.isRing.tame 2 ENNReal.one_lt_two
  obtain ⟨E, mem⟩ := based c
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ((free.size_hull M first.1 first.2 (isConvex_add₂ cv (B.convex E.2))).trans_ne (by simp))
    (Gauge.mono_left _ (iSup₂_le fun x m => ?_)))) ((Gauge.closure_left ..).trans_le (tame _ _ _))
  exact Submodule.map_le_iff_le_comap.2 (le.trans (LatticeTranslates.spanned_keeps (w := M.w) (s := Diagonal.wild X (f.ψ (δ.j (s.b.g⁻¹ • x))))
    (by rw [add_sub_cancel_left]; exact mem _ (Λ.copy _ m))))

theorem Script.unlifted_le {c} (𝓢 : κ.S.Scene (B := B) c) {Y : Block α → _} {Y' Z T V} {U : Option α → _} (r) (main : s.span 𝓢 (Y .main) = U .none) (rel : ∀ a, s.span 𝓢 (Y (Block.rel a)) = U (some a))
    (top : s.span 𝓢 Y' ≤ T) (low : V ≤ s.span 𝓢 Z) : letI f (o : Option α) := s.b.poly 𝓢 (o.elim 0 fun _ => 1, r) (2, r) (s.lists (s.rel o)); letI S := ⨆ o ≠ .none, (U o).map (f o)
    s.unlifted 𝓢 Y Y' Z r ≤ 𝓢.G (U .none ⊓ (S ⊔ T).comap (f .none)) (S.comap (f .none) ⊔ V) := by
  simp only [Script.unlifted, iSup_option, ne_eq, not_true, iSup_false, bot_sup_eq, reduceCtorEq, not_false_iff, iSup_true, s.eq.1, ← main, ← rel]
  exact 𝓢.G.mono (inf_le_inf_left _ (Submodule.comap_mono (sup_le_sup_left top _))) (sup_le_sup_left low _)

theorem Script.map_word {c} (𝓢 : κ.S.Scene (B := B) c) {u : Fin 6} (l : u ≤ 1) (r x) {Y Z : Submodule 𝓢.R 𝓢.N} (full : κ.S.IsFull Y)
    (fin : 𝓢.G (word 𝓢.G (s.b.base 𝓢) s.b.frame.ring Y) ⊥ ≠ ∞) (top : κ.S.times (secs X (s.a • H)) Y ≤ Z) :
    (word 𝓢.G (s.b.base 𝓢) s.b.frame.ring Y).map (s.b.poly 𝓢 (u, r) (2, r) (s.lists x)) ≤ word 𝓢.G (s.b.base 𝓢) s.b.frame.ring Z := by
  refine Submodule.map_le_iff_le_comap.2 <| list_sum_mem (S := mapsInto _ _) <| List.forall_mem_map.2 fun p m v i => mem_word (s.b.frame.mem (s.mem_at l _ r p m)) ?_
  replace m := List.mem_map.1 m
  obtain ⟨p, m, rfl⟩ := m
  exact s.b.frame.isRing.natural (φ' := s.b.base 𝓢) (s.b.wild 𝓢 _) (s.countable.image TestsBoundedBy.even) (Set.disjoint_left.2 fun _ m => s.off disjoint_bot_left (.inl m))
    (fun _ _ l => LinearMap.congr_fun (s.b.commute_wild 𝓢 (l.apart (lies_move TestsBoundedBy.even (s.mem _ p m).2.2) disjoint_compl_left)).symm) Set.countable_empty bot_le
    (s.b.isFull 𝓢 full) fin (fun _ i => top (s.b.wild_mem 𝓢 (s.mem _ p m).2.1 i)) i

set_option maxHeartbeats 1600000 in
theorem Script.tendsto_unlifted (axial : IsAxial e X L a₀) (big : ∀ E : B.cone, ∃ k : ℕ, E.1 ≤ k • L) (based : IsWide δ f) (t0 : 0 < t) (a0 : 0 ≤ s.a)
    (cv : IsConvex H) (H0 : 0 ≤ H) {A : I → Native X} {Γ : ∀ i, (P → ℝ) → (A i).Sub} {ρ : I → ℝ} {M : ∀ i, (A i).Limit} [∀ i, Faithful (M i)]
    (free : ∀ i, Boxes.IsFree (A i) (Γ i) (ρ i)) {b} (cb : IsConvex b) {E F : I → P → ℝ} {N : I → ℕ} (deep : Tendsto N l atTop)
    (near : ∀ i, E i ∈ Set.Icc (N i • L) ((N i + 1) • L) ∧ E i ≤ F i ∧ ∃ k : ℕ, F i ≤ k • L) {m} {Y : ∀ i, Block α → (M i).host.Sub} {Y' Z : ∀ i, (M i).host.Sub} (r) :
    letI W i := s.span (f.scene (M i).host); letI row i (k : Block α) D := (M i).hull (Γ i a₀) (b + (k.level * s.a / t) • H + D)
    (∀ᶠ i in l, 𝔤 (row i .top (E i)) ⊥ ≤ .ofReal m ∧ (∀ k ≠ .sub, W i (Y i k) = W i (row i k (F i))) ∧ W i (Y' i) ≤ W i (row i .top (E i)) ∧ W i (row i .main (E i)) ≤ W i (Z i)) →
      Tendsto (fun i => s.unlifted (f.scene (M i).host) (Y i) (Y' i) (Z i) r) l (𝓝 0) := fun same => by
  let 𝓢 i := f.scene (M i).host; let block (o : Option α) : Block α := o.elim .main .rel; let twist (o : Option α) : Fin 6 := o.elim 0 fun _ => 1
  have cH (k : Block α) := isConvex_add₂ cb (Boxes.isConvex_smul cv (k.level * s.a / t))
  have key := axial.tendsto_lifts (B := Λ) (M := M) (φ := (s.b.base <| 𝓢 ·)) free s.b.frame.isRing.tame (fun i _ => ⟨_, rfl⟩)
    (fun i k => let ⟨c, eq⟩ := f.flows.consts _ (δ.consts (s.b.g⁻¹ • k)); ⟨_, wild_const c, congrArg (M i).host.y (eq.trans (congrArg (f.ψ <| δ.j ·) (map_smul (emb K Ψ) s.b.g⁻¹ k)))⟩)
    (fun c => let ⟨E, mem⟩ := based c; (big E).imp fun k le i x m => ⟨_, LatticeTranslates.sec_le (F := X.self.wide) le (mem _ (Λ.copy s.b.g⁻¹ m)), rfl⟩)
    (cH <| block ·) (cH .top) (f := fun o i => s.b.poly (𝓢 i) (twist o, r) (2, r) (s.lists (s.rel o)))
    (fun _ i => list_sum_mem (S := (M i).w.range) (List.forall_mem_map.2 fun _ _ => mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩)) deep near (same.mono fun _ => And.left) .none
    fun o i D fin => s.map_word (𝓢 i) (u := twist o) (by cases o <;> simp [twist]) r _
      (f.full (A := (M i).host) fun c => LatticeTranslates.spanned_keeps (by rw [sub_self]; exact wild_const c)) fin <| f.times_le (A := (M i).host) fun x mem => by
      have low : ((block o).level : ℝ) ≤ 1 := by cases o <;> simp [block, Block.level]
      rw [(M i).y_raise]
      refine LatticeTranslates.spanned_keeps (mem_sections_iff_termwise.1 (f.flows.secs.1 (sections_mono₂ ((smul_le_smul_of_nonneg_right (show s.a ≤ (2 - (block o).level) * s.a by nlinarith) H0).trans_eq ?_) mem)))
      rw [show (Block.top : Block α).level = 2 from rfl]; match_scalars <;> field_simp <;> ring
  refine tendsto_nhds_bot_mono key (same.mono fun i ⟨_, eq, top, main⟩ => ?_)
  exact s.unlifted_le (𝓢 i) (U := fun o => s.span (𝓢 i) ((M i).hull (Γ i a₀) (b + ((block o).level * s.a / t) • H + F i))) r (eq .main nofun) (fun a => eq (.rel a) nofun) top main

end FormsAsCovers.Summit.Far.Subquotient₃

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ThickPoint

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open Submodule (span)
open scoped ENNReal NNReal Pointwise

variable {I : Type*} {l : Filter I} {f g h k : I → ℝ≥0∞}

variable (l f g) in
def Below : Prop := Tendsto (fun i => f i - g i) l (𝓝 0)

namespace Below

theorem iff : Below l f g ↔ ∀ ε > 0, ∀ᶠ i in l, f i ≤ g i + ε := by simp only [Below, ENNReal.tendsto_nhds_zero, tsub_le_iff_left]

end Below

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {c : (P → ℝ) → ℝ → B.cone} {D D' D₀ H w : P → ℝ}

namespace Pairing
variable {S : Pairing X}

namespace Product
variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N] (T : S.Product R N) {L L' : Set S.U} {Z Z' : Submodule R N}

@[gcongr] theorem prod_mono (a : L ⊆ L') (b : Z ≤ Z') : T.prod L Z ≤ T.prod L' Z' := iSup₂_le fun u m => le_iSup₂_of_le u (a m) (Submodule.map_mono b)

theorem mul_mem {u ξ} (a : u ∈ L) (b : ξ ∈ Z) : T.mul u ξ ∈ T.prod L Z := (le_iSup₂_of_le u a le_rfl : Z.map (T.mul u) ≤ T.prod L Z) ⟨ξ, b, rfl⟩

theorem prod_le {V} : T.prod L Z ≤ V ↔ ∀ u ∈ L, ∀ ξ ∈ Z, T.mul u ξ ∈ V := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Submodule.map_le_iff_le_comap)

theorem map_prod (f : S.E) (L Z) : (T.prod L Z).map (T.act f) = T.prod (S.act f '' L) Z := by
  simp only [prod, Submodule.map_iSup, iSup_image, ← Submodule.map_comp]; congr! 5; ext; simp [T.smul_mul]

abbrev whole (W : Submodule S.Φᵐᵒᵖ S.U) : Submodule R T.A := T.prod W ⊤

theorem map_whole (f : S.E) (W) : (T.whole W).map (T.act f) = T.whole (W.map (S.act f)) := T.map_prod ..

theorem injective_act (σ : S.Eˣ) : Function.Injective (T.act σ) := σ.isUnit.smul_bijective.1

theorem map_lat {s} (m : s ∈ secs X D) (D' Z) : (T.prod (S.lat D') Z).map (T.act (S.x s)) ≤ T.prod (S.lat (D + D')) Z :=
  (T.map_prod ..).trans_le (T.prod_mono (Set.image_subset_iff.2 fun _ => smul_mem_lat m) le_rfl)

end Product

variable (S c) in
structure Scene where
  (R N : Type)
  [ring : Ring R]
  [group : AddCommGroup N]
  [right : Module R N]
  [left : Module S.Φ N]
  [comm : SMulCommClass S.Φ R N]
  G : Gauge R
  T : S.Product R N
  flat : T.IsFlat G B c

attribute [instance] Scene.ring Scene.group Scene.right Scene.left Scene.comm

abbrev Scene.row (𝓢 : S.Scene c) (D : P → ℝ) := 𝓢.T.prod (S.lat D)

variable {𝓢 : I → S.Scene c} {Z Z' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N}

section
variable {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (𝓢 i).R (M i)] {U V : ∀ i, Submodule (𝓢 i).R (M i)}

variable (l U V) in
def Inside : Prop := Tendsto (fun i => (𝓢 i).G (U i) (V i)) l (𝓝 0)


end

variable (l Z) in
structure IsDeep : Prop where
  full (i) : S.IsFull (Z i)
  bounded : ∃ m : ℝ≥0, ∀ᶠ i in l, (𝓢 i).G (Z i) ⊥ ≤ m
  base (E : B.cone) : Inside l (fun i => S.spread E (Z i)) Z

variable (l D Z Z') in
def Takes : Prop := ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ a, IsSlow X η D a → ∀ᶠ i in l, (𝓢 i).G (S.times {a} (Z i)) (Z' i) ≤ ε

theorem IsDeep.spread_ne_top (h : IsDeep l Z) (E : B.cone) : ∀ᶠ i in l, (𝓢 i).G (S.spread E (Z i)) ⊥ ≠ ∞ := let ⟨_, b⟩ := h.bounded
  (b.and ((h.base E).eventually_le_const one_pos)).mono fun _ k => ne_top_of_le_ne_top (by simp) ((Gauge.triangle ..).trans (add_le_add k.2 k.1))

variable (free : S.IsFree)
include free

theorem IsDeep.exists_sup (h : IsDeep l Z) (k : IsDeep l Z') (cv : IsConvex D) {ε} (pos : 0 < ε) : ∃ δ > 0, ∀ a, ∀ᶠ i in l, (𝓢 i).G (S.times {a} (Z i)) (Z' i) ≤ δ →
    (𝓢 i).G ((𝓢 i).row D (Z' i) ⊔ ((𝓢 i).row D (Z i)).map ((𝓢 i).T.act (S.y a))) ⊥ ≤ Rk (S.gen D) ⊥ * (𝓢 i).G (Z' i) ⊥ + ε := by
  classical
  obtain ⟨m, bound⟩ := k.bounded
  obtain ⟨r, e⟩ := ENNReal.canLift.prf _ (free.finite cv)
  obtain ⟨δ, z, small⟩ := (((by fun_prop : Continuous fun δ : ℝ≥0 => ((δ * (r + δ + m) : ℝ≥0) : ℝ≥0∞)).tendsto' 0 0 (by simp)).eventually_le_const pos).exists_gt
  have third : 0 < (δ : ℝ≥0∞) / 3 := by simpa using z.ne'
  refine ⟨_, third, fun a => ?_⟩
  filter_upwards [bound, (k.base (c D δ)).eventually_le_const third, (h.base (c D δ)).eventually_le_const third, h.spread_ne_top (c D δ), k.spread_ne_top (c D δ)]
    with i b u v x y t
  have n := (Gauge.sup_le_add ..).trans (add_le_add u ((Gauge.triangle _ (S.times {a} (S.spread (c D δ) (Z i))) ..).trans
    (add_le_add (le_trans (by simpa only [times, iSup_singleton] using Gauge.map_le ..) v) t)))
  rw [← add_assoc, ENNReal.add_thirds] at n
  have := (𝓢 i).flat.slopes (ε := δ) {(1, Z' i), (a, Z i)} cv z (by simp [h.full, k.full, x, y])
  simp only [Finset.iSup_insert, Finset.iSup_singleton] at this
  rw [show Submodule.map ((𝓢 i).T.act (S.y 1)) _ = (𝓢 i).row D (Z' i) by ext; simp, show S.times {1} (S.spread _ (Z' i)) = S.spread (c D δ) (Z' i) by
    rw [times, iSup_singleton]; ext; simp] at this
  grw [this, Gauge.triangle _ (_ ⊔ _) (Z' i), n, ← small, ← e, ENNReal.ofReal_coe_nnreal]
  push_cast; grw [← b]; exact le_of_eq (by ring)

omit free in
theorem Scene.le_row (𝓢 : S.Scene c) (L : Set S.U) {Z : Submodule 𝓢.R 𝓢.N} (h : S.IsFull Z) : Rk (span S.Φᵐᵒᵖ L) ⊥ * 𝓢.G Z ⊥ ≤ 𝓢.G (𝓢.T.prod L Z) ⊥ :=
  (𝓢.flat.positive L ⊥ h).trans (𝓢.G.anti_right bot_le)

theorem IsDeep.below (h : IsDeep l Z) (cv : IsConvex D) : Below l (fun i => (𝓢 i).G ((𝓢 i).row D (Z i)) ⊥) fun i => Rk (S.gen D) ⊥ * (𝓢 i).G (Z i) ⊥ :=
  Below.iff.2 fun _ p => let ⟨_, _, k⟩ := h.exists_sup free h cv p
  (k 1).mono fun _ k => (Gauge.mono_left _ le_sup_left).trans (k ((Gauge.eq_zero _ (by simp [times, SetLike.le_def])).trans_le bot_le))

theorem IsDeep.finite (h : IsDeep l Z) (cv : IsConvex D) : ∀ᶠ i in l, (𝓢 i).G ((𝓢 i).row D (Z i)) ⊥ ≠ ∞ := by
  obtain ⟨m, bound⟩ := h.bounded
  filter_upwards [bound, Below.iff.1 (h.below free cv) 1 one_pos] with i a b
  grw [a] at b; exact ne_top_of_le_ne_top (by have := free.finite cv; finiteness) b

theorem IsDeep.exists_y (h : IsDeep l Z) (k : IsDeep l Z') (cv : IsConvex D) {ε} (pos : 0 < ε) : ∃ δ > 0, ∀ a, ∀ᶠ i in l, (𝓢 i).G (S.times {a} (Z i)) (Z' i) ≤ δ →
    (𝓢 i).G (((𝓢 i).row D (Z i)).map ((𝓢 i).T.act (S.y a))) ((𝓢 i).row D (Z' i)) ≤ ε := by
  obtain ⟨m, bound⟩ := k.bounded
  refine (h.exists_sup free k cv pos).imp fun δ n => ⟨n.1, fun a => ?_⟩
  filter_upwards [bound, n.2 a] with i b n t
  specialize n t
  grw [Gauge.sup_left, sup_bot_eq, ← (𝓢 i).le_row _ (k.full i), ← Rk_gen] at n
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (free.finite cv) (ne_top_of_le_ne_top (by simp) b))).1 n

omit free in
theorem _root_.FormsAsCovers.Summit.Diagonal.iSup_le_of_div {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {G : Gauge R} {k : ℕ} {U : Fin k → Submodule R M} {V ε}
    (h : ∀ j, G (U j) V ≤ ε / k) : G (⨆ j, U j) V ≤ ε := (G.iSup_le_sum ..).trans ((Finset.sum_le_sum fun j _ => h j).trans (by simpa using ENNReal.mul_div_le))

theorem Takes.terms (t : Takes l D' Z Z') (h : IsDeep l Z) (k : IsDeep l Z') (cv : IsConvex w) (n D) {ε} (pos : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ f ∈ S.terms n η D D',
    ∀ᶠ i in l, (𝓢 i).G (((𝓢 i).row w (Z i)).map ((𝓢 i).T.act f)) ((𝓢 i).row (D + w) (Z' i)) ≤ ε := by
  obtain ⟨δ, z, near⟩ := h.exists_y free k cv (ε := ε / n) (by simpa using pos.ne')
  refine (t δ z).mono fun η t f ⟨a, b, m, e⟩ => ?_
  filter_upwards [eventually_all.2 fun j => (t _ (m j).2).mp (near (b j))] with i small
  refine le_trans (Gauge.mono_left _ ?_) (iSup_le_of_div fun j => (Gauge.anti_right _ ((𝓢 i).T.map_lat (m j).1 ..)).trans ((Gauge.map_le ..).trans (small j)))
  rintro _ ⟨v, x, rfl⟩
  simp only [← e, DistribSMul.toLinearMap_apply, Finset.sum_smul, mul_smul]; exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨v, x, rfl⟩, rfl⟩

theorem Scene.mul_le (𝓢 : S.Scene c) {T} {p q : S.Rule} (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) (V : Submodule 𝓢.R 𝓢.T.A) :
    𝓢.G V (𝓢.T.whole (q * p).ker) ≤ 𝓢.G (V.map (𝓢.T.act q.den)) (𝓢.T.whole (S.ideal q.B ⊔ p.ker)) := by
  rw [← Gauge.map_eq _ (𝓢.T.injective_act q.den), Product.map_whole]; exact Gauge.anti_right _ (𝓢.T.prod_mono (Rule.le_map_ker free h k) le_rfl)

omit free in
theorem Rule.GeneratesSectionsModulo.map_le {b} {q : S.Rule} (t : q.GeneratesSectionsModulo D w b) (cv : IsConvex w) (𝓢 : S.Scene c) {Z V} (le : ∀ f ∈ b, (𝓢.row w Z).map (𝓢.T.act f) ≤ V) (W) :
    (𝓢.row D Z).map (𝓢.T.act q.den) ≤ V ⊔ 𝓢.T.whole (S.ideal q.B ⊔ W) := by
  rw [Product.map_prod, Product.prod_le, Set.forall_mem_image]
  refine fun u m ξ x => t.mem (V := .comap (𝓢.T.mul.toIntLinearMap.flip ξ) (V ⊔ 𝓢.T.whole (S.ideal q.B ⊔ W)).toAddSubmonoid)
    (fun f a v m => a.elim (fun a => ?_) fun a => ?_) u m
  · exact Submodule.mem_sup_left (le f a ⟨_, 𝓢.T.mul_mem m x, (𝓢.T.smul_mul ..).symm⟩)
  · exact Submodule.mem_sup_right (𝓢.T.mul_mem (Submodule.mem_sup_left (le_image a ⟨_, gen_le_all cv (lat_subset m), rfl⟩)) trivial)

theorem Scene.length_le {T} {p q : S.Rule} (𝓢 : S.Scene c) (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) {U V} (le : .map (𝓢.T.act q.den) U ≤ V ⊔ 𝓢.T.whole (S.ideal q.B ⊔ p.ker)) :
    𝓢.G U (𝓢.T.whole (q * p).ker) ≤ 𝓢.G V (𝓢.T.whole p.ker) :=
  (𝓢.mul_le free h k _).trans ((Gauge.mono_left _ le).trans ((Gauge.sup_self ..).trans_le (Gauge.anti_right _ (𝓢.T.prod_mono (SetLike.coe_mono le_sup_right) le_rfl))))

theorem Rule.GeneratesSectionsModulo.length_le {T b} {p q : S.Rule} (t : q.GeneratesSectionsModulo D w b) (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) (cv : IsConvex w) (𝓢 : S.Scene c) {Z V}
    (le : ∀ f ∈ b, (𝓢.row w Z).map (𝓢.T.act f) ≤ V) : 𝓢.G (𝓢.row D Z) (𝓢.T.whole (q * p).ker) ≤ 𝓢.G V (𝓢.T.whole p.ker) := 𝓢.length_le free h k (t.map_le cv 𝓢 le _)

theorem Takes.bottom (t : Takes l D Z Z') (h : IsDeep l Z) (k : IsDeep l Z') (cv₀ : IsConvex D₀) (cv : IsConvex D) (n) {ε} (pos : 0 < ε) : ∀ᶠ η in 𝓝[>] 0,
    ∀ σ ∈ S.terms n η D D, ∀ f : Fin n → S.E, (∀ j, f j ∈ S.terms n η D D) → letI W := S.image (.range f) (S.gen D)
      ∀ᶠ i in l, (𝓢 i).G (((𝓢 i).row D₀ (Z i)).map ((𝓢 i).T.act σ)) ((𝓢 i).T.whole W) ≤
        Rk ((S.gen D₀).map (S.act σ)) W * (𝓢 i).G (Z' i) ⊥ + Rk W ⊥ * (𝓢 i).G (Z' i) (Z i) + ε := by
  have top := Divisors.add_mem cv (Divisors.sup_mem cv₀ cv)
  have a : D + D₀ ≤ D + (D₀ ⊔ D) := add_le_add le_rfl le_sup_left
  have b : D + D ≤ D + (D₀ ⊔ D) := add_le_add le_rfl le_sup_right
  have half := ENNReal.half_pos pos.ne'
  filter_upwards [t.terms free h k cv₀ n D (ENNReal.half_pos half.ne'), t.terms free h k cv n D (ε := ε / 2 / 2 / n) (by simpa using pos.ne')] with η first others σ mem g sub
  have gens : ∀ f ∈ Set.range g, f ∈ S.terms n η D D := Set.forall_mem_range.2 sub
  have ranks := Rk.add_of_le (X := S.gen (D + (D₀ ⊔ D))) (Y := S.image (Set.range g) (S.gen D) ⊔ (S.gen D₀).map (S.act σ))
    (sup_le (iSup₂_le fun f m => Submodule.map_le_iff_le_comap.2 fun u x => gen_mono b (free.terms_gen (gens f m) x))
      (Submodule.map_le_iff_le_comap.2 fun u x => gen_mono a (free.terms_gen mem x))) bot_le
  have fin := ranks ▸ free.finite top
  rw [Rk.sup_left, sup_bot_eq] at ranks fin
  simp only [ENNReal.add_ne_top] at fin
  obtain ⟨m, bound⟩ := k.bounded
  filter_upwards [bound, first σ mem, eventually_all.2 fun j => others _ (sub j), Below.iff.1 (k.below free top) _ half] with i bound x y len
  have near := (Gauge.sup_le_add ..).trans (add_le_add ((Gauge.anti_right _ ((𝓢 i).T.prod_mono (lat_mono b) le_rfl)).trans (iSup_le_of_div y))
    ((Gauge.anti_right _ ((𝓢 i).T.prod_mono (lat_mono a) le_rfl)).trans x))
  rw [ENNReal.add_halves, ← iSup_range (g := fun f => ((𝓢 i).row D (Z i)).map ((𝓢 i).T.act f))] at near
  set V := ⨆ f ∈ (Set.range g), ((𝓢 i).row D (Z i)).map ((𝓢 i).T.act f) with e
  have few := (𝓢 i).le_row (⋃ f ∈ (Set.range g), S.act f '' S.lat D) (h.full i)
  have le : S.image (Set.range g) (S.gen D) ≤ Rk.closure (span _ (⋃ f ∈ (Set.range g), S.act f '' S.lat D)) :=
    iSup₂_le fun f m => Rk.le_closure_iff.2 (Rk_map_gen fun u x => Submodule.subset_span (Set.mem_biUnion m ⟨u, x, rfl⟩))
  grw [← Rk.closure_left, ← le, show Product.prod _ _ _ = V by simp only [e, Product.map_prod]; simp only [Product.prod, iSup_iUnion]] at few
  have rest := ((𝓢 i).flat.positive (S.lat (D + (D₀ ⊔ D))) (S.image (Set.range g) (S.gen D) ⊔ (S.gen D₀).map (S.act σ)) (k.full i)).trans <|
    (𝓢 i).G.anti_right (Y' := V ⊔ ((𝓢 i).row D₀ (Z i)).map ((𝓢 i).T.act σ)) <| by
      simp only [e, Product.map_prod, sup_le_iff, iSup_le_iff]
      exact ⟨fun f m => (𝓢 i).T.prod_mono ((Set.image_mono lat_subset).trans (le_sup_of_le_left (le_image (W := S.gen D) m))) le_top,
        (𝓢 i).T.prod_mono ((Set.image_mono lat_subset).trans (le_sup_right (b := (S.gen D₀).map (S.act σ)))) le_top⟩
  have swap := ((𝓢 i).G.swap (X := (𝓢 i).row (D + (D₀ ⊔ D)) (Z' i)) (Y := V ⊔ ((𝓢 i).row D₀ (Z i)).map ((𝓢 i).T.act σ)) bot_le bot_le).le
  grw [near, len, ← rest, Gauge.sup_left, sup_bot_eq, ← few, ← ranks, ← Rk_gen] at swap
  refine (Gauge.anti_right _ (Y' := V) (iSup₂_le fun f m => ((𝓢 i).T.map_prod ..).trans_le ((𝓢 i).T.prod_mono
    ((Set.image_mono lat_subset).trans (le_image (W := S.gen D) m)) le_top))).trans ?_
  refine ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨fin.1, fin.2.1⟩) (ne_top_of_le_ne_top ENNReal.coe_ne_top bound)) ?_
  refine le_trans ?_ ((add_le_add_left swap (Rk (S.image (Set.range g) (S.gen D)) ⊥ * (𝓢 i).G (Z' i) (Z i))).trans_eq (by nth_rw 3 [← ENNReal.add_halves ε]; ring))
  rw [add_mul]; nth_grw 2 [(𝓢 i).G.triangle (Z' i) (Z i) ⊥]; exact le_of_eq (by ring)

end Pairing

end FormsAsCovers.Summit.Diagonal

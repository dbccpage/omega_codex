import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ContractedLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Orders Filter Topology
open Boxes (Surface Sheet Reference)
open Ser (C)
open scoped NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {α : Type*} {K F P Arr B J I E : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {Q : Set Site} {S : Surface K F P} {r : ℕ} {D₀ D₁ : S.Excess} {c C₀ : ℝ≥0}

variable (Arr B J I E Q S r D₀ D₁) in
structure Level : Type 1 where
  ρ : Reference S r D₀
  {s : P → ℝ}
  {M q w : ℕ}
  [pos : NeZero q]
  {𝔠 : Subring F}
  {Θ : Degrees K F}
  {ξ : F}
  contracted : IsContracted 𝔠 M s ρ
  large : IsLarge w q r D₁ ρ.cross M ∧ IsLarge w q r D₀ ρ.cross M
  skoda : Generates Θ ρ.cross ξ
  L : Letters Arr I E ρ.cross.degrees Q
  letters : Contracted Θ 𝔠 (w + 1) L
  R : Rule Arr B
  Y : Lat (degrees (coarse ρ.cross.degrees (w + 1)) Θ)
  wild : J → Module.End Y.V.R Y.N
  keeps (j : J) : wild j ∈ Y.base.ring
  comm (j : J) (y : Ser F) : Lies Qᶜ y → Commute (wild j) (Y.φ y)
  box : Graded S r D₁ Y.φ
  (e η : ℝ)
  inside : Inside (q ^ 6) (q ^ 6 * (w + 1)) ρ.cross η Y box
  small : 0 < e ∧ e ≤ 1 ∧ M ^ 6 ≤ q * e ^ 3 ∧ e * (10 * M * bulk w q box.sheet) ≤ η

namespace Level

variable (x : Level Arr B J I E Q S r D₀ D₁) (count : Q.Countable) (b : Blocks Q) (part : Fin 3 → Option B) {k n : ℕ} {T : Set Site} {D η : ℝ}

abbrev case : Case K (Ser F) Arr B J I E Q := ⟨_, x.letters.letters, x.R, x.Y, x.wild, x.keeps, x.comm⟩

variable (k n T D) in
def Suits (y : FreeRing (Words.Sym (Name K F Arr J I E) F)) : Prop := ∀ W : Sheet S r D₁,
  (wordOf part x.R k n y).Suits ((Finset.Ico k (k + n)).sup (x.L.rings b)) x.𝔠 x.w x.q x.M ((x.L.setup J b part).restrictedSymbolValue (.Ico k (k + n)) (Letters.late k T)) x.ρ W D (x.e ^ 3)

def alike : Set (Lat (degrees (coarse x.ρ.cross.degrees (x.w + 1)) x.Θ)) :=
  {Y | ∃ W : Graded S r D₁ Y.φ, W.rows.u = x.box.rows.u ∧ Inside (x.q ^ 6) (x.q ^ 6 * (x.w + 1)) x.ρ.cross x.η Y W}

theorem closed : Lat.Closed (𝓟 x.alike) := ⟨fun j _ p _ ⟨W, e, h⟩ => p ⟨W.move j, e, h.move j⟩, fun p _ ⟨W, e, h⟩ _ z => p ⟨W, e, h.quot z⟩, fun p _ ⟨W, e, h⟩ U => p ⟨W.ext U, e, h.ext U⟩⟩

variable {x b part} [Algebra ℚ F]

theorem adds {y Y} (h : x.Suits b part k n T D (.map old y)) (mem : Y ∈ x.alike) (le : x.η ≤ η) (tight : Y.Tight ((Finset.Ico k (k + n)).sup (x.letters.letters.rings b)) η) :
    (wordOf part x.R k n y).Adds ((Finset.Ico k (k + n)).sup (x.letters.letters.rings b)) Y (9 * D * η) ((x.letters.letters.setup J b part).restrictedSymbolValue (.Ico k (k + n)) (Letters.late k T)) := by
  obtain ⟨W, rank, inside⟩ := mem
  rw [x.letters.rings_eq] at tight; rw [x.letters.rings_eq, x.letters.letters_setup_eq_toRingHom]
  exact Inside.adds x.contracted x.large.1 x.large.2 x.letters.toAreTwists x.small.1 x.small.2.1 x.small.2.2.1 ⟨inside.1, inside.2.trans (ENNReal.ofReal_le_ofReal le)⟩
    (le_trans (by simpa only [bulk, rank] using x.small.2.2.2) le) (h W.sheet).old tight

attribute [local irreducible] length in
theorem exists_near {ι : Type} [Fintype ι] [Nonempty ι] {n : ι → ℕ} {y : ι → _} (h : ∀ i, x.Suits b part 0 (n i) ∅ D (.map old (y i))) (D0 : 0 < D) (le : x.η ≤ η)
    (tight : ∀ i, x.Y.Tight ((Finset.Ico 0 (0 + n i)).sup (x.letters.letters.rings b)) η) : letI a : ℕ := x.q ^ 6 * (x.w + 1)
    ∃ (W : Sheet S r D₁) (U V : W.Sub), W.rows.u = x.q ^ 6 * x.box.rows.u ∧ x.ρ.cross.Piece W a a 0 U V ∧
      ∀ i, |Boxes.onSheets (x.L.setup J b part) x.R 0 (n i) (Letters.late 0 ∅) (.map old (y i)) W U V -
        Boxes.corank (x.letters.letters.setup J b part) x.R 0 (n i) (Letters.late 0 ∅) (y i) x.Y| ≤ D * (183 * Fintype.card ι * η) + D * (4 * η) := by
  have := x.pos; simp only [x.letters.rings_eq] at tight
  obtain ⟨W, U, V, rank, piece, near⟩ := Inside.exists_piece (Y := x.Y) (B := x.box) (W := fun i => wordOf part x.R 0 (n i) (y i)) x.contracted x.large.1 x.large.2 x.letters.toAreTwists
    x.small.1 x.small.2.1 x.small.2.2.1 ⟨x.inside.1, x.inside.2.trans (ENNReal.ofReal_le_ofReal le)⟩ (x.small.2.2.2.trans le) x.skoda D0 (fun i => (h i x.box.sheet).old) tight
  refine ⟨W, U, V, rank, piece, fun i => ?_⟩
  replace near := near i
  rw [wordOf_part_eq_part_map (h i W).fits, Word.part_eq _ (piece.finite (h i W).tame).2, ← x.letters.rings_eq, ← x.letters.letters_setup_eq_toRingHom] at near
  exact le_of_eq_of_le (congrArg (|_ - ·|) ((wordOf part x.R 0 (n i) (y i)).on_eq x.Y _)) near

variable {𝓘 : Filter α} {X : α → Level Arr B J I E Q S r D₀ D₁} (small : Tendsto (X · |>.η) 𝓘 (𝓝 0)) (suits : ∀ k n T y, ∃ D > 0, ∀ᶠ i in 𝓘, (X i).Suits b part k n T D y)
include small suits

theorem flat (pos : 0 < (c : ℝ)) (bound : ∀ i, (X i).R.Bounded C₀) {𝓕 : ∀ i, Filter (Lat (X i).case.Λ)} (closed : ∀ i, Lat.Closed (𝓕 i)) (mem : ∀ i, pure (X i).Y ≤ 𝓕 i)
    (simple : ∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, ∀ᶠ Y in 𝓕 i, ((X i).letters.letters.setup J b part).Simple (X i).R η c C₀ n Y) : Case.Flat c C₀ count b part (𝓘.map (X · |>.case)) := by
  refine Case.flat_bind count b part pos (𝒪 := 𝓘) (X · |>.letters.letters) (𝓕 := fun i => 𝓕 i ⊓ 𝓟 (X i).alike) (𝒰 := fun i => pure (X i).case) bound (fun i => Boxes.closed_inf (closed i) (X i).closed)
    (fun i _ h => mem i (eventually_inf_principal.1 h) ⟨_, rfl, (X i).inside⟩ _ _ _) (fun n η p => (simple n η p).mono fun _ => mem_inf_of_left) fun k n T y _ η p => ?_
  obtain ⟨D, D0, suits⟩ := suits k n T (.map old y); have q : 0 < η / (9 * D) := by positivity
  filter_upwards [suits, small.eventually_le_const q, simple (k + n) _ q] with i suits le simple
  refine eventually_inf_principal.2 (simple.mono fun Y simple mem Z z => ?_)
  have := adds suits mem le (simple.tight _ fun _ m => Finset.mem_range.2 (Finset.mem_Ico.1 m).2)
  rw [mul_div_cancel₀ _ (by positivity)] at this; exact this.le _ z

theorem exists_piece (tight : ∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, (X i).Y.Tight ((Finset.Ico 0 (0 + n)).sup ((X i).letters.letters.rings b)) η) (s : Finset (ℕ × FreeRing (Gen K J ℕ (Fin 3 × I))))
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in 𝓘, letI x := X i; letI a : ℕ := x.q ^ 6 * (x.w + 1); ∃ (W : Sheet S r D₁) (U V : W.Sub), W.rows.u = x.q ^ 6 * x.box.rows.u ∧ x.ρ.cross.Piece W a a 0 U V ∧
      ∀ p ∈ s, |Boxes.onSheets (x.L.setup J b part) x.R 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) W U V -
        Boxes.corank (x.letters.letters.setup J b part) x.R 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) x.Y| ≤ ε := by
  classical
  let t := insert 0 s; have : Nonempty t := ⟨0, s.mem_insert_self 0⟩
  have each (p : t) : ∀ᶠ D in atTop, ∀ᶠ i in 𝓘, (X i).Suits b part 0 p.1.1 ∅ D (.map old (.map (.op <| .own ·) p.1.2)) := by
    obtain ⟨D, -, h⟩ := suits 0 p.1.1 ∅ (.map old (.map (.op <| .own ·) p.1.2))
    exact (eventually_ge_atTop D).mono fun D l => h.mono fun i h W => (h W).mono l (pow_pos (X i).small.1 3).le
  obtain ⟨D, D0, each⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 each)).exists
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos (D * (183 * Fintype.card t + 4))
  filter_upwards [eventually_all.2 each, small.eventually_le_const η0, eventually_all.2 fun p : t => tight p.1.1 η η0] with i each le tight
  obtain ⟨W, U, V, rank, piece, near⟩ := exists_near each D0 le tight
  refine ⟨W, U, V, rank, piece, fun p m => ?_⟩
  replace near := near ⟨p, Finset.mem_insert_of_mem m⟩
  rw [freeRing_map_letter_inclusion] at near; exact near.trans (le_of_eq_of_le (by ring) lt.le)

end Level

theorem exists_choice {ι β : Type*} {𝓘 : Ultrafilter α} {p : α → β → Prop} {f : ι → α → β → ℝ} (h : ∀ s : Finset ι, ∀ ε > 0, ∀ᶠ a in 𝓘, ∃ b, p a b ∧ ∀ i ∈ s, |f i a b| ≤ ε) :
    ∃ 𝓙 : Ultrafilter {z : α × β // p z.1 z.2}, 𝓙.map (·.1.1) = 𝓘 ∧ ∀ i, Tendsto (fun z => f i z.1.1 z.1.2) 𝓙.toFilter (𝓝 0) := by
  let l : Filter {z : α × β // p z.1 z.2} := comap (fun z => (z.1.1, (f · z.1.1 z.1.2))) (𝓘.toFilter ×ˢ .pi fun _ => 𝓝 0)
  have : l.NeBot := ((𝓘.1.basis_sets.prod (hasBasis_pi_same_index (fun _ => Metric.nhds_basis_closedBall) fun I k fin pos =>
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0)).and (fin.eventually_all.2 fun i m => (eventually_le_nhds (pos i m)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0)))).exists.imp fun _ =>
      .imp_right fun h i m => Metric.closedBall_subset_closedBall (h i m))).comap _).neBot_iff.2 fun {x} k =>
        let ⟨a, ⟨b, p, h⟩, m⟩ := ((h k.2.1.toFinset _ k.2.2).and k.1).exists; ⟨⟨(a, b), p⟩, m, by simpa using h⟩
  have lim := tendsto_iff_comap.2 (Ultrafilter.of_le l)
  exact ⟨.of l, Ultrafilter.eq_of_le lim.fst, tendsto_pi.1 lim.snd⟩

theorem type_zero {G V} (R : Rule Arr B) (L : Layout G Arr B) (l) (X : Ops G V) : R.type L l X (.image 0) = 0 := by
  induction l generalizing V with | nil => exact (Ops.type_image ..).trans (by simp) | cons _ _ h => exact h _

variable {count : Q.Countable} {b : Blocks Q} {part : Fin 3 → Option B} {𝓘 : Ultrafilter α} {o : I}

theorem rank_idem {X : α → Case K F Arr B J I E Q} {𝒰} (h : Case.IsLimit c count b part (map X 𝓘) 𝒰) (l p)
    (e : ∀ᶠ i in 𝓘, letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl o)); ((X i).lift part).type (.image (e * e - e)) = 0) :
    letI e : FreeRing (Gen K J ℕ (Fin 3 × I)) := .of (.inr (.inr (l, p, o))); Orders.rank (𝒰.map (.comap (.op <| .own ·))) (e * e - e) = 0 := by
  let x : FreeRing (Slot J I E) := .of (.inr (p, .inl o))
  have : Orders.rank (𝒰.map (.comap (.op <| Slot.name l ·))) (x * x - x) = 0 := tendsto_nhds_unique ((h.term l (made_side (mem_polys (x * x - x)) true)).comp tendsto_map) <|
    tendsto_const_nhds.congr' <| e.mono fun i e => .symm <| div_eq_zero_iff.2 <| .inl ((Ops.type_image ..).symm.trans e)
  simpa [Case.rank_comap, x, Slot.name] using this

theorem rank_eq {Φ Arr' B' E' : Type} [OpField Φ] [Consts K Φ] [Serves K Φ] {part'} {X : α → Case K F Arr B J I E Q} {X' : α → Case K Φ Arr' B' J I E' Q} {𝒰 𝒱}
    (h : Case.IsLimit c count b part (map X 𝓘) 𝒰) (k : Case.IsLimit c count b part' (map X' 𝓘) 𝒱) {y}
    (same : ∀ n, Tendsto (fun i => (X i).density count b part n y - (X' i).density count b part' n y) 𝓘 (𝓝 0))
    (one : ∀ n, Tendsto (fun i => (X i).density count b part n 0 - (X' i).density count b part' n 0) 𝓘 (𝓝 0)) :
    Orders.rank (𝒰.map (.comap (.op <| .own ·))) y = Orders.rank (𝒱.map (.comap (.op <| .own ·))) y := eq_of_forall_dist_le fun ε p => by
  obtain ⟨n, u, v⟩ := ((h.rank (.map (.op <| .own ·) y) (ε / 3) (by positivity)).and (k.rank (.map (.op <| .own ·) y) (ε / 3) (by positivity))).exists
  obtain ⟨i, ⟨u, v⟩, near⟩ := (((eventually_map.1 u).and (eventually_map.1 v)).and
    ((((one n).sub (same n)).div_const (c ^ n)).abs.eventually_le_const (u := ε / 3) (by simpa))).exists
  simp only [Case.density, Rule.gauge, map_zero, type_zero, sub_div, div_div, mul_comm _ ((c : ℝ) ^ n), zero_div, Case.rank_comap, Real.dist_eq, abs_le] at u v near ⊢
  constructor <;> linarith only [u, v, near]

end FormsAsCovers.Summit.Far.Cone

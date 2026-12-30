import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatePresentations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory RamanujanBound QuaternionForms GaussianFoundations Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃ _root_.FormsAsCovers.Summit.Diagonal _root_.FormsAsCovers.Summit.Diagonal.Pairing
open Submodule (map_le_iff_le_comap comap_mono)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Limit (Divisors)
open GaussianFoundations.Laurent Grand Grand.Variety
open FormsAsCovers.Bound.Flat (Values)
open Words (length)
open scoped NNReal ENNReal

variable {P P' K Ψ α ι : Type} [Divisors P] [Divisors P'] {d d' n n' L : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex} {e ε η : ℝ≥0}

section
variable {A A' : Type} {𝒱 : Values} [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup A'] [Module 𝒱.R A'] {M : Sheet A X H 𝒱} {M' : Sheet A' X H 𝒱} {a b : Deg H} {κ : ℝ≥0}

theorem rank_equation (l : a.1 ≤ b.1) : M.rank ((Mat_.embedding (Row X H)).map (X := ⟨a⟩) (Y := ⟨b⟩) ⟨1, one_mem_secs_of_nonneg (sub_nonneg.2 l)⟩) = rank (onPairs (M.row a) (M.row b) .id) := by
  rw [rank_pairs (sends_le M l)]
  refine congrArg ENNReal.toReal ((congrArg (length 𝒱 · _) (.trans (congrArg (Submodule.map · _) ?_) (Submodule.map_id _))).trans ((Gauge.pi ..).trans (Fintype.sum_unique (ι := PUnit) _)))
  exact LinearMap.ext fun v => funext fun _ => (M.lin_apply ..).trans ((Fintype.sum_unique (ι := PUnit) _).trans (LinearMap.congr_fun M.action.one _))

theorem Close.alike (h : Close e (M.row a) (M.row b) .id) (l : a.1 ≤ b.1) (same : ∀ ⦃x y⦄ (f : x ⟶ y), M'.rank f = κ * M.rank f) : Close (κ * e) (M'.row a) (M'.row b) .id := by
  have key {a b : Deg H} (l : a.1 ≤ b.1) : rank (onPairs (M'.row a) (M'.row b) .id) = κ * rank (onPairs (M.row a) (M.row b) .id) := by rw [← rank_equation l, ← rank_equation l, same]
  have size a : len (spaceOf (M'.row a)) = κ * len (spaceOf (M.row a)) := by simpa only [len_pair, rank_pairs (sends_id le_rfl le_rfl), Submodule.comap_id] using key (le_refl a.1)
  grw [close_iff (sends_le M' l), NNReal.coe_mul, ← h.error]
  rw [isoError_eq, isoError_eq, key l, size, size]; exact le_of_eq (by ring)

end

variable {S : Pairing X'} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} (𝓢 : S.Scene c) [Algebra ℚ 𝓢.R] [BigLength 𝓢.R]

variable (e) in
structure Estimates (D : P' → ℝ) (W : Submodule 𝓢.R 𝓢.T.A) (Y Z Z' : Submodule 𝓢.R 𝓢.N) (R T : Words.Pair 𝓢.T.A (valuesOf 𝓢)) : Prop where
  finite : 𝓢.G (closedRow 𝓢 D Y) ⊥ ≠ ∞ ∧ 𝓢.G (closedRow 𝓢 D Z') ⊥ ≠ ∞
  le : W ≤ T.lo
  close : Close e R T .id
  out : 𝓢.G (closedRow 𝓢 D Y) R.hi ≤ e
  onto : 𝓢.G R.hi (closedRow 𝓢 D Y ⊔ R.lo) ≤ e
  sound : 𝓢.G (closedRow 𝓢 D Z') T.lo ≤ e
  complete : 𝓢.G (closedRow 𝓢 D Y ⊓ T.lo) (W ⊔ closedRow 𝓢 D Z) ≤ e

variable [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α] {list : Option α → Terms X X'} {g : Deg H} {U : P' → ℝ} {t : ℝ} [Fintype ι] {π : Lined ι X X'}
  {Λ₀ Λ Λ' : Degrees K Ψ} {δ : π.link.Lowering S Λ₀} (s : Script list δ n (t • g) U)

def share : ℝ≥0 := s.b.n * ‖s.b.e‖₊

omit [Fintype α] [DecidableEq α] in
theorem share_eq : .ofReal (s.b.n * ‖s.b.e‖) = (share s : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := share s)

variable (ε) in
structure ArePlain (Y : Block α → Submodule 𝓢.R 𝓢.N) (Y' Z' : Submodule 𝓢.R 𝓢.N) : Prop where
  full (k) : S.IsFull (Y k) ∧ 𝓢.G (s.plain 𝓢 (Y k)) ⊥ ≠ ∞
  last : S.IsFull Z' ∧ 𝓢.G (s.plain 𝓢 Z') ⊥ ≠ ∞
  sub : Y .sub ≤ Y .main ⊓ Z'
  top : ∀ k ≠ .top, S.times (secs X' (s.a • U)) (Y k) ≤ Y .top
  filled (k) : unfilled s.b (Y k) ≤ ε
  lifts (r) : letI den := s.b.poly 𝓢 (0, r) (2, r) (s.lists s.q.den); letI R := ⨆ a, (s.plain 𝓢 (Y (.rel a))).map (s.b.poly 𝓢 (1, r) (2, r) (s.lists (s.rel (some a))))
    𝓢.G (s.plain 𝓢 (Y .main) ⊓ (R ⊔ s.plain 𝓢 Y').comap den) (R.comap den ⊔ s.plain 𝓢 Z') ≤ ε

variable {𝓢 s} {Y : Block α → Submodule 𝓢.R 𝓢.N} {Y' Z Z' : Submodule 𝓢.R 𝓢.N}

variable (ε s Y Y' Z') in
structure IsNear (W : Words.Pair (Block α → 𝓢.N) (valuesOf 𝓢)) (V : Submodule 𝓢.R 𝓢.N) : Prop where
  sends (b) : Sends W W (formula (𝒱 := valuesOf 𝓢) (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·) b)
  le : .pi .univ Y ≤ W.hi
  fills : length (valuesOf 𝓢) W.hi (.pi .univ Y ⊔ W.lo) ≤ ε
  pure : length (valuesOf 𝓢) (.pi .univ (s.plain 𝓢 <| Y ·) ⊓ W.lo) (Y'.comap (.proj (φ := fun _ => 𝓢.N) Block.top)) ≤ ε
  finite : length (valuesOf 𝓢) V ⊥ ≠ ∞
  steady : length (valuesOf 𝓢) V (Y .main ⊔ W.lo.comap (.single 𝓢.R (fun _ => 𝓢.N) Block.main)) ≤ ε
  dead : length (valuesOf 𝓢) (V ⊓ W.lo.comap (.single 𝓢.R (fun _ => 𝓢.N) Block.main)) Z' ≤ ε

theorem ArePlain.into (h : ArePlain ε 𝓢 s Y Y' Z') (k : Block α) (u : Fin 6) (ne : k ≠ .top) (l : u ≤ 1) (o) : s.plain 𝓢 (Y k) ≤ (s.plain 𝓢 (Y .top)).comap (s.onRows 𝓢 u o) := by
  refine (mapsInto _ _).sum_mem fun r _ => list_sum_mem <| List.forall_mem_map.2 fun p m v i => mem_word (s.b.frame.mem (s.mem_at l _ r p m)) ?_
  replace m := List.mem_map.1 m
  obtain ⟨p, m, rfl⟩ := m
  exact s.b.frame.isRing.natural (φ' := s.b.base 𝓢) (s.b.wild 𝓢 _) (s.countable.image even) (Set.disjoint_left.2 fun _ m => s.off disjoint_bot_left (.inl m))
    (fun _ _ l => LinearMap.congr_fun (s.b.commute_wild 𝓢 (l.apart (lies_move even (s.mem _ p m).2.2) disjoint_compl_left)).symm) Set.countable_empty bot_le
    (s.b.isFull 𝓢 (h.full k).1) (h.full k).2 (fun _ i => h.top k ne (s.b.wild_mem 𝓢 (s.mem _ p m).2.1 i)) i

variable {fl : Flow X Λ t} {κ : X.k →ₒ K} (k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d) (k' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d)
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x) (real : s.IsTrue κ) {i j : Fin (4 * n + 1)} {x : X.self.Fn}

local notation "𝐅" => Script.frame s k fl k'
local notation "𝐦" => RingHom.comp φ (moveHom (evenMap even))

variable (s fl φ) in
def Follows (i j : Fin (4 * n + 1)) (x : X.self.Fn) (a : Ψ) : Prop := (∀ u ≤ 1, ∀ o, Commute (s.onRows 𝓢 u o) (𝐦 a)) ∧
  ∀ r v p, s.b.coord 𝓢 ((0, r), p) (𝐦 a v) = if r = j then moveHom s.b.J (S.x (π.link.fn (ev (fl.φ x)))) • s.b.coord 𝓢 ((0, i), p) v else 0

variable (s fl φ) in
structure IsScalar (z : X.self.Fn) (y : Ψ) : Prop where
  central : y ∈ Submonoid.center Ψ
  act (v w x) : (𝐅).act v w (x * z) = (𝐅).act v w x * y
  comm (u o) : Commute (s.onRows 𝓢 u o) (φ y)
  coord (p v) : s.b.coord 𝓢 p (φ y v) = moveHom s.b.J (S.x (π.link.fn (ev (fl.φ z)))) • s.b.coord 𝓢 p v

include acts

theorem act_eq (m : x ∈ sectionsOfDegree X H (centred n g j - centred n g i)) : 𝐦 ((𝐅).act i j x) = ∑ k, s.b.base 𝓢 (s.b.act (k, i) (k, j) (ev (fl.φ x))) := by
  rw [RingHom.comp_apply, moveHom_apply, move_act _ m, ← map_sum]
  exact (acts _).trans (congrArg _ ((congrArg _ (map_move even _ (map_smul fl.φ) x)).trans (sumFrame_act ..)))

include real in
theorem follows (m : x ∈ sectionsOfDegree X H (centred n g j - centred n g i)) : Follows s fl φ i j x ((𝐅).act i j x) := by
  obtain ⟨γ, copy⟩ := exists_move_eq even (fl.φ x)
  have mem k : ev (fl.φ x) ∈ secs X (twists n s.D (t • g) (k, j) - twists n s.D (t • g) (k, i)) := by
    rw [twists_sub]; exact Set.mem_of_eq_of_mem copy (smul_mem_sections₃ γ ((fl.mem_iff Flow.centred_smul).2 m))
  rw [Follows, act_eq k k' acts m]
  refine ⟨fun u l o => commute_onTwist (𝓢 := 𝓢) s.b mem (s.mem_at l _) <| List.forall_mem_map.2 fun p m => ⟨Subquotient₃.commute_ev (s.mem _ p m).1.2 _, fun k =>
    ((real.lies (mem k) (lies_move even (Nominal.lies _))).mono (s.off (s.aside.symm.mono_left (Set.image_subset_range ..)))).apart (lies_move even (s.mem _ p m).2.2) disjoint_compl_left⟩, fun r v p => ?_⟩
  rw [LinearMap.sum_apply, map_sum, moveHom_apply, ← map_move _ _ (map_smul S.x), ← map_move _ _ (map_smul π.link.fn)]
  by_cases e : r = j <;> simp [s.b.coord_act 𝓢 (mem _), e]

include real in
theorem follows_wide {Z : Set X.self.Fn} (scalar : ∀ z ∈ Z, ∃ y, IsScalar s fl k k' φ z y) (m : x ∈ AddSubgroup.closure (.image2 (· * ·) (sectionsOfDegree X H (centred n g j - centred n g i)) Z)) :
    Follows s fl φ i j x ((𝐅).act i j x) := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨x, a, z, b, rfl⟩ := m
    obtain ⟨⟨y, h⟩, comm, eq⟩ := And.intro (scalar z b) (follows k k' acts real a)
    rw [Follows, h.act, (𝐦).map_mul, show 𝐦 y = φ y from congrArg φ (move_central h.central _)]
    exact ⟨fun u l o => (comm u l o).mul_right (h.comm u o), fun r v p => by rw [Module.End.mul_apply, eq, h.coord]; simp only [map_mul, mul_smul]⟩
  | zero => simp only [Follows, map_zero]; simp
  | add _ _ _ _ a b =>
    simp only [Follows, map_add, LinearMap.add_apply, a.2, b.2, add_smul]; exact ⟨fun u l o => (a.1 u l o).add_right (b.1 u l o), fun _ _ _ => by split_ifs <;> simp⟩
  | neg _ _ a => simp only [Follows, map_neg, LinearMap.neg_apply, a.2, neg_smul]; exact ⟨fun u l o => (a.1 u l o).neg_right, fun _ _ _ => by split_ifs <;> simp⟩

variable {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {p : S.Rule} {θ : X.self.Cˣ} (blur : IsBlur π.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J (entries s.q ∪ entries p))
  (undo : ∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S π.link θ) (moveHom s.b.J x) x) (same : 𝓢.G = length (valuesOf 𝓢)) (plain : ArePlain ε 𝓢 s Y Y' Z')
  (rel : ∀ a, Y (.rel a) = Z) (finds : s.Finds 𝓢 p (Y .main) Z e) {W : Words.Pair (Block α → 𝓢.N) (valuesOf 𝓢)} {V : Submodule 𝓢.R 𝓢.N} (near : IsNear ε s Y Y' Z' W V)
variable {a b : Deg H}

local notation "𝐃" => (twists n (Script.D s) (t • g) (0, j) + 0) ∘ Link.fst (Lined.link π)
local notation "𝐬" => solutions (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) (𝐦 (Degrees.Frame.act 𝐅 j j 1)) (fun a => Script.onRows s 𝓢 1 (some a))

theorem solves_eq (Y Z) : 𝐬 Y Z = ((⨆ a, (Y (.rel a)).map (s.b.poly 𝓢 (1, j) (2, j) (s.lists (s.rel (some a))))) ⊔ Z).comap (s.b.poly 𝓢 (0, j) (2, j) (s.lists s.q.den)) := by
  have row {u} (l : u ≤ 1) o : 𝐦 ((𝐅).act j j 1) * s.onRows 𝓢 u o = s.b.poly 𝓢 (u, j) (2, j) (s.lists (s.rel o)) := by
    rw [act_eq k k' acts (one_mem_secs_of_nonneg (by simp)), map_one, map_one]; exact row_onTwist s.b (s.mem_at l _) j
  simp only [solutions, row le_rfl, row (u := 0) (by decide), s.eq.1]

include real same plain near in
theorem nulls_near : length (valuesOf 𝓢) (Y .main ⊓ nulls W (s.onRows 𝓢 0 none) (𝐦 ((𝐅).act j j 1)) (s.onRows 𝓢 1 <| some ·))
    (s.plain 𝓢 (Y .main) ⊓ 𝐬 (s.plain 𝓢 <| Y ·) (s.plain 𝓢 Y') ⊔ s.plain 𝓢 (Y .sub)) ≤ ↑(0 + 2 * ε) := by
  have one : 1 ∈ sectionsOfDegree X H (centred n g j - centred n g j) := one_mem_secs_of_nonneg (by simp)
  have cut Z : s.plain 𝓢 Z ≤ (s.plain 𝓢 Z).comap (𝐦 ((𝐅).act j j 1)) := by
    rw [act_eq k k' acts one, map_one, map_one, ← map_sum]; exact fun _ => mem_word (sum_mem fun k _ => s.b.frame.mem (one_mem_secs_of_nonneg (by simp)))
  refine le_trans (Gauge.mono_left _ ?_) (nulls_le_of (𝒱 := valuesOf 𝓢) (G := (s.plain 𝓢 <| Y ·)) (G' := fun | .top => s.plain 𝓢 Y' | _ => ⊤) (e := 0) (fun k => same ▸ (plain.full k).2)
    ((Gauge.anti_right _ ?_).trans near.fills) ((Gauge.anti_right _ fun v m k _ => ?_).trans near.pure) near.sends (word_mono le_rfl (plain.sub.trans inf_le_left))
    ⟨plain.into .main 0 nofun (by decide) _, fun a => plain.into (.rel a) 1 nofun le_rfl _⟩ (cut _) (cut _) ((follows k k' acts real one).1 0 (by decide) _)
    (fun x => ?_) le_sup_right (Gauge.eq_zero _ le_sup_left).le)
  · exact inf_le_inf_right _ le_word
  · exact sup_le_sup_right (Submodule.pi_mono fun _ _ => le_word) _
  · cases k; case top => exact le_word (Z := Y') m
    all_goals exact Submodule.mem_top
  rw [← Module.End.mul_apply, ← (𝐦).map_mul, (𝐅).mul _ _ one, one_mul]

omit acts in
include blur undo in
theorem gauge_rows {V} (stable : IsStable π.link 𝓢 (entries s.q ∪ entries p) V) (fin : 𝓢.G (closedRow 𝓢 𝐃 Z) ⊥ ≠ ∞) (l : 𝓢.G (closedRow 𝓢 𝐃 Z) V ≤ e) :
    𝓢.G (s.b.rows 𝓢 Z) (s.b.pull 𝓢 θ (0, j) V) ≤ ↑(share s * e) := by
  have := s.b.gauge_pull_le 𝓢 blur.countable undo (fun a _ => shut_le_comap_act_cst 𝓢 a _ Z) (W' := _ ⊓ V) (fun a m => inf_le_inf (shut_le_comap_act_cst 𝓢 a _ Z) (stable a m)) inf_le_left fin (0, j)
  rw [← s.b.rank, share_eq, Gauge.self_inf] at this
  refine le_trans (𝓢.G.mono ?_ ?_) (this.trans (mul_le_mul_right l _))
  exacts [le_iInf fun i _ x => shut_le_comap_act_cst 𝓢 _ _ _ ((Submodule.mem_iInf _).1 x (_, i)), s.b.pull_mono 𝓢 inf_le_right]

section
variable (h : Estimates e 𝓢 ((twists n s.D (t • g) (0, j) + 0) ∘ π.link.fst) (kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row a) (M.row b))
include blur undo plain rel finds h

theorem sound_le {O} (dead : 𝓢.G O Z' ≤ ε) : 𝓢.G (s.plain 𝓢 (Y .main) ⊓ 𝐬 (s.plain 𝓢 <| Y ·) (s.plain 𝓢 Y') ⊔ s.plain 𝓢 (Y .sub) ⊔ O) (s.b.pull 𝓢 θ (0, j) (M.row b).lo) ≤ ↑(ε + ε + share s * e) := by
  have outer := s.b.word_le_iInf_comap_shut 𝓢 plain.last.1 plain.last.2
  rw [solves_eq k k' acts]
  refine via (V := s.b.rows 𝓢 Z' ⊔ s.b.pull 𝓢 θ (0, j) (M.row b).lo) ((𝓢.G.sup_le_add ..).trans (add_le_add ((𝓢.G.sup_le_add ..).trans
    (add_le_of_le_of_nonpos ((𝓢.G.anti_right (sup_le (le_sup_of_le_right ?_) (le_sup_of_le_left outer))).trans (plain.lifts j))
      (𝓢.G.eq_zero (le_sup_of_le_left ((word_mono le_rfl (plain.sub.trans inf_le_right)).trans outer))).le)) ((𝓢.G.anti_right (le_sup_of_le_left (le_word.trans outer))).trans dead)))
    ((𝓢.G.sup_self ..).trans_le (gauge_rows blur undo (fun _ k => (blur.stable b k).lo) h.finite.2 h.sound))
  exact le_trans (comap_mono (iSup_le fun a => le_iSup₂_of_le _ (s.eq.2.ge ⟨a, rfl⟩)
    (Submodule.map_mono ((s.b.word_le_iInf_comap_shut 𝓢 (plain.full _).1 (plain.full _).2).trans (congrArg (s.b.rows 𝓢) (rel a)).le)))) ((finds j θ undo).1.trans (s.b.pull_mono 𝓢 h.le))

include same in
theorem complete_le : 𝓢.G (Y .main ⊓ s.b.pull 𝓢 θ (0, j) (M.row b).lo) (𝐬 Y ⊥ ⊔ Y .sub) ≤ ↑(share s * e + ε + (share s * e + 0)) := by
  have inside : Y .main ≤ s.b.rows 𝓢 (Y .main) := le_word.trans (s.b.word_le_iInf_comap_shut 𝓢 (plain.full _).1 (plain.full _).2)
  rw [solves_eq k k' acts]
  refine (𝓢.G.mono_left (inf_le_inf_right _ inside)).trans (via ((gauge_ker _ blur undo _ same (isStable_kernel _ (.inr (.inl rfl)) fun _ m => .inr (.inr m))
    ((plain.sub.trans inf_le_left).trans inside) h.finite.1).trans (add_le_add (mul_le_mul' (share_eq s).le h.complete) (plain.filled _)))
    (via_sup ((𝓢.G.anti_right (comap_mono (le_sup_of_le_left ?_))).trans ((finds j θ undo).2.trans_eq (congrArg (· * _) (share_eq s)))) (via_le le_rfl)))
  rw [s.eq.2, iSup_range]; exact iSup_mono fun a => Submodule.map_mono (rel a).ge

include real same near in
set_option maxHeartbeats 400000 in
theorem reveals (le : a.1 ≤ b.1) (keeps : Sends W W ((𝐦 ((𝐅).act j j 1)).compLeft _)) : letI M' := blur.corner undo s.b.off s.b.n
    Reveals W (s.onRows 𝓢 0 none) (𝐦 ((𝐅).act j j 1)) (s.onRows 𝓢 1 <| some ·) (Y .main) V (Subquotient₃.coords 𝓢 s.b (0, j)) (M'.row a) (M'.row b) (4 * ε + 2 * (share s * e)) := by
  have pull : ((blur.corner undo s.b.off s.b.n).row b).lo.comap (Subquotient₃.coords 𝓢 s.b (0, j)) = s.b.pull 𝓢 θ (0, j) (M.row b).lo :=
    le_antisymm (le_iInf fun i _ m => m i trivial) fun _ m i _ => (Submodule.mem_iInf _).1 m i
  have comm := (follows k k' acts real (i := j) (j := j) (one_mem_secs_of_nonneg (by simp))).1
  have close := h.close.alike (κ := share s) (M' := blur.corner undo s.b.off s.b.n) le fun _ _ => blur.rank_corner undo s.b.off s.b.n
  have := ε.coe_nonneg; have := mul_nonneg (share s).coe_nonneg e.coe_nonneg
  refine ⟨⟨close.1, worse close.le⟩, ?_, ?_, ?_, ?_⟩
  · rw [← same]
    refine le_trans (𝓢.G.mono ?_ fun x m i _ => ?_) (worse (gauge_rows blur undo (fun _ k => (blur.stable a k).hi) h.finite.1 h.out))
    exacts [le_word.trans (s.b.word_le_iInf_comap_shut 𝓢 (plain.full _).1 (plain.full _).2), ⟨_, (Submodule.mem_iInf _).1 m i, s.b.cut_coord ..⟩]
  · rw [← same]; exact worse (e := share s * e + ε) ((gauge_onto _ blur undo _ same).trans (add_le_add (mul_le_mul' (share_eq s).le h.onto) (plain.filled _)))
  · have last := sound_le k k' acts blur undo plain rel finds h (same.symm ▸ near.dead)
    rw [same] at last; rw [pull]
    exact worse (via ((length_sup _).trans (nulls_near k k' acts real same plain near)) last)
  refine (Gauge.anti_right _ (le_sup_left.trans (le_nulls near.le keeps (near.sends _)
    ((Block.sub.commute (comm 0 (by decide) _)).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute (comm 1 le_rfl _)))))).trans ?_
  rw [pull, ← same]; exact worse (complete_le k k' acts blur undo same plain rel finds h)

end

include real same plain rel finds near

variable [Nonempty P] [DecidableEq ι] [NeZero d'] {f : Line.Product ι X X'} {H' : (Summit.convex P').Convex} {fits : f.lines.Fits H H'} {h : Deg H'}
  {deg : Fin (4 * n + 1) → Deg H} {F : Λ'.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n' deg (fits.mid h) F) {ψ : Ψ →+* Module.End 𝓢.R (Block α → 𝓢.N)}

set_option maxHeartbeats 600000 in
theorem codes_of_isWord (act : F.act = (𝐅).act) (follows : ∀ ⦃v w x⦄, x ∈ sectionsOfDegree X H (deg w - deg v) → Follows s fl φ v w x (F.act v w x)) (eq : ∀ x, ψ x = (𝐦 x).compLeft _)
    (word : IsWord (𝒱 := valuesOf 𝓢) F ψ W) (le : L ≤ n') (wide : V = Far.times 𝐦 F.ring (Y .main)) (rows : ∀ j ∈ Icc 1 L, ∃ b : Deg H, (fits.mid (j • h)).1 ≤ b.1 ∧
      Estimates e 𝓢 ((twists n s.D (t • g) (0, ρ.row j) + 0) ∘ π.link.fst) (kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row (fits.mid (j • h))) (M.row b)) (ξ) :
    letI y := formula (𝒱 := valuesOf 𝓢) (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·); letI e := 4 * ε + 2 * (share s * e)
    Nonempty (Codes (𝒱 := valuesOf 𝓢) ρ ψ W ∅ ξ L (ε + e + e + L * e) (W.hi.map (y false)) (W.hi.map (y true) ⊔ W.hi.map (y false)) (blur.corner undo s.b.off s.b.n)) := by
  subst wide
  have one v := one_sec ρ (deg v)
  refine codes_of_blocks (𝒱 := valuesOf 𝓢) (φ := 𝐦) near.fills eq word le near.sends ⟨le_times F.ring.one_mem, Far.times_le.2 fun x m v i => ?_⟩ near.finite near.steady (fun v => Subquotient₃.coords 𝓢 s.b (0, v))
    (fun _ _ _ m => ⟨Far.times_le.1 (times_times fun _ a _ => F.ring.mul_mem a) _ (F.mem m), (follows m).1 0 (by decide) _, fun _ => (follows m).1 1 le_rfl _,
      fun v => funext fun p => ((follows m).2 _ v p).trans (ite_eq_left rfl)⟩) (fun {r w} v x u ne => funext fun p => ?_)
    (fun j m => let ⟨_, l, h⟩ := rows j m; ⟨_, act ▸ reveals k k' acts real blur undo same plain rel finds near h l (eq _ ▸ act ▸ word.keeps (F.mem (one _)))⟩) ξ
  · exact Set.mem_of_eq_of_mem (s := W.hi.carrier) (by rw [eq]; exact Pi.single_op (fun _ => 𝐦 x) (fun _ => map_zero _) _ v)
      ((word.keeps m).hi (near.le (Submodule.le_comap_single_pi (i := .main) _ i)))
  have := (follows (one r)).2 r (𝐦 (F.act v w x) u) p
  rw [← Module.End.mul_apply, ← map_mul, F.orth _ _ _ _ ne] at this
  simp only [map_zero, map_one, one_smul, ite_true] at this
  exact this.symm.trans (map_zero _)

end FormsAsCovers.Summit.Far.Wide

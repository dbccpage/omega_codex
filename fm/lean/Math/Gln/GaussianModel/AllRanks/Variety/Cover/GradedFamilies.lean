import Gln.GaussianModel.AllRanks.Variety.Amalgam
import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators
import Gln.GaussianModel.AllRanks.Variety.Rays
import Gln.GaussianModel.AllRanks.Volume.SectionModule

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open Volume (Counter Monos Apt single)
open Toric (points lin)
open scoped Pointwise Volume

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {d : ℕ}
  {Y : Numbers E d} {Λ Λ' θ ε : ℝ} {B B' W : I → Finset F} {D D' : Set E} {Q : Val E → ℝ}

theorem excess_add_le {c : ℝ} (p : 0 < Λ) (q : 0 < c) (S T : Set F) :
    excess K Λ S T + c * excess K (Λ * c) T ∅ ≤ (c + 1) * excess K (Λ * c) (T ∪ S) ∅ := by
  refine (div_le_iff₀' (by positivity)).1 (le_excess fun y r z h => (div_le_iff₀' (by positivity)).2 ?_)
  rw [Submodule.span_union, Rk.sup_left, Submodule.span_empty, bot_sup_eq] at h
  obtain ⟨f, g⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (by simp) h)
  replace h := ENNReal.toReal_add f g ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have a : excess K Λ S T ≤ (Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y)).toReal / Λ + ‖y‖ := excess_le (by positivity) (by simp [mul_div_cancel₀, p.ne', g])
  have b : excess K (Λ * c) T ∅ ≤ (Rk (span Kᵐᵒᵖ T) (ideal K y)).toReal / (Λ * c) + ‖y‖ := excess_le (by positivity) (by simp [mul_div_cancel₀, p.ne', q.ne', f])
  grw [a, b]; field_simp; nlinarith

theorem excess_tens_card {α : Type} (s : Finset α) (f : α → F) (S T : Set F) : excess K (Λ * s.card) (tens (f '' s) S) (tens (f '' s) T) ≤ excess K Λ S T := by
  rw [excess_comm]
  refine le_excess fun y r p h => (excess_tens_le_of (y' := 0) p zero_le_one s.card.cast_nonneg h ?_).trans (by simp)
  rw [image_eq_range, Submodule.span_range_eq_iSup]
  exact (Rk.iSup_le_sum ..).trans ((Finset.sum_le_sum fun _ _ => Rk_span_le ..).trans (by simp))

theorem union_tens (S S' T : Set F) : tens (S ∪ S') T = tens S T ∪ tens S' T := by simp only [tens_eq, image2_union_left]

def familyProduct (B B' : I → Finset F) : I → Finset F := (fun n => (B n).image ev) * fun n => (B' n).image od

@[simp] theorem coe_familyProduct (n) : (familyProduct B B' n : Set F) = tens (B n : Set F) (B' n) := by simp [familyProduct, tens]

theorem exists_familyProduct (B B' : I → Finset F) : ∃ g h : I → 𝔖, Apt (g • B) (h • B') ∧ familyProduct B B' = g • B * h • B' := by
  have k J (B : I → Finset F) : ∃ g : I → 𝔖, g • B = fun n => (B n).image (move J) := by
    choose g e using fun n => exists_move_on J (B n).countable_toSet
    exact ⟨g, funext fun n => (Finset.image_congr (e n)).symm⟩
  obtain ⟨g, a⟩ := k GaussianFoundations.TestsBoundedBy.even B
  obtain ⟨h, b⟩ := k GaussianFoundations.TestsBoundedBy.odd B'
  refine ⟨g, h, ?_⟩
  rw [a, b]
  exact ⟨⟨fun n => Finset.forall_mem_image.2 fun _ _ => Finset.forall_mem_image.2 fun _ _ => evenEmbedding_apart_oddEmbedding ..⟩, rfl⟩

theorem mono_move {φ a} (h : 𝓜.Mono φ a) (J) : 𝓜.Mono φ fun n => move J (a n) := by
  choose g e using fun n => exists_move_eq J (a n)
  rw [funext e]; exact 𝓜.copy h g

theorem below_familyProduct (a : 𝓜.Below B D) (b : 𝓜.Below B' D') : 𝓜.Below (familyProduct B B') (D + D') :=
  let ⟨g, h, p, e⟩ := exists_familyProduct B B'; e ▸ (a.copy g).mul (b.copy h) p

theorem above_familyProduct (a : 𝓜.Above B D) (b : 𝓜.Above B' D') : 𝓜.Above (familyProduct B B') (D + D') :=
  let ⟨g, h, p, e⟩ := exists_familyProduct B B'; e ▸ (a.copy g).mul (b.copy h) p

variable (I F) in
structure Term where
  n : I
  P : Finset F
  κ : ℕ
  pos : 0 < κ

variable (𝓜 Y) in
structure Cover where
  hasMult {Q : Val E → ℝ} {W : I → Finset F} : IsPolytope Q → 𝓜.Fills W (points Q) → 𝓒.HasMult W (Volume.vol Y Q)
  fill {Q : Val E → ℝ} : IsPolytope Q → ∃ W, 𝓜.Fills W (points Q)
  𝔏 : Ultrafilter (Term F I)
  tendsto : Tendsto Term.n (𝔏 : Filter (Term F I)) 𝒰
  reads (M : I → Finset F) {Λ : ℝ} : 0 < Λ → Tendsto (fun j : Term F I => excess K (j.κ * Λ) (tens (M j.n : Set F) j.P) ∅) 𝔏 (𝓝 (𝓒.tail M Λ))
  u : E → I → F
  mono (φ) : 𝓜.Mono φ (u φ)
  u_zero : u 0 = 1
  G : Type
  [field : OpField G]
  [consts : Consts K G]
  [consts' : Consts F G]
  [points : HasPoints K G]
  x : AddChar E G
  tower (a) : emb F G (emb K F a) = emb K G a
  scalar (g : 𝔖) (φ) : g • x φ = x φ
  free (S : Finset E) (a : E → F) (y : G) :
    .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖

namespace Cover

attribute [instance] field consts consts' points

variable (c : Cover 𝓜 Y) {A A' T T' : I → Set c.G} {S S' : Set E}

local notation "ι" => emb F c.G

@[simp] theorem ev_x (φ : E) : ev (c.x φ) = c.x φ := let ⟨_, e⟩ := exists_move_eq _ (c.x φ); e.trans (c.scalar ..)

@[simp] theorem oddEmbedding_cover_scalar (φ : E) : od (c.x φ) = c.x φ := let ⟨_, e⟩ := exists_move_eq _ (c.x φ); e.trans (c.scalar ..)

theorem commute_x (φ : E) (s : c.G) : Commute (c.x φ) s := (Apart.of_fixed (c.scalar · φ)).commute

theorem excess_emb_le (S T : Set F) : excess K Λ (ι '' S) (ι '' T) ≤ excess K Λ S T := excess_image_le (.id K) (ι).toRingHom c.tower S T

def ex (Λ : ℝ) (A T : I → Set c.G) : ℝ := limUnder (c.𝔏 : Filter (Term F I)) fun j => excess K (j.κ * Λ) (tens (A j.n) (ι '' j.P)) (tens (T j.n) (ι '' j.P))

theorem tendsto_ex (Λ A T) : Tendsto (fun j : Term F I => excess K (j.κ * Λ) (tens (A j.n) (ι '' j.P)) (tens (T j.n) (ι '' j.P))) c.𝔏 (𝓝 (c.ex Λ A T)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (c.𝔏.map _)
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => by simp))).imp fun _ => And.right

theorem ex_mono (l : Λ' ≤ Λ) (a : A ≤ A') (b : T' ≤ T) : c.ex Λ A T ≤ c.ex Λ' A' T' :=
  le_of_tendsto_of_tendsto' (c.tendsto_ex ..) (c.tendsto_ex ..) fun j => by gcongr; exacts [a _, b _]

theorem ex_triangle (A A' T) : c.ex Λ A T ≤ c.ex Λ A A' + c.ex Λ A' T :=
  le_of_tendsto_of_tendsto' (c.tendsto_ex ..) ((c.tendsto_ex ..).add (c.tendsto_ex ..)) fun _ => excess_triangle ..

theorem ex_le_sum {β : Type} [Fintype β] (B : β → I → Set c.G) (h : ∀ n, A n ⊆ ⋃ b, B b n) : c.ex Λ A T ≤ ∑ b, c.ex Λ (B b) T :=
  le_of_tendsto_of_tendsto' (c.tendsto_ex ..) (tendsto_finsetSum _ fun _ _ => c.tendsto_ex ..) fun j => by
    grw [← excess_iUnion, h]; simp only [tens_eq, image2_iUnion_left, le_rfl]

theorem ex_le_mul {a} (l : 1 ≤ a) : c.ex Λ A T ≤ a * c.ex (Λ * a) A T :=
  le_of_tendsto_of_tendsto' (c.tendsto_ex ..) ((c.tendsto_ex ..).const_mul a) fun j => mul_assoc (j.κ : ℝ) Λ a ▸ excess_le_mul l

theorem ex_lmul (s : c.G) (A T) : c.ex Λ (fun n => (s * ·) '' A n) (fun n => (s * ·) '' T n) ≤ c.ex Λ A T :=
  le_of_tendsto_of_tendsto' (c.tendsto_ex ..) (c.tendsto_ex ..) fun j => by
    grw [← excess_lmul (ev s) (tens (A j.n) _)]; simp only [tens_eq, image_image2, image2_image_left, map_mul, mul_assoc, le_rfl]

def gr (k : E) (B : I → Finset F) (n : I) : Set c.G := (c.x k * ·) '' (ι '' B n)

theorem tens_gr (k l n) : tens (c.gr k B n) (c.gr l B' n) = c.gr (k + l) (familyProduct B B') n := by
  simp only [gr, coe_familyProduct, tens_eq, image_image2, image2_image_left, image2_image_right]
  exact image2_congr' fun _ _ => by simpa [AddChar.map_add_eq_mul] using (c.commute_x l _).symm.mul_mul_mul_comm ..

def Graded (A : I → Set c.G) (D S : Set E) : Prop := ∃ (β : Type) (_ : Fintype β) (k : β → E) (B : β → I → Finset F),
  (∀ b, k b ∈ S ∧ 𝓜.Below (B b) {φ | k b + φ ∈ D}) ∧ ∀ n, A n ⊆ ⋃ b, c.gr (k b) (B b) n

def Full (A : I → Set c.G) (D S : Set E) : Prop :=
  ∀ k ∈ S, ∃ B Q, IsPolytope Q ∧ 𝓜.Below B (Toric.points Q) ∧ 𝓜.Above B {φ | k + φ ∈ D} ∧ c.gr k B ≤ A

variable {c}

theorem Graded.finite (h : c.Graded A D S) (n) : (A n).Finite :=
  let ⟨_, _, _, _, _, s⟩ := h; (finite_iUnion fun _ => ((Finset.finite_toSet _).image _).image _).subset (s n)

theorem Graded.mono (h : c.Graded A D S) (a : A' ≤ A) (b : D ⊆ D') (l : S ⊆ S') : c.Graded A' D' S' :=
  let ⟨β, _, k, B, m, s⟩ := h; ⟨β, ‹_›, k, B, fun i => ⟨l (m i).1, (m i).2.mono fun _ m => b m⟩, fun n => (a n).trans (s n)⟩

theorem Graded.tens (h : c.Graded A D S) (h' : c.Graded A' D' S') : c.Graded (fun n => tens (A n) (A' n)) (D + D') (S + S') := by
  obtain ⟨β, _, k, B, m, s⟩ := h
  obtain ⟨β', _, k', B', m', s'⟩ := h'
  refine ⟨β × β', inferInstance, _, _, fun b => ⟨add_mem_add (m b.1).1 (m' b.2).1, (below_familyProduct (m b.1).2 (m' b.2).2).mono ?_⟩, fun n => tens_subset.2 fun a i b j => ?_⟩
  · exact add_subset_iff.2 fun _ i _ j => ⟨_, i, _, j, add_add_add_comm ..⟩
  obtain ⟨p, i⟩ := mem_iUnion.1 (s n i)
  obtain ⟨q, j⟩ := mem_iUnion.1 (s' n j)
  exact mem_iUnion.2 ⟨(p, q), (c.tens_gr ..).le (mul_mem_tens i j)⟩

theorem Graded.x_mul (h : c.Graded A D S) {R : Set E} (f : R.Finite) : c.Graded (fun n => c.x '' R * A n) (R + D) (R + S) := by
  obtain ⟨β, _, k, B, m, s⟩ := h
  have := f.fintype
  refine ⟨R × β, inferInstance, _, _, fun b => ⟨add_mem_add b.1.2 (m b.2).1, (m b.2).2.mono fun _ i => ⟨_, b.1.2, _, i, (add_assoc ..).symm⟩⟩, ?_⟩
  rintro n _ ⟨_, ⟨φ, i, rfl⟩, a, j, rfl⟩
  obtain ⟨b, r, l, rfl⟩ := mem_iUnion.1 (s n j)
  exact mem_iUnion.2 ⟨(⟨φ, i⟩, b), r, l, by simp [AddChar.map_add_eq_mul, mul_assoc]⟩

theorem Full.tens (h : c.Full A D S) {m a} (u : 𝓜.Mono m a) : c.Full (fun n => tens {ι (a n)} (A n)) ({m} + D) S := fun k i => by
  obtain ⟨B, Q, p, l, g, s⟩ := h k i
  refine ⟨_, lin m + Q, by fun_prop, (below_familyProduct (Monos.Fills.of_mono u).1 l).mono ?_, fun φ j => above_familyProduct (Monos.Fills.of_mono u).2 g φ ?_, fun n => ?_⟩
  · rintro _ ⟨_, rfl, φ, j, rfl⟩ G; simpa using j G
  · simpa [add_left_comm] using j
  · rw [← zero_add k, ← tens_gr]; exact tens_mono (by simp [gr]) (s n)

theorem Full.one_tens (h : c.Full A D S) : c.Full (fun n => Variety.tens 1 (A n)) D S := by simpa [singleton_one] using h.tens 𝓜.one

theorem Graded.ex_le (h : c.Graded A D S) (f : c.Full T D S) (p : 0 < Λ) : c.ex Λ A T ≤ 0 := by
  obtain ⟨β, _, k, B, m, s⟩ := h
  refine (c.ex_le_sum _ s).trans (Finset.sum_nonpos fun b _ => ?_)
  obtain ⟨B', Q, q, l, g, s⟩ := f _ (m b).1
  obtain ⟨W, w⟩ := c.fill q
  refine (c.ex_mono le_rfl le_rfl s).trans <| (c.ex_lmul ..).trans <| ge_of_tendsto (tendsto_const_nhds (x := Volume.vol Y Q).div_atTop (tendsto_id.const_mul_atTop p)) <|
    (eventually_gt_atTop 0).mono fun a z => ?_
  have r := mul_pos p z
  have := le_of_tendsto_of_tendsto' ((c.tendsto_ex Λ (ι '' B b ·) (ι '' B' ·)).add ((c.reads B' r).const_mul a)) ((c.reads (B' ⊔ B b) r).const_mul (a + 1)) fun j => by
    grw [← image_tens, ← image_tens, excess_emb_le]
    simpa [union_tens, mul_assoc] using excess_add_le (K := K) (F := F) (mul_pos (Nat.cast_pos.2 j.pos) p) z (Variety.tens (B b j.n) j.P) (Variety.tens (B' j.n) j.P)
  grw [sup_comm, ((m b).2.sub g).le _ r] at this
  grw [id, ← min_le_left (Volume.vol Y Q) (Λ * a), ← c.hasMult q w _ r, mul_div_cancel_left₀ _ r.ne', ← (l.sub w.2).le.tail_le r]; linarith

variable (c) {s : Finset E}

def quots (S : Set E) (n : I) : Set c.G := (fun k => c.x k * ι (c.u (-k) n)) '' S

def Monomial (A : I → Set c.G) (S : Set E) : Prop := ∃ s : Set (E × (I → F)), s.Finite ∧ (∀ p ∈ s, p.1 ∈ S ∧ 𝓜.Mono (-p.1) p.2) ∧
  ∀ n, A n ⊆ (fun p => c.x p.1 * ι (p.2 n)) '' s

theorem monomial_quots (s : Finset E) : c.Monomial (c.quots s) s :=
  ⟨(fun k => (k, c.u (-k))) '' s, toFinite _, forall_mem_image.2 fun _ m => ⟨m, c.mono _⟩, fun _ => by rw [image_image]; rfl⟩

variable {c} in
theorem Monomial.graded (h : c.Monomial A S) : c.Graded A 0 S :=
  let ⟨s, f, m, l⟩ := h
  ⟨s, f.fintype, (·.1.1), (single ·.1.2), fun p => ⟨(m p p.2).1, .of_mono (m p p.2).2 (by simp)⟩, fun n _ i =>
    let ⟨p, i, e⟩ := l n i; mem_iUnion.2 ⟨⟨p, i⟩, by simp [gr, ← e]⟩⟩

def std (s : Finset E) (W : I → Finset F) (n : I) : Set c.G := tens (c.quots s n) (ι '' W n)

theorem graded_emb (h : 𝓜.Below W D) : c.Graded (ι '' W ·) D 0 := ⟨Unit, inferInstance, 0, fun _ => W, by simpa, by simp [gr, iUnion_const]⟩

theorem graded_std (s) (h : 𝓜.Below W D) : c.Graded (c.std s W) D s := by simpa using! (c.monomial_quots s).graded.tens (c.graded_emb h)

theorem full_std (s) (p : IsPolytope Q) (h : 𝓜.Fills W (Toric.points Q)) : c.Full (c.std s W) (Toric.points Q) s := fun k i => by
  have u := Monos.Fills.of_mono (c.mono (-k))
  refine ⟨_, lin (-k) + Q, by fun_prop, (below_familyProduct u.1 h.1).mono ?_, fun φ j => above_familyProduct u.2 h.2 φ (by simpa using j), fun n => ?_⟩
  · rintro _ ⟨_, rfl, φ, j, rfl⟩ G; simpa using j G
  · nth_rw 1 [← add_zero k, ← tens_gr]; exact tens_mono (by simpa [gr] using ⟨k, i, rfl⟩) (by simp [gr])

theorem one_le_quots (n) (l : Λ ≤ s.card) (p : 0 < Λ) : 1 ≤ excess F Λ (c.quots s n) ∅ := le_excess fun y r z h => by
  have u k : ‖c.u k n‖ = 1 := let ⟨_, _, a, b⟩ := 𝓜.inv (c.mono k); isUnit_iff_rank.1 (isUnit_iff_exists.2 ⟨_, congrFun a n, congrFun b n⟩)
  rw [Submodule.span_empty, bot_sup_eq] at h
  have := (c.free s (fun k => c.u (-k) n) y).trans (add_le_add h le_rfl)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  simp only [u, Finset.sum_const, nsmul_eq_mul] at this
  exact le_of_mul_le_mul_left (this.trans (by nlinarith)) (p.trans_le l)

theorem excess_std_le (n) (P : Set F) : excess K (Λ * s.card) (tens (c.std s W n) (ι '' P)) ∅ ≤ excess K Λ (tens (W n) P) ∅ := by
  simpa [std] using (excess_assoc (K := K) (Λ := Λ * s.card) (c.quots s n) (ι '' W n) (ι '' P) (c.quots s n) (ι '' ∅) (ι '' P)).trans_le <|
    (excess_tens_card ..).trans (by simpa [image_tens] using c.excess_emb_le (Λ := Λ) (tens (W n) P) ∅)

variable (q : IsPolytope Q) (w : 𝓜.Fills W (Toric.points Q))
include q w

theorem ex_std_le (s) (p : 0 < Λ) : Λ * c.ex Λ (c.std s W) ⊥ ≤ s.card * Volume.vol Y Q := by
  obtain rfl | n := s.eq_empty_or_nonempty
  · simp [ex, std, quots, excess_eq_zero, tendsto_const_nhds.limUnder_eq]
  have z : 0 < Λ / s.card := div_pos p (by simpa)
  grw [← min_le_left (Volume.vol Y Q) (Λ / s.card), ← c.hasMult q w _ z, ← mul_assoc, mul_div_cancel₀ _ (by simpa using n.ne_empty)]
  refine mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto' (c.tendsto_ex ..) (c.reads W z) fun j => le_trans ?_ (c.excess_std_le (s := s) ..)) p.le
  simp [mul_assoc, n.ne_empty]

theorem ex_boundary [DecidableEq E] {s' : Finset E} (h : c.Full T (Toric.points Q) s') (p : 0 < Λ) :
    Λ * c.ex Λ (fun n => tens 1 (c.std s W n)) T ≤ (s \ s').card * Volume.vol Y Q := by
  have a : c.Graded (fun n => tens 1 (c.std s W n)) (Toric.points Q) s := by
    simpa [singleton_one] using (c.graded_emb Monos.Fills.one.1).tens (c.graded_std s w.1)
  have b := c.ex_le_sum (Λ := Λ) (A := c.std s W) (T := T) (fun b : Bool => c.std (if b then s \ s' else s') W) fun n => tens_subset.2 <| by
    rintro _ ⟨k, i, rfl⟩ z j
    exact mem_iUnion.2 ⟨k ∉ s', mul_mem_tens ⟨k, by split <;> simp_all, rfl⟩ j⟩
  grw [← c.ex_std_le q w _ p, c.ex_triangle _ (c.std s W), a.ex_le (c.full_std s q w) p, b]
  simpa [p] using add_le_add (c.ex_mono le_rfl le_rfl bot_le) ((c.graded_std s' w.1).ex_le h p)

theorem one_le_ex_std (p : 0 < Λ) (l : Λ < s.card * Volume.vol Y Q) : 1 ≤ c.ex Λ (c.std s W) ⊥ := by
  have z := pos_of_mul_pos_right (p.trans l) (by simp)
  have n := pos_of_mul_pos_left (p.trans l) z.le
  have one : 𝓒.tail W (Volume.vol Y Q) = 1 := by simpa [z.ne'] using c.hasMult q w _ z
  refine (ge_of_tendsto' ((c.tendsto_ex Λ (c.std s W) ⊥).add (((c.reads W z).const_sub 1).div_const (1 - Λ / (s.card * Volume.vol Y Q)))) fun j => ?_).trans (by simp [one])
  refine (c.one_le_quots j.n le_rfl n).trans ((le_excess_tens c.tower (s.finite_toSet.image _) (finite_tens (W j.n).finite_toSet j.P.finite_toSet) n
    (mul_pos (Nat.cast_pos.2 j.pos) z) ⟨div_pos p (p.trans l), (div_lt_one (p.trans l)).2 l⟩).trans (add_le_add (le_of_eq ?_) le_rfl))
  have := excess_assoc (K := K) (Λ := j.κ * Λ) (c.quots s j.n) (ι '' W j.n) (ι '' j.P) ∅ ∅ ∅
  simp only [empty_tens, Pi.bot_apply, bot_eq_empty, std, image_tens] at this ⊢
  rw [this]; congr 1; field_simp

theorem ex_narrow {t : Set (E × F)} (f : t.Finite) (a : c.Graded A (Toric.points Q) S) (l : ∀ p ∈ t, {p.1} + S ⊆ s) (n : s.Nonempty)
    (h : ∀ᶠ j : Term F I in c.𝔏, excess K j.κ (tens (tens ((fun p => ev (c.u p.1 j.n) * od p.2) '' t) (W j.n)) j.P) (tens (tens 1 (W j.n)) j.P) ≤ θ) :
    c.ex s.card (fun n => tens (od '' ((fun p => c.x p.1 * ι p.2) '' t)) (A n)) (fun n => tens 1 (c.std s W n)) ≤ θ := by
  have := f.fintype
  refine (c.ex_triangle _ (fun n => tens (ι '' ((fun p => ev (c.u p.1 n) * od p.2) '' t)) (c.std s W n)) _).trans ((add_le_add ?_ ?_).trans (zero_add θ).le)
  · refine (c.ex_le_sum (fun (p : t) n => (ev (od (ι p.1.2)) * ·) '' (c.x '' {p.1.1} * tens (ι '' (1 : I → Finset F) n) (A n))) fun n => tens_subset.2 ?_).trans
      (Finset.sum_nonpos fun p _ => ?_)
    · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩ z i
      exact mem_iUnion.2 ⟨⟨p, m⟩, _, mul_mem_mul ⟨_, rfl, rfl⟩ (mul_mem_tens ⟨1, by simp, rfl⟩ i), by simp [mul_assoc, (c.commute_x ..).left_comm]⟩
    refine (c.ex_mono le_rfl le_rfl fun n => ?_).trans <| (c.ex_lmul ..).trans <|
      ((((c.graded_emb Monos.Fills.one.1).tens a).x_mul (finite_singleton p.1.1)).mono le_rfl (by simp) (by simpa using l p p.2)).ex_le
        ((c.full_std s q w).tens (a := fun n => ev (c.u p.1.1 n)) (mono_move (c.mono p.1.1) _)) (by simpa)
    refine image_subset_iff.2 (tens_subset.2 ?_)
    rintro _ rfl z i
    exact mem_tens.2 ⟨_, ⟨_, ⟨p, p.2, rfl⟩, rfl⟩, z, i, by simp [(commute_evenEmbedding_oddEmbedding (c.u ..) _).eq, mul_assoc]⟩
  refine le_of_tendsto (c.tendsto_ex ..) (h.mono fun j => le_trans ?_)
  rw [std, excess_comm, ← excess_assoc, excess_middle, excess_comm, ← excess_assoc, excess_comm]
  exact (excess_tens_card ..).trans (le_trans (by simp [image_tens, singleton_one]) (c.excess_emb_le ..))

theorem eventually_excess_graded_le_standard {H V} (h : IsPolytope H) (v : 𝓜.Fills V (Toric.points H)) (big : 0 < Volume.vol Y H) (a : c.Graded A D s)
    (l : D + Toric.points H ⊆ Toric.points Q) (p : 0 < ε) : ∀ᶠ j : Term F I in c.𝔏, ∀ Λ (R : Set F),
      excess K (Λ * s.card) (tens (A j.n) (ι '' R)) ∅ ≤ ε + excess K Λ (tens (tens (W j.n) j.P) R) ∅ := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (div_pos p three_pos)
  obtain ⟨θ, z, lt⟩ := exists_pos_mul_lt (div_pos p three_pos) (m + 1 + 1)
  have g := c.graded_std {0} v.1
  filter_upwards [(c.tendsto_ex ..).eventually_lt_const ((((a.tens g).mono le_rfl l (by simp)).ex_le (c.full_std s q w).one_tens (half_pos big)).trans_lt z),
    (c.tendsto_ex ..).eventually_const_le ((sub_lt_self 1 (div_pos p three_pos)).trans_le (c.one_le_ex_std (s := {0}) h v (half_pos big) (by simpa)))] with j e r Λ R
  rw [excess_assoc, one_tens] at e
  obtain ⟨σ, -, u, _, y, n, k⟩ := exists_unit_denominator (a.finite _) (finite_tens (g.finite _) (toFinite _))
    (finite_tens ((c.graded_std s w.1).finite _) (toFinite _)) (mul_pos (Nat.cast_pos.2 j.pos) (half_pos big)) e m.succ_pos
  refine (excess_le_of_denominator (a.finite _) u k _).trans (add_le_add ?_ ?_)
  · simp only [one_div, Nat.cast_succ, Pi.bot_apply, bot_eq_empty, empty_tens] at n small r; linarith
  have assoc {F : Type} [OpField F] [Consts K F] (Λ) (A B C : Set F) := excess_assoc (K := K) (Λ := Λ) A B C ∅ ∅ ∅
  simp only [empty_tens] at assoc
  rw [assoc, assoc Λ, ← image_tens]; exact c.excess_std_le ..

end Cover

end Grand.Variety

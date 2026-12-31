import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.Ramanujan.Pigeonhole.EqualRanks

namespace FormsAsCovers.Hall

open GaussianFoundations GaussianFoundations.Laurent RamanujanBound RamanujanBound.Pigeon Maass Lin.Sub Finset Filter Topology
open scoped BigOperators

variable {J A : Type} [Fintype A] {η : ℝ}

structure Relation {B : Type} [Ring B] [Norm B] [MulAction Laurent.Sym B] (S : Set Site) (u : J → A → B) (η : ℝ) where
  side : A → Bool
  q : Bool → A → B
  Φ : Bool → B
  idem (s) : OrthogonalIdempotents (q s)
  lies (s a) : Lies Sᶜ (q s a)
  zero {s a} : side a ≠ s → q s a = 0
  corner (s) : (∑ a, q (!s) a) * Φ s * ∑ a, q s a = Φ s
  inverse (s) : ‖Φ (!s) * Φ s - ∑ a, q s a‖ < η * ‖∑ a, q true a‖
  comm (s l) : ‖Φ s * (∑ a, u l a * q s a) - (∑ a, u l a * q (!s) a) * Φ s‖ < η * ‖∑ a, q true a‖

section

variable {R : Type} [OpField R]

theorem exists_near_inverse {P N Φ : R} (p : P * P = P) (n : N * N = N) (c : N * Φ * P = Φ) :
    ∃ Ψ, P * Ψ * N = Ψ ∧ ‖Ψ * Φ - P‖ = ‖P‖ - ‖Φ‖ ∧ ‖Φ * Ψ - N‖ = ‖N‖ - ‖Φ‖ := by
  have a : N * Φ = Φ := by rw [← c]; simp only [← mul_assoc, n]
  have b : Φ * P = Φ := by rw [← c]; simp only [mul_assoc, p]
  obtain ⟨Ψ, e, a', b'⟩ : ∃ Ψ, Φ * Ψ * Φ = Φ ∧ P * Ψ = Ψ ∧ Ψ * N = Ψ := by
    obtain ⟨y, e⟩ := OpField.regular Φ
    exact ⟨P * y * N, by rw [← mul_assoc, ← mul_assoc, b, mul_assoc _ N, a, e], by simp only [← mul_assoc, p], by simp only [mul_assoc, n]⟩
  refine ⟨Ψ, by rw [a', b'], ?_, ?_⟩ <;> rw [norm_sub_rev]
  · rw [IsRank.sub_idem (by rw [mul_assoc, ← mul_assoc Φ, e]) (by rw [mul_assoc, b]) (by rw [← mul_assoc, a']),
      (rank_mul_le_right Ψ Φ).antisymm (by simpa only [← mul_assoc, e] using rank_mul_le_right Φ (Ψ * Φ))]
  · rw [IsRank.sub_idem (by rw [← mul_assoc, e]) (by rw [mul_assoc, b']) (by rw [← mul_assoc, a]),
      (rank_mul_le_left Φ Ψ).antisymm (by simpa only [e] using rank_mul_le_left (Φ * Ψ) Φ)]

theorem inverse_comm {P N Z Z' : R} (a : P * Z = Z) (b : Z' * N = Z') (Φ Ψ : R) :
    ‖Ψ * Z' - Z * Ψ‖ ≤ ‖Ψ * Φ - P‖ + ‖Φ * Ψ - N‖ + ‖Φ * Z - Z' * Φ‖ := by
  rw [show Ψ * Z' - Z * Ψ = (Ψ * Φ - P) * (Z * Ψ) - Ψ * Z' * (Φ * Ψ - N) - Ψ * (Φ * Z - Z' * Φ) * Ψ by
    linear_combination (norm := noncomm_ring) a * Ψ - Ψ * b]
  exact norm_sub_le_of_le (norm_sub_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)) (rank_mul_le_mid ..)

end

variable {L : Lin} [Tensor L] [Complete L] {k : ℝ} {S : Set Site}

theorem relation_of_products [Products L] [Fintype J] (hard : HardWith L k) (pos : 0 < η)
    (big : Enough (Fintype.card A) k (Fintype.card (Option (J × Bool))) (η / 9)) (c : S.Countable) (u : J → A → Op L) : Nonempty (Relation S u η) := by
  classical
  choose y e using fun l a => exists_two_units (u l a)
  let x (l : Option (J × Bool)) (a) : (Op L)ˣ := l.elim 1 fun l => y l.1 a l.2
  let G : Letters (Op L) (Option (J × Bool)) A Bool := ⟨fun _ => not, by simp, fun l a v => if v then x l a else ↑(x l a)⁻¹, by simp⟩
  obtain ⟨T, t, o⟩ := exists_lies (G.u, u)
  replace o := o.mono (Set.subset_union_right (s := S))
  simp only [lies_prod, lies_pi] at o
  obtain ⟨b, b0, big, small⟩ := big
  obtain ⟨h⟩ := ((hallData (c.union t) G o.1 b0 big hard).some.packed (c.union t) o.1).some.relation (c.union t) o.1
  replace small : 8 * (200 * Fintype.card (Option (J × Bool)) ^ 2 * k ^ 3 / √b) * h.σ ≤ η * h.σ / 9 := by
    linear_combination mul_le_mul_of_nonneg_right small h.pos.le
  have mean (f : Bool → ℝ) : 𝔼 v, f v = (f true + f false) / 2 := by simp [expect_eq_sum_div_card]
  have size (s) : ‖∑ a, h.q s a‖ = h.σ := by rw [norm_sum_orthogonal (h.idem s), h.sum]
  have ii (s) := ((h.idem s).isIdempotentElem_sum (s := univ)).eq
  have large := h.large.trans small
  have := h.corner false ▸ (rank_mul_le_right ..).trans_eq (size true)
  have comm (l) : ‖h.φ true * (∑ a, x l a * h.q true a) - (∑ a, x l a * h.q false a) * h.φ false‖ ≤ 2 * (η * h.σ / 9) := by
    have := (h.comm l).trans small
    rw [mean, div_le_iff₀' two_pos] at this
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) this
  have near : ‖h.φ true - h.φ false‖ ≤ 2 * (η * h.σ / 9) := by
    have a : (∑ a, h.q false a) * h.φ false = h.φ false := by rw [← h.corner]; simp only [← mul_assoc, ii]
    have b : h.φ true * ∑ a, h.q true a = h.φ true := by rw [← h.corner]; simp only [mul_assoc, ii]
    simpa [x, a, b] using comm none
  replace comm (l) : ‖h.φ true * (∑ a, u l a * h.q true a) - (∑ a, u l a * h.q false a) * h.φ true‖ ≤ 6 * (η * h.σ / 9) := by
    convert norm_sub_le_of_le (norm_sub_le_of_le (comm (some (l, true))) (comm (some (l, false))))
      ((rank_mul_le_right (∑ a, u l a * h.q false a) _).trans near) using 1
    · congr 1; simp only [e, x, Option.elim, sub_mul, sum_sub_distrib, mul_sub]; abel
    · ring
  obtain ⟨Ψ, corner, left, right⟩ := exists_near_inverse (ii true) (ii false) (h.corner true)
  rw [size] at left right; rw [mean] at large
  have := mul_pos pos h.pos
  refine ⟨fun a => h.q true a ≠ 0, h.q, fun s => cond s (h.φ true) Ψ, h.idem, fun s a => (h.lies s a).mono (by simp), fun {s a} => ?_,
    Bool.rec corner (h.corner true), fun s => ?_, fun s l => ?_⟩
  · have := (h.disjoint a).imp norm_eq_zero.1 norm_eq_zero.1; cases s <;> simp; tauto
  · rw [size]; cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;> linarith
  have cq (s a) := ((o.2 l a).apart (h.lies s a) disjoint_compl_right).commute.eq
  have := inverse_comm (P := ∑ a, h.q true a) (N := ∑ a, h.q false a) (Z := ∑ a, u l a * h.q true a) (Z' := ∑ a, u l a * h.q false a)
    (by simp [cq, sum_mul_sum, ← mul_assoc, (h.idem _).mul_eq]) (by simp [sum_mul_sum, mul_assoc, (h.idem _).mul_eq]) (h.φ true) Ψ
  rw [size]; cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;> linarith [comm l]

theorem lift_idempotents {B C : Type} [Ring B] [Ring C] (reg : ∀ x : B, ∃ y, x * y * x = x) {π : B →+* C} (onto : Function.Surjective π) {e : A → C}
    (h : OrthogonalIdempotents e) : ∃ f : A → B, OrthogonalIdempotents f ∧ ∀ a, π (f a) = e a := by
  classical
  suffices ∀ s : Finset A, ∃ f : A → B, OrthogonalIdempotents f ∧ ∀ a, π (f a) = if a ∈ s then e a else 0 by simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, ⟨fun _ => .zero, fun _ _ _ => zero_mul _⟩, by simp⟩
  | insert a s n k =>
    obtain ⟨f, o, m⟩ := k
    obtain ⟨x, p, l, r⟩ : ∃ x, π x = e a ∧ (∀ b, f b * x = 0) ∧ ∀ b, x * f b = 0 := by
      obtain ⟨x, p⟩ := onto (e a)
      have : π (∑ b, f b) = ∑ b ∈ s, e b := by simp [m]
      refine ⟨(1 - ∑ b, f b) * x * (1 - ∑ b, f b), ?_, fun b => ?_, fun b => ?_⟩
      · rw [π.map_mul, π.map_mul, π.map_sub, this]; simp [p, sub_mul, mul_sub, sum_mul, mul_sum, h.mul_eq, n]
      · simp [← mul_assoc, mul_sub (f b), mul_sum, o.mul_eq]
      · simp [mul_assoc, sub_mul _ _ (f b), sum_mul, o.mul_eq]
    obtain ⟨y, u, v⟩ : ∃ y, x * x * y * (x * x) = x * x ∧ y * (x * x) * y = y := by
      obtain ⟨y, u⟩ := reg (x * x)
      exact ⟨y * (x * x) * y, by linear_combination (norm := noncomm_ring) u * (y * (x * x) + 1),
        by linear_combination (norm := noncomm_ring) y * u * (y * (x * x) * y + y)⟩
    refine ⟨Function.update f a (x * y * x), ⟨fun b => ?_, fun b c d => ?_⟩, fun b => ?_⟩ <;> simp only [Function.update_apply]
    · split; exacts [show _ = _ by linear_combination (norm := noncomm_ring) x * v * x, o.idem b]
    · split_ifs; exacts [by grind, by simp [mul_assoc, r], by simp [← mul_assoc, l], o.ortho d]
    obtain rfl | d := eq_or_ne b a
    · simpa [p, (h.idem _).eq] using congrArg π u
    · simp [d, m]

variable [IsRich L]

theorem exists_op_in (Γ : L.Sub (Unit ⊕ Unit)) : ∃ x : Op L, x.graph ⊓ (Γ.map .fst).comap .fst ≤ Γ := by
  obtain ⟨C, i⟩ := exists_isCompl_of_richOperatorField IsRich.out (Γ.map .fst)
  obtain ⟨D, j⟩ := exists_isCompl_of_richOperatorField IsRich.out (Γ.comap .inr)
  obtain ⟨e, ii, r, -⟩ := Op.exists_proj i
  have rel (v w) : ((Γ ⊓ D.comap .snd).relComp e.graph).Rel v w ↔ Γ.Rel (fun _ => e (v ())) w ∧ w ∈ D := by
    simp [exists_unit_fun]
  obtain ⟨x, g⟩ := (Op.exists_graph (Γ := (Γ ⊓ D.comap .snd).relComp e.graph)).2 ⟨top_unique fun v _ => by
    obtain ⟨w, m⟩ := mem_map_fst.1 (r.le (x := fun _ => e (v ())) (by simp))
    obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 (j.sup_eq_top.ge (x := w) mem_top)
    refine mem_map_fst.2 ⟨b, (rel ..).2 ⟨?_, q⟩⟩
    unfold Lin.Sub.Rel; convert sub_mem m (mem_comap_inr.1 p) using 1; ext (_ | _) <;> simp,
    bot_unique fun w m => have m := (rel ..).1 (mem_comap_inr.1 m); j.inf_eq_bot.le ⟨mem_comap_inr.2 (by simpa [Pi.zero_def] using m.1), m.2⟩⟩
  refine ⟨x, fun v m => ?_⟩
  obtain ⟨v, w, rfl⟩ : ∃ a b, Sum.elim a b = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
  have := ((rel v w).1 (g.le m.1)).1
  rwa [(Op.mem_range_idem ii).1 (r.ge (x := v) (by simpa only [Lin.Sub.mem_comap, Mat.pull_app, Sum.elim_inl] using (Lin.Sub.mem_inf.1 m).2))] at this

theorem op_regular (x : Op L) : ∃ y, x * y * x = x := by
  obtain ⟨y, h⟩ := exists_op_in x.graph.relSymm
  refine ⟨y, Op.ext fun a => ?_⟩
  have : x.graph.relSymm.Rel (fun _ => x a) fun _ => y (x a) := h ⟨Op.rel_graph.2 rfl, Lin.Sub.mem_comap.2 (mem_map_fst.2 ⟨fun _ => a, by simp⟩)⟩
  simpa using this

variable (L) in
theorem exists_ultrapower : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : Products K) (_ : Emb L K) (π : (ℕ → Op L) →+* Op K), Function.Surjective π ∧
    (∀ (g : Laurent.Sym) x, π (g • x) = g • π x) ∧ ∀ x, Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 ‖π x‖) := by
  obtain ⟨K, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => L
  obtain ⟨π, e⟩ := exists_action_lim Λ (Pi.evalRingHom fun _ : ℕ => Op L) fun _ => trivial
  refine ⟨K, _, Ultra.complete Λ, products_ultra Λ fun _ => IsRich.out, Λ.diag, π, fun y => ?_, fun g x => Op.graph_inj.1 (by simp [e]), fun x => ?_⟩
  · obtain ⟨Γ, h⟩ := Ultra.surjective Λ y.graph
    choose x l using fun n => exists_op_in (Γ n)
    refine ⟨x, Op.eq_of_graph_le ?_⟩
    simpa [e, h] using congrArg Λ.lim (funext fun n => inf_eq_left.2 (l n))
  · have : (π x).range = Λ.lim fun n => (x n).range := by simp [Op.range, e]
    rw [← Op.rk_range, this]; exact Λ.tendsto_rk _

theorem exists_relation (k : ℝ) (J : Type) [Finite J] (pos : 0 < η) : ∃ n : ℕ, ∀ {L : Lin} [Tensor L] [Complete L] [IsRich L], HardWith L k →
    ∀ {A : Type} [Fintype A], n ≤ Fintype.card A → ∀ {S : Set Site}, S.Countable → ∀ u : J → A → Op L, Nonempty (Relation S u η) := by
  have := Fintype.ofFinite J
  refine (exists_enough k (Fintype.card (Option (J × Bool))) (η := η / 9) (by positivity)).imp fun n big L _ _ _ hard A _ many S c u => ?_
  obtain ⟨K, _, _, _, j, π, onto, smul, lim⟩ := exists_ultrapower L
  obtain ⟨h⟩ := relation_of_products (hard.map j) pos (big _ many) c fun l a => π fun _ => u l a
  obtain ⟨q, idem, lies, zero, e⟩ : ∃ q : Bool → A → ℕ → Op L, (∀ s, OrthogonalIdempotents (q s)) ∧ (∀ s a, Lies Sᶜ (q s a)) ∧
      (∀ s a, h.side a ≠ s → q s a = 0) ∧ ∀ s a, π (q s a) = h.q s a := by
    choose q idem e using fun s => lift_idempotents (fun x : ℕ → Op L => ⟨_, funext fun n => (op_regular (x n)).choose_spec⟩) onto (h.idem s)
    obtain ⟨g, f, l⟩ := (lies_pi.2 fun s => lies_pi.2 (h.lies s)).exists_copy c (Nominal.lies q)
    replace idem (s) := (idem s).map ((MulSemiringAction.toRingHom _ (Op L) g).compLeft ℕ)
    refine ⟨fun s a => if h.side a = s then g • q s a else 0, fun s => ⟨fun a => ?_, fun a b d => ?_⟩, fun s a => ?_, by simp +contextual, fun s a => ?_⟩ <;>
      try dsimp only
    · split; exacts [(idem s).idem a, .zero]
    · split_ifs <;> first | exact (idem s).ortho d | simp
    · split; exacts [(l.apply s).apply a, .of_fixed smul_zero]
    · split; exacts [by rw [smul, e]; exact congr($f s a), by rw [map_zero, h.zero ‹_›]]
  obtain ⟨Φ, corner, f⟩ : ∃ Φ : Bool → ℕ → Op L, (∀ s, (∑ a, q (!s) a) * Φ s * ∑ a, q s a = Φ s) ∧ ∀ s, π (Φ s) = h.Φ s := by
    choose Φ f using fun s => onto (h.Φ s)
    have ii (s) := ((idem s).isIdempotentElem_sum (s := univ)).eq
    exact ⟨fun s => (∑ a, q (!s) a) * Φ s * ∑ a, q s a, fun s => by simp only [← mul_assoc, ii]; simp only [mul_assoc, ii], fun s => by
      simp only [map_mul, map_sum, e, f, h.corner]⟩
  have small {x} (l : ‖π x‖ < η * ‖∑ a, h.q true a‖) : ∀ᶠ n in hyperfilter ℕ, ‖x n‖ < η * ‖∑ a, q true a n‖ := by
    simpa using (lim x).eventually_lt ((lim (∑ a, q true a)).const_mul η) (by simpa [e] using l)
  obtain ⟨n, inv, comm⟩ := ((eventually_all.2 fun s => small (x := Φ (!s) * Φ s - ∑ a, q s a) (by simpa [e, f] using h.inverse s)).and
    (eventually_all.2 fun s => eventually_all.2 fun l =>
      small (x := Φ s * (∑ a, (fun _ => u l a) * q s a) - (∑ a, (fun _ => u l a) * q (!s) a) * Φ s) (by simpa [e, f] using h.comm s l))).exists
  exact ⟨h.side, (q · · n), (Φ · n), fun s => by exact (idem s).map (Pi.evalRingHom (fun _ => Op L) n), fun s a => (lies s a).apply n, fun d => congrFun (zero _ _ d) n,
    fun s => by simpa using congrFun (corner s) n, fun s => by simpa using inv s, fun s l => by simpa using comm s l⟩

end FormsAsCovers.Hall

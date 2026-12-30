import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Readings.ReadingSpaces

noncomputable section
namespace FiniteCoverTheory.Shtuka₂
open Function

variable {Ω Ω' ι ι' α β : Type}

def joint (q : ι → Setoid Ω) (s : Set ι) : Setoid Ω where
  r x y := ∀ k ∈ s, q k x y
  iseqv := ⟨fun x k _ => (q k).refl x, fun h k m => (q k).symm (h k m), fun h h' k m => (q k).trans (h k m) (h' k m)⟩

@[simp] theorem joint_apply {q : ι → Setoid Ω} {s : Set ι} {x y : Ω} : joint q s x y ↔ ∀ k ∈ s, q k x y := Iff.rfl

theorem isChart_iff {q : ι → Setoid Ω} :
    IsChart q ↔ (∀ x y, (∀ k, q k x y) → x = y) ∧ ∀ a : ι → Ω, ∃ x, ∀ k, q k x (a k) := by
  refine and_congr (by simp [Injective, funext_iff, Quotient.eq]) ⟨fun h a => ?_, fun h a => ?_⟩
  · obtain ⟨x, e⟩ := h fun k => ⟦a k⟧
    exact ⟨x, fun k => Quotient.exact (congrFun e k)⟩
  · obtain ⟨x, e⟩ := h fun k => (a k).out
    exact ⟨x, funext fun k => (Quotient.sound (e k)).trans (a k).out_eq⟩

theorem isChart_of_bijective {A : ι → Type} {e : Ω → ∀ k, A k} (h : Bijective e) :
    IsChart fun k => Setoid.ker fun x => e x k := isChart_iff.2
  ⟨fun _ _ k => h.1 (funext k), fun a => (h.2 fun k => e (a k) k).imp fun _ k => congrFun k⟩

theorem isChart_pair {f : Ω → α} {g : Ω → β} (h : Bijective fun x => (f x, g x)) :
    IsChart ![Setoid.ker f, Setoid.ker g] := isChart_iff.2 ⟨fun _ _ k => h.1 (Prod.ext (k 0) (k 1)),
  fun a => by
    obtain ⟨x, k⟩ := h.2 (f (a 0), g (a 1))
    obtain ⟨u, v⟩ := Prod.mk.inj k
    exact ⟨x, Fin.forall_fin_two.2 ⟨u, v⟩⟩⟩

theorem isChart_bot : IsChart fun _ : Unit => (⊥ : Setoid Ω) := isChart_iff.2 ⟨fun _ _ k => k (), fun a => ⟨a (), fun _ => rfl⟩⟩

theorem IsChart.comap {q : ι → Setoid Ω} (h : IsChart q) (e : Ω' ≃ Ω) : IsChart fun k => (q k).comap e := by
  obtain ⟨i, s⟩ := isChart_iff.1 h
  refine isChart_iff.2 ⟨fun _ _ k => e.injective (i _ _ k), fun a => ?_⟩
  obtain ⟨x, k⟩ := s fun k => e (a k)
  obtain ⟨x, rfl⟩ := e.surjective x
  exact ⟨x, k⟩

theorem IsChart.sum {q : ι → Setoid Ω} {q' : ι' → Setoid Ω'} (h : IsChart q) (h' : IsChart q') :
    IsChart (Sum.elim (fun k => (q k).comap Prod.fst) fun k => (q' k).comap Prod.snd) := by
  obtain ⟨i, s⟩ := isChart_iff.1 h
  obtain ⟨i', s'⟩ := isChart_iff.1 h'
  refine isChart_iff.2 ⟨fun _ _ e => Prod.ext (i _ _ fun k => e (.inl k)) (i' _ _ fun k => e (.inr k)), fun a => ?_⟩
  obtain ⟨x, e⟩ := s fun k => (a (.inl k)).1
  obtain ⟨x', e'⟩ := s' fun k => (a (.inr k)).2
  exact ⟨(x, x'), Sum.rec e e'⟩

theorem IsChart.group {q : ι → Setoid Ω} (h : IsChart q) (π : ι → ι') : IsChart fun j => joint q {k | π k = j} := by
  obtain ⟨i, s⟩ := isChart_iff.1 h
  refine isChart_iff.2 ⟨fun _ _ e => i _ _ fun k => e (π k) k rfl, fun a => (s fun k => a (π k)).imp ?_⟩
  rintro x e j k rfl
  exact e k

theorem IsChart.exists_mix {q : ι → Setoid Ω} (h : IsChart q) (s : Set ι) (x y : Ω) :
    ∃ z, joint q s z x ∧ joint q sᶜ z y := by
  classical
  obtain ⟨z, e⟩ := (isChart_iff.1 h).2 fun k => if k ∈ s then x else y
  exact ⟨z, fun k m => by simpa [m] using e k, fun k (m : k ∉ s) => by simpa [m] using e k⟩

theorem IsChart.eq_of_joint {q : ι → Setoid Ω} (h : IsChart q) {s : Set ι} {x y : Ω} (a : joint q s x y)
    (b : joint q sᶜ x y) : x = y := (isChart_iff.1 h).1 _ _ fun k => (em (k ∈ s)).elim (a k) (b k)

theorem IsChart.compl {q : ι → Setoid Ω} (h : IsChart q) (s : Set ι) : IsChart ![joint q s, joint q sᶜ] :=
  isChart_iff.2 ⟨fun _ _ k => h.eq_of_joint (k 0) (k 1), fun a => (h.exists_mix s (a 0) (a 1)).imp fun _ k => Fin.forall_fin_two.2 k⟩

theorem IsChart.isReading_joint {q : ι → Setoid Ω} (h : IsChart q) (s : Set ι) : IsEquipartitionReading (joint q s) := by
  choose m a b using h.exists_mix s
  have back {x y} (x') (e : joint q s x y) : m x (m x' y) = y :=
    h.eq_of_joint ((joint q s).trans (a _ _) e) ((joint q sᶜ).trans (b _ _) (b _ _))
  exact fun x x' => Nat.card_congr ⟨fun y => ⟨m x' y, (joint q s).symm (a _ _)⟩, fun y => ⟨m x y, (joint q s).symm (a _ _)⟩,
    fun y => Subtype.ext (back _ y.2), fun y => Subtype.ext (back _ y.2)⟩

theorem joint_singleton (q : ι → Setoid Ω) (k : ι) : joint q {k} = q k := Setoid.ext fun _ _ => by simp

theorem IsChart.isReading_of_isChart {q : ι → Setoid Ω} (h : IsChart q) (k : ι) : IsEquipartitionReading (q k) :=
  joint_singleton q k ▸ h.isReading_joint {k}

theorem Chart.exists_complement [Finite Ω] (f : Ω → α) {n : ℕ} (h : ∀ a, Nat.card {x // f x = a} = n) :
    ∃ g : Ω → Fin n, Bijective fun x => (f x, g x) :=
  let e := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv fun a => Finite.equivFinOfCardEq (h a))
  ⟨fun x => (e x).2, e.bijective⟩

theorem IsEquipartitionReading.exists_complement [Finite Ω] {q : Setoid Ω} (h : IsEquipartitionReading q) (x : Ω) :
    ∃ g : Ω → Fin (Nat.card {y // q x y}), Bijective fun x => (Quotient.mk q x, g x) :=
  Chart.exists_complement _ <| Quotient.ind fun y =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => eq_comm.trans Quotient.eq)).trans (h y x)

theorem IsEquipartitionReading.card_eq [Finite Ω] {q : Setoid Ω} (h : IsEquipartitionReading q) (x : Ω) :
    Nat.card Ω = Nat.card (Quotient q) * Nat.card {y // q x y} := by
  obtain ⟨g, b⟩ := h.exists_complement x
  rw [Nat.card_eq_of_bijective _ b, Nat.card_prod, Nat.card_fin]

theorem IsEquipartitionReading.isChart [Finite Ω] [Nonempty Ω] {q : Setoid Ω} (h : IsEquipartitionReading q) : IsChart (complete q) := by
  obtain ⟨g, b⟩ := h.exists_complement (Classical.arbitrary Ω)
  have c := isChart_pair b
  rw [show Setoid.ker (Quotient.mk q) = q from Setoid.ext fun _ _ => Quotient.eq] at c
  exact Classical.epsilon_spec (p := fun r => IsChart ![q, r]) ⟨_, c⟩

theorem IsEquipartitionReading.comap {q : Setoid Ω} (h : IsEquipartitionReading q) (e : Ω' ≃ Ω) : IsEquipartitionReading (q.comap e) := fun x x' =>
  ((Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)).trans (h (e x) (e x'))).trans
    (Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)).symm

theorem IsEquipartitionReading.prod {q : Setoid Ω} {q' : Setoid Ω'} (h : IsEquipartitionReading q) (h' : IsEquipartitionReading q') : IsEquipartitionReading (q.prod q') := by
  have this (x) : Nat.card {y // q.prod q' x y} = Nat.card {y // q x.1 y} * Nat.card {y // q' x.2 y} :=
    (Nat.card_congr (Equiv.subtypeProdEquivProd (p := q x.1) (q := q' x.2))).trans (Nat.card_prod _ _)
  intro x x'
  rw [this, this, h x.1 x'.1, h' x.2 x'.2]

theorem isReading_bot : IsEquipartitionReading (⊥ : Setoid Ω) := isChart_bot.isReading_of_isChart ()

theorem isReading_top : IsEquipartitionReading (⊤ : Setoid Ω) := fun _ _ => rfl

theorem IsEquipartitionReading.exists_chart [Finite Ω] [Nonempty Ω] {q q' : Setoid Ω} (h : IsEquipartitionReading q) (h' : IsEquipartitionReading q') (le : q' ≤ q) :
    ∃ r : Fin 3 → Setoid Ω, IsChart r ∧ q = r 0 ∧ q' = joint r {0, 1} := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  obtain ⟨g, b⟩ := h'.exists_complement x₀
  let π : Quotient q' → Quotient q := Quotient.lift (Quotient.mk q) fun _ _ e => Quotient.sound (le e)
  obtain ⟨f, c⟩ := Chart.exists_complement π (n := Nat.card {y // q x₀ y} / Nat.card {y // q' x₀ y}) <| Quotient.ind fun x => by
    have : Nat.card {y // q x y} = Nat.card {z // π z = ⟦x⟧} * Nat.card {y // q' x₀ y} := by
      rw [← Nat.card_fin (Nat.card {y // q' x₀ y}), ← Nat.card_prod]
      exact Nat.card_congr (((Equiv.ofBijective _ b).subtypeEquiv (q := fun z => π z.1 = ⟦x⟧)
        fun _ => (eq_comm.trans Quotient.eq).symm).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun z => π z = ⟦x⟧)))
    rw [h x₀ x, this, Nat.mul_div_cancel _ (g x₀).pos]
  have key {x y} (u : q x y) (v : f ⟦x⟧ = f ⟦y⟧) : Quotient.mk q' x = ⟦y⟧ := c.1 (Prod.ext (Quotient.sound u) v)
  refine ⟨![q, Setoid.ker fun x => f ⟦x⟧, Setoid.ker g], isChart_iff.2 ⟨fun x y e => b.1 (Prod.ext (key (e 0) (e 1)) (e 2)),
    fun a => ?_⟩, rfl, Setoid.ext fun x y => ⟨fun e => ?_, fun e => Quotient.exact (key (e 0 (by simp)) (e 1 (by simp)))⟩⟩
  · obtain ⟨z, u⟩ := c.2 (⟦a 0⟧, f ⟦a 1⟧)
    obtain ⟨x, v⟩ := b.2 (z, g (a 2))
    obtain ⟨rfl, w⟩ := Prod.mk.inj v
    refine ⟨x, fun k => ?_⟩
    fin_cases k
    exacts [Quotient.exact (Prod.mk.inj u).1, (Prod.mk.inj u).2, w]
  · rintro k (rfl | rfl)
    exacts [le e, congrArg f (Quotient.sound e)]

theorem ent_nonneg [Finite Ω] (q : Setoid Ω) : 0 ≤ ent q := by
  refine div_nonneg (finsum_nonneg fun x => Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have : Nonempty {y // q x y} := ⟨⟨x, q.refl x⟩⟩
  exact (one_le_div (Nat.cast_pos.2 Nat.card_pos)).2 (Nat.cast_le.2 (Finite.card_subtype_le _))

theorem ent_comap (q : Setoid Ω) (e : Ω' ≃ Ω) : ent (q.comap e) = ent q := by
  have this (x) : Nat.card {y // q.comap e x y} = Nat.card {y // q (e x) y} := Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  simp only [ent, this, Nat.card_congr e]
  rw [finsum_comp_equiv e (f := fun x => Real.log (Nat.card Ω / Nat.card {y // q x y}))]

theorem IsEquipartitionReading.ent_eq [Finite Ω] [Nonempty Ω] {q : Setoid Ω} (h : IsEquipartitionReading q) :
    ent q = Real.log (Nat.card (Quotient q)) := by
  have := Fintype.ofFinite Ω
  have e (x) : (Nat.card Ω / Nat.card {y // q x y} : ℝ) = Nat.card (Quotient q) := by
    have : Nonempty {y // q x y} := ⟨⟨x, q.refl x⟩⟩
    rw [h.card_eq x, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  simp only [ent, e]
  simp [finsum_eq_sum_of_fintype]

theorem IsEquipartitionReading.ent_ker [Finite Ω] [Nonempty Ω] {f : Ω → α} (h : IsEquipartitionReading (Setoid.ker f)) (s : Surjective f) :
    ent (Setoid.ker f) = Real.log (Nat.card α) := by
  rw [h.ent_eq, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f s)]

@[simp] theorem ent_bot [Finite Ω] [Nonempty Ω] : ent (⊥ : Setoid Ω) = Real.log (Nat.card Ω) :=
  IsEquipartitionReading.ent_ker (f := id) isReading_bot surjective_id

@[simp] theorem ent_top [Finite Ω] [Nonempty Ω] : ent (⊤ : Setoid Ω) = 0 := by
  have this (x) : Nat.card {y // (⊤ : Setoid Ω) x y} = Nat.card Ω := Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  simp only [ent, this]
  simp

theorem IsChart.ent_joint [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} (h : IsChart q) (s : Set ι) :
    ent (joint q s) = ∑ k, s.indicator 1 k * ent (q k) := by
  classical
  have e : joint q s = Setoid.ker fun x (k : s) => Quotient.mk (q k) x :=
    Setoid.ext fun x y => by simp [Setoid.ker_def, funext_iff, Quotient.eq]
  have r := h.isReading_joint s
  rw [e] at r ⊢
  rw [r.ent_ker, Nat.card_pi, Nat.cast_prod, Real.log_prod, Finset.sum_set_coe (f := fun k => Real.log (Nat.card (Quotient (q k))))]
  · rw [show s.toFinset = Finset.univ.filter (· ∈ s) by ext; simp]
    simp [Set.indicator_apply, ← Finset.sum_filter, (h.isReading_of_isChart _).ent_eq]
  · intro k _
    have : Nonempty (Quotient (q k)) := ⟨⟦Classical.arbitrary Ω⟧⟩
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  · intro a
    obtain ⟨x, u⟩ := h.2 fun k => if m : k ∈ s then a ⟨k, m⟩ else ⟦Classical.arbitrary Ω⟧
    exact ⟨x, funext fun k => by simpa using congrFun u k⟩

theorem IsChart.sum_ent [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} (h : IsChart q) :
    ∑ k, ent (q k) = Real.log (Nat.card Ω) := by
  have e : joint q .univ = ⊥ := le_bot_iff.1 fun x y u => (isChart_iff.1 h).1 x y fun k => u k trivial
  simpa [e] using (h.ent_joint .univ).symm

section Subgroups
open QuotientAddGroup
variable {X : Type} [AddCommGroup X]

theorem isReading_leftRel (D : AddSubgroup X) : IsEquipartitionReading (leftRel D) := fun x x' =>
  Nat.card_congr <| (Equiv.addLeft (x' - x)).subtypeEquiv fun y => by
    rw [leftRel_apply, leftRel_apply, Equiv.coe_addLeft]
    exact iff_of_eq (congrArg _ (by dsimp only; abel))

theorem ent_leftRel [Finite X] (D : AddSubgroup X) : ent (leftRel D) = Real.log D.index := (isReading_leftRel D).ent_eq

theorem IsChart.leftRel_sup {q : ι → Setoid X} (h : IsChart q) {A B : AddSubgroup X} {s t : Set ι}
    (a : leftRel A = joint q s) (b : leftRel B = joint q t) : leftRel (A ⊔ B) = joint q (s ∩ t) := by
  have a' (x y) : -x + y ∈ A ↔ joint q s x y := by rw [← a, leftRel_apply]
  have b' (x y) : -x + y ∈ B ↔ joint q t x y := by rw [← b, leftRel_apply]
  refine Setoid.ext fun x y => ?_
  rw [leftRel_apply, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, e⟩ k m
    obtain rfl : y = x + u + v := by rw [add_assoc, e]; abel
    exact (q k).trans ((a' x (x + u)).1 (by rwa [neg_add_cancel_left]) k m.1) ((b' _ _).1 (by rwa [neg_add_cancel_left]) k m.2)
  · intro e
    obtain ⟨z, u, v⟩ := h.exists_mix s x y
    exact ⟨_, (a' x z).2 ((joint q s).symm u), _,
      (b' z y).2 fun k m => (em (k ∈ s)).elim (fun n => (q k).trans (u k n) (e k ⟨n, m⟩)) (v k), by abel⟩

theorem leftRel_inf {q : ι → Setoid X} {A B : AddSubgroup X} {s t : Set ι}
    (a : leftRel A = joint q s) (b : leftRel B = joint q t) : leftRel (A ⊓ B) = joint q (s ∪ t) := by
  refine Setoid.ext fun x y => ?_
  rw [leftRel_apply, AddSubgroup.mem_inf, ← leftRel_apply, ← leftRel_apply, a, b]
  simp [or_imp, forall_and]

theorem Chart.chain_induction {L : Type} [PartialOrder L] [BoundedOrder L] [Finite L] {A : Set L} (c : IsChain (· ≤ ·) A)
    (P : L → Prop) (bot : P ⊥) (step : ∀ a b, a ≤ b → (∀ D ∈ A, D ≤ a ∨ b ≤ D) → P a → P b) : P ⊤ := by
  suffices ∀ b, (∀ D ∈ A, D ≤ b ∨ b ≤ D) → P b from this ⊤ fun _ _ => .inl le_top
  intro b
  induction b using WellFoundedLT.induction with | _ b ih
  intro h
  have h' (D) (m : D ∈ A) : D < b ∨ b ≤ D := (h D m).elim (fun l => l.lt_or_eq.imp_right Eq.ge) .inr
  by_cases n : {D | D ∈ A ∧ D < b}.Nonempty
  · obtain ⟨a, ⟨m, lt⟩, mx⟩ := (Set.toFinite _).exists_maximal n
    exact step a b lt.le (fun D d => (h' D d).imp_left fun l => (c.total d m).elim id (mx ⟨d, l⟩))
      (ih a lt fun D d => c.total d m)
  · exact step ⊥ b bot_le (fun D d => (h' D d).imp_left fun l => (n ⟨D, d, l⟩).elim) bot

def Chart.Adapted (A : Set (AddSubgroup X)) (H : AddSubgroup X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), (∀ a : ι → X, (∀ k, a k ∈ H) → ∃ x ∈ H, ∀ k, q k x (a k)) ∧
    ∀ D ∈ A, ∃ s, ∀ x ∈ H, ∀ y ∈ H, -x + y ∈ D ↔ joint q s x y

theorem Chart.Adapted.sup {A : Set (AddSubgroup X)} {K : AddSubgroup X} (h : Adapted A K) (C : AddSubgroup X)
    (alt : ∀ D ∈ A, D ⊓ (K ⊔ C) ≤ K ∨ C ≤ D) : Adapted A (K ⊔ C) := by
  obtain ⟨ι, _, q, sur, see⟩ := h
  obtain ⟨ρ, ρC, ρK, ρe⟩ : ∃ ρ : X → X, (∀ x ∈ K ⊔ C, ρ x ∈ C) ∧ (∀ x ∈ K ⊔ C, -ρ x + x ∈ K) ∧
      ∀ x y, -x + y ∈ K → ρ x = ρ y := by
    have (x) (m : x ∈ K ⊔ C) : ∃ c, c ∈ C ∧ (c : X ⧸ K) = x := by
      obtain ⟨k, hk, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 m
      exact ⟨c, hc, by simpa using hk⟩
    exact ⟨fun x => Classical.epsilon fun c => c ∈ C ∧ (c : X ⧸ K) = x, fun x m => (Classical.epsilon_spec (this x m)).1,
      fun x m => QuotientAddGroup.eq.1 (Classical.epsilon_spec (this x m)).2,
      fun x y e => by simp only [QuotientAddGroup.eq.2 e]⟩
  refine ⟨Option ι, inferInstance, fun o => o.elim (leftRel K) fun k => (q k).comap fun x => -ρ x + x, fun a m => ?_,
    fun D d => ?_⟩
  · obtain ⟨x, hx, e⟩ := sur (fun k => -ρ (a k) + a k) fun k => ρK _ (m k)
    have r : -(ρ (a none) + x) + a none ∈ K := by convert K.sub_mem (ρK _ (m none)) hx using 1; abel
    refine ⟨ρ (a none) + x, add_mem (AddSubgroup.mem_sup_right (ρC _ (m _))) (AddSubgroup.mem_sup_left hx),
      Option.rec (leftRel_apply.2 r) fun k => ?_⟩
    change q k (-ρ (ρ (a none) + x) + (ρ (a none) + x)) _
    rw [ρe _ _ r, neg_add_cancel_left]
    exact e k
  obtain ⟨s, e⟩ := see D d
  have diff (x y) : -(-ρ x + x) + (-ρ y + y) = ρ x - ρ y + (-x + y) := by abel
  rcases alt D d with le | le
  · refine ⟨insert none (some '' s), fun x hx y hy => ?_⟩
    rw [joint_apply, Set.forall_mem_insert, Set.forall_mem_image]
    refine Iff.trans ?_ (and_congr leftRel_apply.symm (e _ (ρK x hx) _ (ρK y hy)))
    rw [diff]
    refine ⟨fun m => ?_, fun ⟨k, m⟩ => by rwa [ρe _ _ k, sub_self, zero_add] at m⟩
    have k := le ⟨m, (K ⊔ C).add_mem ((K ⊔ C).neg_mem hx) hy⟩
    exact ⟨k, by rwa [ρe _ _ k, sub_self, zero_add]⟩
  · refine ⟨some '' s, fun x hx y hy => ?_⟩
    rw [joint_apply, Set.forall_mem_image]
    refine Iff.trans ?_ (e _ (ρK x hx) _ (ρK y hy))
    rw [diff, D.add_mem_cancel_left (le (sub_mem (ρC x hx) (ρC y hy)))]

theorem exists_chart_of_chains [Finite X] {A B : Set (AddSubgroup X)} (a : IsChain (· ≤ ·) A) (b : IsChain (· ≤ ·) B) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), IsChart q ∧ ∀ D ∈ A ∪ B, ∃ s, leftRel D = joint q s := by
  have : Chart.Adapted (insert ⊥ (A ∪ B)) ⊤ := by
    refine Chart.chain_induction a _ ⟨Empty, inferInstance, nofun, fun _ _ => ⟨0, zero_mem _, nofun⟩,
      fun D _ => ⟨∅, by simp⟩⟩ fun P Q le gap h => ?_
    have := Chart.chain_induction b (fun E => Chart.Adapted (insert ⊥ (A ∪ B)) (P ⊔ Q ⊓ E)) (by simpa using h)
      fun E E' le' gap' h => by
        have e : P ⊔ Q ⊓ E ⊔ Q ⊓ E' = P ⊔ Q ⊓ E' := by rw [sup_assoc, sup_of_le_right (inf_le_inf_left Q le')]
        rw [← e]
        refine h.sup _ ?_
        rintro D (rfl | d | d)
        · simp
        · exact (gap D d).imp (fun l => inf_le_left.trans (l.trans le_sup_left)) inf_le_left.trans
        · refine (gap' D d).imp (fun l => le_sup_of_le_right ?_) inf_le_right.trans
          rw [e, inf_comm]
          exact inf_le_inf (sup_le le inf_le_left) l
    simpa [le] using this
  obtain ⟨ι, i, q, sur, see⟩ := this
  refine ⟨ι, i, q, isChart_iff.2 ⟨fun x y e => ?_, fun a => (sur a fun _ => trivial).imp fun _ => And.right⟩,
    fun D d => (see D (.inr d)).imp fun s e => Setoid.ext fun x y => leftRel_apply.trans (e x trivial y trivial)⟩
  obtain ⟨s, k⟩ := see ⊥ (.inl rfl)
  exact neg_add_eq_zero.1 ((k x trivial y trivial).2 fun k _ => e k)

end Subgroups
end FiniteCoverTheory.Shtuka₂

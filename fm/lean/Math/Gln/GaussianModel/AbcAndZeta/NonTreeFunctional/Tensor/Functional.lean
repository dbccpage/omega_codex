import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.Sums

open Finset Real

namespace Tensor

section Obeys

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {P : Type} {g : Classes K P → ℝ}

variable (g) in
structure Obeys : Prop where
  nonneg (a) : 0 ≤ g a
  le_exp : ∀ {p B}, p ≼ B → (∀ q ∈ B, g q.1 ≤ exp q.2) → g p.1 ≤ exp p.2

theorem Obeys.le_mul_exp (h : Obeys g) {p B} (rel : p ≼ B) {t} (ht : 0 ≤ t)
    (le : ∀ q ∈ B, g q.1 ≤ t * exp q.2) : g p.1 ≤ t * exp p.2 := by
  refine (div_le_iff₀ (exp_pos _)).1 (le_of_forall_lt_exp ht fun x lt => ?_)
  have raised (q) (hq : q ∈ B) : g q.1 ≤ exp (q.2 + x) := by grw [le q hq, lt, exp_add, mul_comm]
  simpa [div_le_iff₀' (exp_pos _), exp_add] using
    h.le_exp (rel.add_right (0, x)) (Set.forall_mem_image.2 (by simpa using raised))

theorem Obeys.monotone (h : Obeys g) : Monotone g := fun a b le => by
  simpa using h.le_mul_exp (rel_of_le (p := (a, 0)) (q := (b, 0)) le le_rfl (Set.mem_singleton _))
    (h.nonneg b)

theorem Obeys.of_lt (nonneg : ∀ a, 0 ≤ g a) (h : ∀ p B, B.Finite → p ≼ B →
    (∀ q ∈ B, g q.1 < exp q.2) → g p.1 ≤ exp p.2) : Obeys g := by
  refine ⟨nonneg, fun {p B} rel le => le_of_forall_lt_exp (exp_nonneg _) fun x lt => ?_⟩
  obtain ⟨B', subset, finite, rel⟩ := (rel.add_right (0, x - p.2)).exists_finite
  have strict : ∀ q ∈ (· + (0, x - p.2)) '' B, g q.1 < exp q.2 :=
    Set.forall_mem_image.2 fun q hq => by simpa using (le q hq).trans_lt (by simpa using lt)
  simpa using h _ B' finite rel fun q hq => strict q (subset hq)

theorem isClosed_setOf_obeys : IsClosed {g : Classes K P → ℝ | Obeys g} := by
  refine isClosed_iff_forall_filter.2 fun f l _ mem limit => ?_
  have obey : ∀ᶠ g in l, Obeys g := Filter.le_principal_iff.1 mem
  have value (a) : Filter.Tendsto (· a) l (nhds (f a)) := tendsto_pi_nhds.1 limit a
  refine .of_lt (fun a => ge_of_tendsto (value a) (obey.mono (fun _ h => h.nonneg a)))
    fun p B finite rel lt => le_of_tendsto (value p.1) ?_
  filter_upwards [obey, finite.eventually_all.2 fun q hq =>
    (value q.1).eventually_le_const (lt q hq)] with g hg le using hg.le_exp rel le

end Obeys

structure Functional (K P : Type) [CommRing K] [ValuedDomainWithHeight K]
    extends AddChar (Classes K P) ℝ where
  obeys' : Obeys toAddChar

namespace Functional

open Classes Partitions

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {P Q V Ω Θ : Type} [Fintype V]
  [Fintype Ω] [Fintype Θ] (F : Functional K P)

instance : FunLike (Functional K P) (Classes K P) ℝ where
  coe F := F.toAddChar
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by simpa using h

@[simp] theorem apply_zero : F 0 = 1 := F.map_zero_eq_one

@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b

@[simp] theorem apply_nsmul (n : ℕ) (a) : F (n • a) = F a ^ n := F.map_nsmul_eq_pow n a

@[simp] theorem apply_sum {ι : Type} (s : Finset ι) (a : ι → Classes K P) :
    F (∑ i ∈ s, a i) = ∏ i ∈ s, F (a i) := map_prod F.toMonoidHom ..

theorem obeys : Obeys F := F.obeys'

@[bound, simp] theorem nonneg (a) : 0 ≤ F a := F.obeys.nonneg a

theorem le_of_rel {a b} (rel : (a, 0) ≼ {(b, 0)}) : F a ≤ F b := by
  simpa using F.obeys.le_mul_exp rel (F.nonneg b)

def comap (f : Q → P) : Functional K Q where
  __ := F.compAddMonoidHom (push f)
  obeys'.nonneg _ := F.nonneg _
  obeys'.le_exp rel le :=
    (F.obeys.le_exp (rel_push (C := {q | F q.1 ≤ exp q.2}) rel le) fun _ => id :)

@[simp] theorem apply_push_eq_comap (f : Q → P) (a) : F (push f a) = F.comap f a := rfl

@[simp] theorem comap_id : F.comap id = F := DFunLike.ext _ _ fun a => congrArg F (push_id a)

@[simp] theorem comap_id' : F.comap (fun p => p) = F := F.comap_id

@[simp] theorem comap_comap {V : Type} (f : Q → P) (y : V → Q) :
    (F.comap f).comap y = F.comap (f ∘ y) :=
  DFunLike.ext _ _ fun a => congrArg F (push_push y f a)

noncomputable def ghzRate (y : V → P) : ℝ := log (F.comap y (greenbergerHorneZeilinger Bool)) / log 2

noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]

@[simp] theorem ghzRate_comap (f : Q → P) (y : V → Q) :
    (F.comap f).ghzRate y = F.ghzRate (f ∘ y) := by simp only [ghzRate, comap_comap]

@[simp] theorem dist_comap (f : Q → P) (p q : Q) : (F.comap f).dist p q = F.dist (f p) (f q) :=
  (F.ghzRate_comap ..).trans (congrArg F.ghzRate (FinVec.map_eq f ![p, q]).symm)

variable (P) in
theorem exists_comap_const_le {V : Type} (a : Classes K V) :
    ∃ b, ∀ (F : Functional K P) p, F.comap (fun _ => p) a ≤ exp b :=
  a.exists_push_const_rel_scalar_one.imp fun _ rel F p => by simpa using F.obeys.le_exp (rel p)

@[simp] theorem apply_scalar (γ : K) : F (scalar γ) = abv K γ := by
  have compare {β δ : K} {x} (small : abv K β ≤ abv K δ * exp x) :
      F (scalar β) ≤ F (scalar δ) * exp x :=
    F.obeys.le_mul_exp (scalar_rel small) (by simp) (by simp)
  have one : F (scalar 1) = 1 := F.apply_zero
  have upper (x) (lt : abv K γ < exp x) : F (scalar γ) ≤ exp x := by
    simpa [one] using compare (δ := 1) (by simpa using lt.le)
  refine (le_of_forall_lt_exp (apply_nonneg ..) upper).antisymm ?_
  obtain rfl | ne := eq_or_ne γ 0
  · simp
  have inverse : exp (-log (abv K γ)) = (abv K γ)⁻¹ := by simp [exp_neg, exp_log, ne]
  have lower : F (scalar 1) ≤ F (scalar γ) * (abv K γ)⁻¹ :=
    inverse ▸ compare (by simp [inverse, ne])
  simpa [one, le_mul_inv_iff₀, ne] using lower

@[simp] theorem apply_classOf_zero (κ : Partitions P Ω) [κ.HasFiniteSupport] :
    F (classOf κ 0) = 0 := by simpa using congrArg F (classOf_smul (κ := κ) (μ := 0) 0)

theorem apply_ghz_mono [Finite P] {A B : Type} [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : F (greenbergerHorneZeilinger A) ≤ F (greenbergerHorneZeilinger B) := by
  cases isEmpty_or_nonempty P
  · simp
  · simpa using F.obeys.monotone (push_ghz_le_of_card_le id h)

theorem one_le_apply_ghz [Finite P] (A : Type) [Fintype A] [Nonempty A] : 1 ≤ F (greenbergerHorneZeilinger A) := by
  simpa [← nsmul_greenbergerHorneZeilinger] using F.apply_ghz_mono (A := Fin 0 → A) (by simpa using! Fintype.card_pos)

theorem ghzRate_nonneg (y : V → P) : 0 ≤ F.ghzRate y :=
  div_nonneg (log_nonneg (one_le_apply_ghz ..)) (log_nonneg one_le_two)

theorem comap_ghz (A : Type) [Fintype A] [Nonempty A] (y : V → P) :
    F.comap y (greenbergerHorneZeilinger A) = exp (F.ghzRate y * log (Fintype.card A)) := by
  let f (A : Type) [Fintype A] := F.comap y (greenbergerHorneZeilinger A)
  have pos (A : Type) [Fintype A] [Nonempty A] : 0 < f A := one_pos.trans_le (one_le_apply_ghz ..)
  have powers {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (k j : ℕ)
      (h : Fintype.card A ^ k ≤ Fintype.card B ^ j) : k * log (f A) ≤ j * log (f B) := by
    simpa [f, ← nsmul_greenbergerHorneZeilinger] using log_le_log (pos _)
      ((F.comap y).apply_ghz_mono (A := Fin k → A) (B := Fin j → B) (by simpa))
  refine (exp_log (pos A)).symm.trans (congrArg exp ?_)
  rw [ghzRate, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos one_lt_two
    (powers (B := Bool)) (powers (A := Bool))

theorem ghzRate_mono {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y ⊆ Set.range y') : F.ghzRate y ≤ F.ghzRate y' := by
  rcases isEmpty_or_nonempty V with empty | nonempty
  · simpa [ghzRate] using F.ghzRate_nonneg y'
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  simpa [comap_ghz, log_pos] using (F.comap y').obeys.monotone (push_ghz_le_of_card_le (A := Bool) f le_rfl)

theorem ghzRate_congr {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y = Set.range y') : F.ghzRate y = F.ghzRate y' :=
  le_antisymm (F.ghzRate_mono h.le) (F.ghzRate_mono h.ge)

@[simp] theorem apply_edge (A : Type) [Fintype A] [Nonempty A] (p q : P) :
    F (edge K A p q) = exp (F.dist p q * log (Fintype.card A)) := by
  rw [edge, apply_push_eq_comap, comap_ghz, dist, F.ghzRate_congr (y' := ![p, q])]
  simp [Set.ext_iff, eq_comm, or_comm]

theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := F.ghzRate_nonneg _

@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  rw [dist, F.ghzRate_congr (y' := fun _ : Unit => p) (by simp)]
  refine (F.ghzRate_nonneg _).antisymm' (nonpos_of_mul_nonpos_left ?_ (log_pos one_lt_two))
  simpa [comap_ghz] using (F.comap fun _ => p).le_of_rel (ghz_unit_rel_scalar_one (Ω := Bool))

theorem dist_comm (p q : P) : F.dist p q = F.dist q p :=
  F.ghzRate_congr (by simp [Set.pair_comm])

theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  simpa [← exp_add, ← add_mul, log_pos] using F.obeys.monotone (wire_le_wire_add_wire K p q r)

variable (P) in
theorem exists_le_mul_exp_sum_dist {V : Type} (a : Classes K V) :
    ∃ Q : Finset V, ∃ c ≥ 0, ∀ (F : Functional K P) y y',
      F.comap y' a ≤ F.comap y a * exp (∑ v : Q, c * F.dist (y v) (y' v)) := by
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_boolEdgeWire
  refine ⟨Q, n * log 2, by positivity, fun F y y' => ?_⟩
  simpa [exp_sum, exp_nat_mul, mul_assoc, mul_comm (log 2)] using F.obeys.monotone (moved y y')

@[mk_iff] structure IsBetween (r : ℝ) (p c q : P) : Prop where
  left : F.dist p c = r * F.dist p q
  right : F.dist c q = (1 - r) * F.dist p q

section Sums

variable [Nonempty V] (κ : Partitions V Ω) (y : V → P) {b : ℝ}

theorem apply_sum_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, F (classOf (κ.push y) (μ i)) ≤ b) :
    F (classOf (κ.push y) (∑ i ∈ s, μ i)) ≤ b * exp (F.ghzRate y * log #s) := by
  set x := F.ghzRate y * log #s
  have rel : (classOf κ (∑ i : s, μ i), x) ≼ Set.range fun i : s => (classOf κ (μ i) + greenbergerHorneZeilinger s, x) :=
    classOf_sum_rel x
  have labelled (i : s) : F.comap y (classOf κ (μ i) + greenbergerHorneZeilinger s) ≤ b * exp x := by
    have : Nonempty s := ⟨i⟩
    simpa [x, comap_ghz, exp_pos] using! h i i.2
  rw [← sum_coe_sort]
  exact ((F.comap y).obeys.le_mul_exp rel hb (Set.forall_mem_range.2 labelled) :)

theorem apply_le_mul_exp {μ : Ω → K} (hb : 0 ≤ b) (le : ∀ s, abv K (μ s) ≤ b) :
    F (classOf (κ.push y) μ) ≤ b * exp (F.ghzRate y * log (Fintype.card Ω)) := by
  classical
  rw [← univ_sum_single μ]
  refine F.apply_sum_le κ y univ _ hb fun s _ => ?_
  grw [F.obeys.monotone (IsSimulatedBy.single ..).classOf_le, apply_scalar, le]

end Sums

section NormedDomain

variable {K : Type} [NormedDomain K] (F : Functional K P)

noncomputable def scale {c : ℝ} (hc : 0 < c) : Functional K P where
  toFun a := F a ^ c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [mul_rpow]
  obeys'.nonneg a := rpow_nonneg (F.nonneg a) c
  obeys'.le_exp rel := by
    have root (a x) : F a ≤ exp (c⁻¹ * x) ↔ F a ^ c ≤ exp x := by
      rw [mul_comm, exp_mul, le_rpow_inv_iff_of_pos (F.nonneg a) (exp_nonneg x) hc]
    simpa [root, -Prod.forall, -Prod.exists] using F.obeys.le_exp (rel.scale (inv_pos.2 hc).le)

variable {c : ℝ} (hc : 0 < c)

@[simp] theorem scale_apply (a : Classes K P) : F.scale hc a = F a ^ c := rfl

@[simp] theorem comap_scale (f : Q → P) : (F.scale hc).comap f = (F.comap f).scale hc := rfl

@[simp] theorem dist_scale (p q : P) : (F.scale hc).dist p q = c * F.dist p q := by
  simp [dist, ghzRate, log_rpow, mul_div_assoc, one_pos.trans_le (one_le_apply_ghz ..)]

end NormedDomain

end Functional

def HasNonTreeFunctional (K : Type) [CommRing K] [ValuedDomainWithHeight K] : Prop :=
  ∃ F : Functional K (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3

end Tensor

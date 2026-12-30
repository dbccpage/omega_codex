import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Minkowski
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Topology.Algebra.Group.Matrix

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open Matrix Filter Topology RamanujanBound.Arith

section
variable {J X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : J → X} {g : J → Y}

def Bdd (f : J → X) : Prop := ∃ Z, IsCompact Z ∧ ∀ j, f j ∈ Z

theorem Bdd.map (h : Bdd f) (φ : X → Y) (c : Continuous φ) (e : ∀ j, φ (f j) = g j) : Bdd g :=
  let ⟨_, k, m⟩ := h; ⟨_, k.image c, fun j => ⟨_, m j, e j⟩⟩
theorem Bdd.prod (p : Bdd f) (q : Bdd g) : Bdd fun j => (f j, g j) := let ⟨_, k, m⟩ := p; let ⟨_, l, n⟩ := q; ⟨_, k.prod l, fun j => ⟨m j, n j⟩⟩
theorem Bdd.of_map {φ : X → Y} (c : IsClosedEmbedding φ) (h : Bdd fun j => φ (f j)) : Bdd f := let ⟨_, k, m⟩ := h; ⟨_, c.isCompact_preimage k, m⟩
theorem Bdd.const (x : X) : Bdd fun _ : J => x := ⟨_, isCompact_singleton, fun _ => rfl⟩

theorem bdd_of_norm {m : Type} {H : J → Matrix m m ℂ} {C} (h : ∀ j a b, ‖H j a b‖ ≤ C) : Bdd H :=
  ⟨_, (isCompact_closedBall 0 C).matrix, fun j a b => mem_closedBall_zero_iff.2 (h j a b)⟩

theorem exists_reps {T : Type} {c : J → T} (fin : (Set.range c).Finite) :
    ∃ r : J → J, (∀ j, c (r j) = c j) ∧ ∀ {X : Type} [TopologicalSpace X] (f : J → X), Bdd fun j => f (r j) :=
  have := fin.to_subtype
  ⟨fun j => Set.rangeSplitting c ⟨_, j, rfl⟩, fun _ => Set.apply_rangeSplitting .., fun f =>
    ⟨_, (Set.finite_range (f ∘ Set.rangeSplitting c)).isCompact, fun _ => ⟨_, rfl⟩⟩⟩
end

class IsLocal (p : outParam ℕ) (O K : Type) [CommRing O] [NormedField K] [Algebra O K] : Prop where
  compact : IsCompact (Set.range (algebraMap O K))
  isOpen : IsOpen (Set.range (algebraMap O K))
  small : ‖(p : K)‖ < 1

variable {p : ℕ} (O : Type) {K J m : Type} [CommRing O] [NormedField K] [Algebra O K] [loc : IsLocal p O K]

theorem Bdd.eventually {x : J → K} (h : Bdd x) : ∀ᶠ k in atTop, ∀ j, (p : K) ^ k * x j ∈ (algebraMap O K).range := by
  obtain ⟨Z, c, m⟩ := h
  refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one loc.small).eventually (c.eventually_forall_of_forall_eventually
    (P := fun a z => a * z ∈ (algebraMap O K).range) fun z _ => (loc.isOpen.preimage continuous_mul).mem_nhds ⟨0, by simp⟩)).mono fun _ h j => h _ (m j)

variable {O} (E : CMFieldOrder p O K)

theorem finite_of_bdd {x : J → E.Λ} (u : Bdd fun j => E.ι (x j)) (v : Bdd fun j => E.ι (star (x j))) (w : ∀ s, Bdd fun j => E.σ s (x j)) :
    (Set.range x).Finite := by
  obtain ⟨k, u, v⟩ := ((u.eventually O).and (v.eventually O)).exists
  choose Z c m using w
  obtain ⟨C, l⟩ := (isCompact_pi_infinite c).exists_bound_of_continuousOn (f := fun z s => (p : ℂ) ^ k * z s) (by fun_prop)
  refine ((E.finite C).preimage (E.isUnit.pow k).mul_right_injective.injOn).subset (Set.range_subset_iff.2 fun j => ⟨?_, ?_, fun s => ?_⟩)
  · simpa using u j
  · simpa using v j
  · simpa using (norm_le_pi_norm _ s).trans (l _ (m · j))

theorem finite_matrices [Finite m] {X : J → Matrix m m E.Λ} (u : Bdd fun j => (X j).map E.ι) (v : Bdd fun j => (X j)ᴴ.map E.ι)
    (w : ∀ s, Bdd fun j => (X j).map (E.σ s)) : (Set.range X).Finite :=
  (Set.Finite.pi' fun a => .pi' fun b => finite_of_bdd E (x := (X · a b)) (u.map (· a b) (by fun_prop) fun _ => rfl)
    (v.map (· b a) (by fun_prop) fun _ => rfl) fun s => (w s).map (· a b) (by fun_prop) fun _ => rfl).subset (Set.range_subset_iff.2 fun j _ _ => ⟨j, rfl⟩)

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero K]

omit loc in
theorem exists_level {S : Set E.Λ} (fin : S.Finite) : ∃ M ≠ 0, ∀ x ∈ S, M ∣ x → x = 0 := by
  classical
  have := E.ι.charZero
  have ne : ∏ x ∈ fin.toFinset.erase 0, x ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  refine ⟨_, mul_ne_zero ne (Nat.cast_add_one_ne_zero p), fun x m d => by_contra fun o => ?_⟩
  obtain ⟨y, e⟩ := (mul_dvd_mul_iff_left ne).1 (d.trans ((Finset.dvd_prod_of_mem (·) (by simp [m, o])).mul_right 1))
  have inv {F : Type} [Field F] (f : E.Λ →+* F) : f y = (p + 1 : F)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using congr(f $e).symm)
  obtain ⟨u, h⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-p : O) (by simpa using E.not_isUnit)
  have m (f : E.Λ →+* K) : f y ∈ (algebraMap O K).range := ⟨u⁻¹.1, by simp [inv, h, add_comm]⟩
  have pos : 0 < p := Nat.pos_of_ne_zero (by simpa using E.isUnit.ne_zero)
  have := CMFieldOrder.eq_zero_of_small (E := E) (x := y) ⟨m _, m _⟩ fun s => by rw [inv, norm_inv]; exact inv_lt_one_of_one_lt₀ (by norm_cast; omega)
  simp [this] at e

variable [IsFractionRing O K] [Finite (IsLocalRing.ResidueField O)]

omit loc in
theorem surjective_residues (π : E.R →+* O × O) (h : ∀ x, (algebraMap O K).prodMap (algebraMap O K) (π x) = (E.ι x, E.ι (star x.1))) (y) :
    ∃ x z, y = π x + p * z := by
  have := E.ι.charZero
  have : Module.Finite ℤ E.R := by
    let f := ((RingHom.pi E.σ).comp E.R.subtype).toAddMonoidHom.toIntLinearMap
    have : DiscreteTopology f.range := discreteTopology_of_isOpen_singleton_zero <| isOpen_singleton_of_finite_mem_nhds _ (Metric.closedBall_mem_nhds _ one_pos) <|
      (((E.finite_R 1).image (RingHom.pi E.σ)).preimage Subtype.val_injective.injOn).subset <| by
        rintro ⟨_, x, rfl⟩ l
        exact ⟨x, ⟨x.2, fun s => (norm_le_pi_norm (f x) s).trans (mem_closedBall_zero_iff.1 l)⟩, rfl⟩
    exact .of_injective f.rangeRestrict fun x y e => Subtype.ext (injective_of_algebraic (E.σ 0) congr($e.1 0))
  have : Finite (O ⧸ Ideal.span {(p : O)}) := by
    obtain ⟨a, -, u, e⟩ := E.exists_ramification
    have : Finite (O ⧸ IsLocalRing.maximalIdeal O) := ‹Finite (IsLocalRing.ResidueField O)›
    rw [e, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow, ← (RamanujanBound.irreducible_unif O).maximalIdeal_eq]
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) a
  let q := Ideal.Quotient.mk (.span {(p : O)})
  let f := ((q.prodMap q).comp π).toAddMonoidHom
  have le : f.ker ≤ (nsmulAddMonoidHom p).range := fun x (e : _ = _) => by
    obtain ⟨z, o⟩ := E.isUnit.dvd (a := x.1)
    have key (f : E.Λ →+* K) (a) (e : q a = 0) (h : algebraMap O K a = f x) : f z ∈ (algebraMap O K).range := by
      obtain ⟨a, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd ..).1 e
      exact ⟨a, (E.isUnit.map f).mul_left_cancel (by simpa only [o, map_mul, map_natCast] using h)⟩
    exact ⟨⟨z, key _ _ congr($e.1) congr($(h x).1), key _ _ congr($e.2) congr($(h x).2)⟩, Subtype.ext (by simp [o])⟩
  have : f.range = ⊤ := AddSubgroup.eq_top_of_le_card _ <| by
    have := AddSubgroup.index_dvd_of_le le
    rw [AddSubgroup.index_ker, AddSubgroup.index_range_nsmul] at this
    let b (i) : E.R := ⟨E.b i, E.b_mem i⟩
    have r := (E.indep.of_comp E.R.subtype.toAddMonoidHom.toIntLinearMap (v := b)).fintype_card_le_finrank
    grw [Nat.card_prod, E.card_le, ← Nat.le_of_dvd Nat.card_pos ((pow_dvd_pow p r).trans this)]
    simp [pow_mul, sq]
  obtain ⟨x, e⟩ := this.ge (AddSubgroup.mem_top (q.prodMap q y))
  obtain ⟨⟨a, u⟩, b, v⟩ := And.intro (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($e.1).symm)) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($e.2).symm))
  exact ⟨x, (a, b), eq_add_of_sub_eq' (Prod.ext u v)⟩

theorem exists_factor {A B M : Type} [Ring A] [Ring B] [Ring M] {f : B →+* M} (inj : Function.Injective f) (g : A →+* M) (h : ∀ a, ∃ b, f b = g a) :
    ∃ κ : A →+* B, ∀ a, f (κ a) = g a := by
  choose κ e using h
  exact ⟨.mk' ⟨⟨κ, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), e⟩

theorem dense_order : DenseRange fun x => (E.ι x, E.ι (star x)) := by
  let i := (algebraMap O K).prodMap (algebraMap O K)
  let f := E.ι.prod (E.ι.comp (starRingEnd _))
  obtain ⟨π, e⟩ := exists_factor (f := i) ((IsFractionRing.injective O K).prodMap (IsFractionRing.injective O K)) (f.comp E.R.subtype)
    fun ⟨_, ⟨a, u⟩, b, v⟩ => ⟨(a, b), Prod.ext u v⟩
  have int (y) : i y ∈ f.range.topologicalClosure := by
    have (k : ℕ) : ∃ x z, y = π x + p ^ k * z := by
      induction k with
      | zero => exact ⟨0, y, by simp⟩
      | succ k ih =>
        obtain ⟨x, z, rfl⟩ := ih
        obtain ⟨x', z, rfl⟩ := surjective_residues E π e z
        exact ⟨x + p ^ k * x', z, by simp; ring⟩
    choose x z h using this
    obtain ⟨C, l⟩ := (loc.compact.prod loc.compact).isBounded.exists_norm_le
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : K × K)) (by simpa [Prod.norm_def] using loc.small)).zero_mul_isBoundedUnder_le
      (g := fun k => i (z k)) (isBoundedUnder_of ⟨C, fun k => l _ ⟨⟨_, rfl⟩, _, rfl⟩⟩)
    exact mem_closure_of_tendsto (sub_zero (i y) ▸ this.const_sub (i y) :) (.of_forall fun k => ⟨x k, (e (x k)).symm.trans (by simp [h k])⟩)
  intro y
  obtain ⟨k, u, v⟩ := (((Bdd.const y.1).eventually O).and ((Bdd.const y.2).eventually O)).exists
  obtain ⟨⟨a, u⟩, b, v⟩ := And.intro (u ()) (v ())
  obtain ⟨c, h⟩ := (E.isUnit.pow k).exists_left_inv
  have := mul_mem (f.range.le_topologicalClosure ⟨c, rfl⟩) (int (a, b))
  rwa [show i (a, b) = f (p ^ k) * y by simpa [i, Prod.ext_iff] using And.intro u v, ← mul_assoc, ← map_mul, h, map_one, one_mul] at this

end ArthurParameters.Arithmetic

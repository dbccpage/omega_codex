import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation.PermutationSum
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Defs
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.FormulaField

namespace FormsAsCovers.Bound.Field.Realise

open GaussianFoundations GaussianFoundations.Laurent Filter Tuples.Stab
open RamanujanBound.DeFinettiTheory (moved orders moved_conj moved_inv conj_eq conj_congr)
open QuaternionForms (NRing)

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {N M : Lin} [Ranked N] [Ranked M] {S T : Set Site} {π σ g : Laurent.Sym}

structure Multiplies (r : 𝔄 → ℝ) : Prop where
  symm (g : Laurent.Sym) (a : 𝔄) : r (g • a) = r a
  mul {x y : 𝔄} : x ⫫ y → r (x * y) = r x * r y
  line {x y : 𝔄} (E : MatrixUnits Bool 𝔄) : x ⫫ y → (∀ i j, Commute (E.e i j) x ∧ Commute (E.e i j) y) →
    ∀ b, r (E.e false false * x + E.e b (!b) * y) = (r x + r y - r x * r y) / 2

variable (𝔄) in
def words (S : Set Site) : Subring 𝔄 where
  carrier := {x | Lies S x}
  zero_mem' := .of_fixed smul_zero
  one_mem' := .of_fixed smul_one
  add_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  mul_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  neg_mem' h := Lies.of h (by simp)

theorem lies_const (W : Words K 𝔄) {x : K} (l : Lies S x) : Lies S (W.const x) := l.of fun g e => by rw [← W.const_smul, e]

theorem fresh_units (W : Words K 𝔄) (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (c : S.Countable) :
    ∃ (E : MatrixUnits G 𝔄) (U : Set Site), U.Countable ∧ Disjoint S U ∧ ∀ i j, Lies U (E.e i j) :=
  let ⟨E, U, h, c, d, l⟩ := Hall.exists_units G K c; ⟨.map ⟨E, h.mul, h.sum⟩ W.const, U, c, d, fun i j => lies_const W (l i j)⟩

theorem mem_orders {I : Finset Site} : π ∈ orders I ↔ moved π ⊆ I :=
  ⟨by rintro ⟨f, rfl⟩ s; exact not_imp_comm.1 (Equiv.Perm.ofSubtype_apply_of_not_mem f), fun h =>
    ⟨_, Equiv.Perm.ofSubtype_subtypePerm (fun s => if e : π s = s then by rw [e] else iff_of_true (h (by simpa [moved])) (h e)) fun _ n => h n⟩⟩

namespace Orders

variable (O : Orders N M) (ρ : 𝔄 →+* Op N)

def word : 𝔄 →+* Laurent.Sym → Op M := RingHom.pi fun g => (O.act ρ id).comp (MulSemiringAction.toRingHom _ _ g)

def swap (π g : Laurent.Sym) : Op M := O.τ (g * π * g⁻¹)

def shift (g : Laurent.Sym) : (Laurent.Sym → Op M) →+* Laurent.Sym → Op M := RingHom.pi fun h => Pi.evalRingHom _ (h * g)

@[simp] theorem word_one (a) : O.word ρ a 1 = O.act ρ id a := congrArg (O.act ρ id) (one_smul ..)
@[simp] theorem shift_word (a) : shift g (O.word ρ a) = O.word ρ (g • a) := funext fun _ => congrArg (O.act ρ id) (mul_smul ..)
@[simp] theorem shift_swap : shift g (O.swap π) = O.swap (g * π * g⁻¹) := rfl
@[simp] theorem swap_one : O.swap 1 = 1 := funext (by simp [swap, O.τ_one])

theorem swap_mul (p : (moved π).Finite) (q : (moved σ).Finite) : O.swap π * O.swap σ = O.swap (π * σ) :=
  funext fun g => (O.τ_mul (moved_conj g π ▸ p.image g) (moved_conj g σ ▸ q.image g)).trans (by simp [swap])

theorem swap_word (a) (p : (moved π).Finite) : O.swap π * O.word ρ a = O.word ρ (π • a) * O.swap π :=
  funext fun g => (O.τ_D _ (moved_conj g π ▸ p.image g)).trans (congrArg (O.D · * _) (funext (by simp [mul_smul])))

theorem commute_swap {a} (l : Lies S a) (p : (moved π).Finite) (d : Disjoint S (moved π)) : Commute (O.swap π) (O.word ρ a) :=
  (O.swap_word ρ a p).trans (by rw [l.fixed fun _ m => not_not.1 (Set.disjoint_left.1 d m)])

def ops (S : Set Site) : Subring (Laurent.Sym → Op M) := .closure (O.word ρ '' {a | Lies S a} ∪ O.swap '' {π | (moved π).Finite ∧ moved π ⊆ S})

variable {O ρ} {b x y : Laurent.Sym → Op M}

theorem word_mem {a} (l : Lies S a) : O.word ρ a ∈ O.ops ρ S := Subring.subset_closure (.inl ⟨a, l, rfl⟩)

theorem swap_mem (p : (moved π).Finite) (l : moved π ⊆ S) : O.swap π ∈ O.ops ρ S := Subring.subset_closure (.inr ⟨π, ⟨p, l⟩, rfl⟩)

theorem eventually_mem (m : b ∈ O.ops ρ S) {I : Type} {l : Filter I} (A : I → Subring (Laurent.Sym → Op M)) (h : ∀ a, Lies S a → ∀ᶠ i in l, O.word ρ a ∈ A i)
    (k : ∀ π, (moved π).Finite → moved π ⊆ S → ∀ᶠ i in l, O.swap π ∈ A i) : ∀ᶠ i in l, b ∈ A i := by
  induction m using Subring.closure_induction with
  | mem _ m => obtain ⟨a, l, rfl⟩ | ⟨π, l, rfl⟩ := m; exacts [h a l, k π l.1 l.2]
  | zero | one => simp
  | neg _ _ a => simpa using a
  | add _ _ _ _ a b => filter_upwards [a, b] with _ using add_mem
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ using mul_mem

theorem mem_of (m : b ∈ O.ops ρ S) (A : Subring (Laurent.Sym → Op M)) (h : ∀ a, Lies S a → O.word ρ a ∈ A)
    (k : ∀ π, (moved π).Finite → moved π ⊆ S → O.swap π ∈ A) : b ∈ A := eventually_mem (l := pure ()) m (fun _ => A) h k

theorem ops_mono : Monotone (O.ops ρ) := fun _ _ l _ m => mem_of m _ (fun _ k => word_mem (k.mono l)) fun _ p k => swap_mem p (k.trans l)

theorem shift_mem (m : b ∈ O.ops ρ S) (g : Laurent.Sym) : shift g b ∈ O.ops ρ (g '' S) := mem_of m ((O.ops ρ _).comap (shift g))
  (fun _ l => by simpa using word_mem (l.image g)) fun π p l => swap_mem (O := O) (ρ := ρ) (π := g * π * g⁻¹) (moved_conj g π ▸ p.image g) (moved_conj g π ▸ Set.image_mono l)

theorem exists_words (W : Words K 𝔄) (symm : ∀ (g : Laurent.Sym) a, ‖ρ (g • a)‖ = ‖ρ a‖) {V : Set Site} (c : (S ∪ T ∪ V).Countable) (d : Disjoint S T)
    (v : Disjoint (S ∪ T) V) (hx : x ∈ O.ops ρ S) (hy : y ∈ O.ops ρ T) : ∃ (χ : 𝔄 →+* Op M) (a b : 𝔄), (∀ a, ‖χ a‖ = ‖ρ a‖) ∧ χ a = x 1 ∧ χ b = y 1 ∧ a ⫫ b ∧
      ∀ e, Lies V e → χ e = O.act ρ id e ∧ Commute e a ∧ Commute e b := by
  classical
  have fin {S x} (m : x ∈ O.ops ρ S) : ∃ I : Finset Site, ↑I ⊆ S ∧ x 1 ∈ Subring.closure (O.act ρ id '' {a | Lies S a} ∪ O.τ '' orders I) :=
    let ⟨I, h⟩ := (eventually_mem (l := atTop) m (fun I : Finset Site => (Subring.closure (O.act ρ id '' {a | Lies S a} ∪ O.τ '' orders (I.filter (· ∈ S)))).comap
      (Pi.evalRingHom _ 1)) (fun a l => .of_forall fun _ => Subring.subset_closure (.inl ⟨a, l, (O.word_one ρ a).symm⟩)) fun π p l =>
        (eventually_ge_atTop p.toFinset).mono fun I h => Subring.subset_closure (.inr ⟨π, mem_orders.2 fun s m =>
          Finset.mem_filter.2 ⟨h (p.mem_toFinset.2 m), l m⟩, rfl⟩)).exists
    ⟨_, fun _ m => (Finset.mem_filter.1 m).2, h⟩
  obtain ⟨⟨I, i, hx⟩, J, j, hy⟩ := And.intro (fin hx) (fin hy)
  have fix {I : Finset Site} {S : Set Site} (i : ↑I ⊆ S) (p : orders I) {s} (n : s ∉ S) : p.1 s = s := not_not.1 fun k => n (i (mem_orders.1 p.2 k))
  have comm (p : orders I) (q : orders J) : Commute p.1 q.1 := Equiv.Perm.Disjoint.commute fun s =>
    if m : s ∈ S then .inr (fix (S := T) j q (Set.disjoint_left.1 d m)) else .inl (fix (S := S) i p m)
  have keep {I : Finset Site} {S : Set Site} (i : ↑I ⊆ S) (p : orders I) {a : 𝔄} (l : Lies S a) : Lies S (p.1 • a) := (l.image _).mono <| by
    rintro _ ⟨s, m, rfl⟩; exact not_not.1 fun n => n (by rwa [p.1.injective (fix i p n)])
  have stay {I : Finset Site} {S T : Set Site} (i : ↑I ⊆ S) (d : Disjoint S T) {a : 𝔄} (l : Lies T a) (p : orders I) : p.1 • a = a :=
    l.fixed fun _ m => fix i p (Set.disjoint_right.1 d m)
  obtain ⟨E, U, cU, dU, e⟩ := fresh_units W (orders I) c
  obtain ⟨F, U', -, dU', f⟩ := fresh_units W (orders J) (c.union cU)
  simp only [Set.disjoint_union_left] at dU dU' v
  obtain ⟨χ, norm, p, q⟩ := O.untwist ρ symm (.noncommCoprod (orders I).subtype (orders J).subtype comm)
    ((MonoidHom.noncommCoprod_injective ..).2 ⟨Subtype.val_injective, Subtype.val_injective, Subgroup.disjoint_def.2 fun ⟨p, a⟩ ⟨q, b⟩ => Equiv.ext fun s =>
      if m : s ∈ S then b ▸ fix j q (Set.disjoint_left.1 d m) else a ▸ fix i p m⟩)
    (fun p => (I ∪ J).finite_toSet.subset (mem_orders.1 (mul_mem (mem_orders.2 ((mem_orders.1 p.1.2).trans (by simp))) (mem_orders.2 ((mem_orders.1 p.2.2).trans (by simp))))))
    (E.prod F fun _ _ _ _ => ((e ..).apart (f ..) dU'.2).comm)
  replace p (a) (l : ∀ (p : orders I) (q : orders J), Lies (S ∪ T ∪ V) (p.1 • q.1 • a)) : χ (∑ p, E.e p p * ∑ q, F.e q q * p.1 • q.1 • a) = O.act ρ id a :=
    .trans (congrArg χ (by simp only [Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc, ← mul_smul]; rfl)) <| p a fun g _ _ =>
      have l := mul_smul g.1.1 g.2.1 a ▸ l g.1 g.2
      .mul_left (l.apart (e ..) (by simpa only [Set.disjoint_union_left])).comm.symm (l.apart (f ..) (by simpa only [Set.disjoint_union_left] using dU'.1)).comm.symm
  replace q (σ τ) : χ ((∑ p, E.e p (p * σ)) * ∑ q, F.e q (q * τ)) = O.τ (σ.1 * τ.1) :=
    .trans (congrArg χ (by simp [Fintype.sum_prod_type, Finset.sum_mul_sum])) (q (σ, τ))
  obtain ⟨a, la, ha⟩ : x 1 ∈ (words 𝔄 (S ∪ U)).map χ := by
    refine Subring.closure_le.2 ?_ hx
    rintro _ (⟨a, l, rfl⟩ | ⟨π, m, rfl⟩)
    · refine ⟨_, ?_, p a fun p q => by rw [stay j d.symm l]; exact (keep i p l).mono (by grind)⟩
      simp only [stay j d.symm l, ← Finset.sum_mul, F.sum, one_mul]
      exact Subring.sum_mem _ fun p _ => mul_mem ((e ..).mono (by simp)) ((keep i p l).mono (by simp))
    · refine ⟨_, ?_, q ⟨π, m⟩ 1⟩
      simp only [mul_one, F.sum]; exact Subring.sum_mem _ fun p _ => (e ..).mono (by simp)
  obtain ⟨b, lb, hb⟩ : y 1 ∈ (words 𝔄 (T ∪ U')).map χ := by
    refine Subring.closure_le.2 ?_ hy
    rintro _ (⟨a, l, rfl⟩ | ⟨π, m, rfl⟩)
    · refine ⟨_, ?_, p a fun p q => by rw [stay i d (keep j q l)]; exact (keep j q l).mono (by grind)⟩
      simp only [stay i d (keep j _ l), ← Finset.sum_mul, E.sum, one_mul]
      exact Subring.sum_mem _ fun p _ => mul_mem ((f ..).mono (by simp)) ((keep j p l).mono (by simp))
    · refine ⟨_, ?_, q 1 ⟨π, m⟩⟩
      simp only [mul_one, E.sum, one_mul]; exact Subring.sum_mem _ fun p _ => (f ..).mono (by simp)
  exact ⟨χ, a, b, norm, ha, hb, Lies.apart la lb ((d.union_left dU.1.2.symm).union_right (dU'.1.1.1.union_left dU'.2)), fun z l =>
    ⟨by simpa only [stay j v.2 l, stay i v.1 l, ← Finset.sum_mul, E.sum, F.sum, one_mul, l.mono Set.subset_union_right, implies_true, forall_const] using p z,
      (Lies.apart la l (v.1.union_left dU.2.symm)).comm.symm, (Lies.apart lb l (v.2.union_left dU'.1.2.symm)).comm.symm⟩⟩

theorem exists_countable (m : b ∈ O.ops ρ S) : ∃ T ⊆ S, T.Countable ∧ b ∈ O.ops ρ T := by
  have two {x y} : (∃ T ⊆ S, T.Countable ∧ x ∈ O.ops ρ T) → (∃ T ⊆ S, T.Countable ∧ y ∈ O.ops ρ T) → ∃ T ⊆ S, T.Countable ∧ x ∈ O.ops ρ T ∧ y ∈ O.ops ρ T :=
    fun ⟨_, l, c, m⟩ ⟨_, l', c', m'⟩ => ⟨_, Set.union_subset l l', c.union c', ops_mono le_sup_left m, ops_mono le_sup_right m'⟩
  induction m using Subring.closure_induction with
  | mem _ m =>
    obtain ⟨a, l, rfl⟩ | ⟨π, l, rfl⟩ := m
    exacts [(Lies.exists_countable l).imp fun _ h => ⟨h.1, h.2.1, word_mem h.2.2⟩, ⟨_, l.2, l.1.countable, swap_mem l.1 le_rfl⟩]
  | zero | one => exact ⟨∅, by simp⟩
  | neg _ _ a => simpa using a
  | add _ _ _ _ a b => exact (two a b).imp fun _ h => ⟨h.1, h.2.1, add_mem h.2.2.1 h.2.2.2⟩
  | mul _ _ _ _ a b => exact (two a b).imp fun _ h => ⟨h.1, h.2.1, mul_mem h.2.2.1 h.2.2.2⟩

theorem exists_inner (W : Words K 𝔄) (F : Finset (O.ops ρ .univ)) (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ : O.ops ρ .univ, IsUnit θ ∧ θ.1 ∈ O.ops ρ Tᶜ ∧ ∀ b ∈ F, SemiconjBy θ.1 b (shift g b.1) := by
  classical
  have this (t : Finset 𝔄) (I : Finset Site) : ∃ (π : Laurent.Sym) (θ : 𝔄), (moved π).Finite ∧ moved π ⊆ Tᶜ ∧ (∀ s ∈ I, π s = g s) ∧ IsUnit θ ∧
      Lies (T ∪ I)ᶜ θ ∧ ∀ x ∈ t, SemiconjBy (O.swap π * O.word ρ θ) (O.word ρ x) (O.word ρ (g • x)) := by
    obtain ⟨I₀, h⟩ := W.swaps t
    obtain ⟨π, fin, m, ag⟩ := RamanujanBound.DeFinettiTheory.exists_finitary g (I ∪ I₀)
    obtain ⟨θ, u, o, e⟩ := h (π⁻¹ * g) (T ∪ ↑(I ∪ I₀)) (c.union (Finset.countable_toSet _)) (by grind) <| by
      rintro s (k | k) <;> rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      exacts [(f s k).trans (not_not.1 fun n => m n (f s k)).symm, (ag s k).symm]
    refine ⟨π, θ, fin, fun s n k => m n (f s k), by grind, u, o.mono (by grind), fun x k => ?_⟩
    rw [SemiconjBy, mul_assoc, ← map_mul, e x k, map_mul, ← mul_assoc, O.swap_word ρ _ fin, smul_smul, mul_inv_cancel_left, mul_assoc]
  choose π θ fin m ag u o sw using this
  let A (t : Finset 𝔄 × Finset Site) : Subring (Laurent.Sym → Op M) :=
    { carrier := {b | SemiconjBy (O.swap (π t.1 t.2) * O.word ρ (θ t.1 t.2)) b (shift g b)}
      mul_mem' := SemiconjBy.mul_right, one_mem' := SemiconjBy.one_right _, add_mem' := SemiconjBy.add_right, zero_mem' := SemiconjBy.zero_right _
      neg_mem' := SemiconjBy.neg_right }
  obtain ⟨⟨t, I⟩, h⟩ := (F.eventually_all.2 fun b _ => eventually_mem (l := atTop ×ˢ atTop) b.2 A
    (fun a _ => ((eventually_ge_atTop {a}).prod_inl _).mono fun t h => show SemiconjBy _ _ _ by rw [shift_word]; exact sw t.1 t.2 a (by simpa using h))
    fun σ k _ => ((eventually_ge_atTop k.toFinset).prod_inr _).mono fun t h => SemiconjBy.mul_left (y := O.swap σ) (by
      rw [SemiconjBy, shift_swap, O.swap_mul (fin ..) k, conj_congr fun s n => ag _ _ s (h (k.mem_toFinset.2 n)), O.swap_mul (moved_conj g _ ▸ k.image g) (fin ..)])
        (O.commute_swap ρ (o ..) k (Set.disjoint_left.2 fun s p q => p (.inr (h (k.mem_toFinset.2 q))))).symm).exists
  have i := moved_inv _ ▸ fin t I
  refine ⟨(⟨_, swap_mem (fin t I) le_top⟩ : O.ops ρ .univ) * (O.word ρ).codRestrict _ (fun a => word_mem (NRing.lies a)) (θ t I), .mul (isUnit_iff_exists.2
    ⟨⟨_, swap_mem i le_top⟩, Subtype.ext (by simp [O.swap_mul (fin t I) i]), Subtype.ext (by simp [O.swap_mul i (fin t I)])⟩) ((u t I).map _),
    mul_mem (swap_mem (fin t I) (m t I)) (word_mem ((o t I).mono (by simp))), h⟩

instance : MulSemiringAction Laurent.Sym (O.ops ρ .univ) where
  smul g b := ⟨shift g b.1, ops_mono le_top (shift_mem b.2 g)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

variable (O ρ) in
def incl : 𝔄 →+* O.ops ρ .univ := (O.word ρ).codRestrict _ fun a => word_mem (NRing.lies a)

variable (O) in
noncomputable def register (W : Words K 𝔄) (h : Multiplies (‖ρ ·‖)) : Register K (O.ops ρ .univ) where
  ops S := (O.ops ρ S).comap (Subring.subtype _)
  mono _ _ l _ m := ops_mono l m
  exists_ops b := (exists_countable b.2).imp fun _ => And.right
  copy g m := shift_mem m g
  fixed {S b g} m f := Subtype.ext <| show shift g b.1 = b.1 from mem_of m ((shift g).eqLocus (.id _)) (fun _ l => by simp [l.fixed f]) fun _ _ l => by simp [conj_eq fun _ n => f _ (l n)]
  const := (O.incl ρ).comp W.const
  const_smul g x := Subtype.ext ((congrArg (O.word ρ) (W.const_smul g x)).trans (O.shift_word ..).symm)
  const_comm {S b x} m l := Subtype.ext <| mem_of m (.centralizer {O.word ρ (W.const x)}) (fun _ k _ e => e ▸ (k.apart (lies_const W l) disjoint_compl_right).comm.symm.map _)
    (fun _ p k _ e => e ▸ (O.commute_swap ρ (lies_const W l) p (disjoint_compl_left.mono_right k)).symm) _ rfl
  inner g _ F c f := (exists_inner W F c f).imp fun _ h => ⟨h.1, exists_countable h.2.1, fun b m => Subtype.ext (h.2.2 b m)⟩
  r b := ‖b.1 1‖
  r_const := RamanujanBound.norm_action ((Pi.evalRingHom (fun _ : Laurent.Sym => Op M) 1).comp ((O.word ρ).comp W.const))
  r_mul {S T x y} d a b := by
    obtain ⟨⟨S, s, c, a⟩, T, t, c', b⟩ := And.intro (exists_countable a) (exists_countable b)
    obtain ⟨χ, a, b, n, (p : _ = x.1 1), (q : _ = y.1 1), k, -⟩ := exists_words W h.symm (V := ∅) (by simp [c, c']) (d.mono s t) (by simp) a b
    change ‖x.1 1 * y.1 1 - y.1 1 * x.1 1‖ = 0 ∧ ‖x.1 1 * y.1 1‖ = _
    simp only [← p, ← q, ← map_mul, n, k.comm.symm.eq, sub_self]; exact ⟨Hall.IsRank.zero, h.mul k⟩
  r_line {S T x y} E d a b l i := by
    obtain ⟨⟨S, s, c, a⟩, T, t, c', b⟩ := And.intro (exists_countable a) (exists_countable b)
    obtain ⟨V, v, cV, l⟩ := (lies_pi.2 fun i => lies_pi.2 fun j => lies_const W (l i j)).exists_countable
    obtain ⟨χ, a, b, n, (p : _ = x.1 1), (q : _ = y.1 1), k, e⟩ := exists_words W h.symm ((c.union c').union cV) (d.mono s t)
      (disjoint_compl_right.mono (Set.union_subset_union s t) v) a b
    replace e (i j) := e _ ((l.apply i).apply j)
    change ‖O.word ρ _ 1 * x.1 1 + O.word ρ _ 1 * y.1 1‖ = _
    simp only [word_one, ← p, ← q, ← (e ..).1, ← map_mul, ← map_add, n]; exact h.line (E.map W.const) k (fun i j => (e i j).2) i

end Orders

end FormsAsCovers.Bound.Field.Realise

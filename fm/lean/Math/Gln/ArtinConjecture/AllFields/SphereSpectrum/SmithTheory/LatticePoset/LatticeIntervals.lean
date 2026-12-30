import Mathlib
noncomputable section
open scoped Classical Pointwise
open Module
namespace ArtinAllFields.SphereSpectrum.SmithTheory.LatticePosetChains
section
variable {V H : Type} [AddCommGroup V] [Group H] [DistribMulAction H V] {n : ℕ} {Λ A B C : AddSubgroup V}

def Abs (n : ℕ) (A B : AddSubgroup V) : Prop := ∃ k : ℕ, ∀ x ∈ A, n ^ k • x ∈ B

theorem Abs.of_le (h : A ≤ B) : Abs n A B := ⟨0, fun x m => by simpa using h m⟩
theorem Abs.trans : Abs n A B → Abs n B C → Abs n A C := fun ⟨j, a⟩ ⟨k, b⟩ => ⟨k + j, fun x m => by rw [pow_add, mul_smul]; exact b _ (a x m)⟩
theorem Abs.ev : Abs n A B → ∀ᶠ k : ℕ in .atTop, ∀ x ∈ A, n ^ k • x ∈ B := fun ⟨j, a⟩ =>
  (Filter.eventually_ge_atTop j).mono fun k l x m => by rw [← pow_sub_mul_pow n l, mul_smul]; exact nsmul_mem (a x m) _
theorem Abs.inf (a : Abs n A B) (b : Abs n A C) : Abs n A (B ⊓ C) := (a.ev.and b.ev).exists.imp fun _ h x m => ⟨h.1 x m, h.2 x m⟩
theorem Abs.smul (a : Abs n A B) (g : H) : Abs n (g • A) (g • B) := a.imp fun k h => by
  rintro _ ⟨x, m, rfl⟩; exact ⟨_, h x m, map_nsmul ..⟩

@[ext] structure LatticeInterval (n : ℕ) (Λ : AddSubgroup V) where
  lo : AddSubgroup V
  hi : AddSubgroup V
  le : lo ≤ hi
  mul : ∀ x ∈ hi, n • x ∈ lo
  full : Abs n Λ lo
  bdd : Abs n hi Λ

namespace LatticeInterval
instance : PartialOrder (LatticeInterval n Λ) :=
  .lift (fun x => (OrderDual.toDual x.lo, x.hi)) fun _ _ e => LatticeInterval.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

def pt (a : Abs n Λ A) (b : Abs n A Λ) : LatticeInterval n Λ := ⟨A, A, le_rfl, fun _ m => nsmul_mem m _, a, b⟩
instance instInhabited : Inhabited (LatticeInterval n Λ) := ⟨pt (.of_le le_rfl) (.of_le le_rfl)⟩

def meet : LatticeInterval n Λ →o LatticeInterval n Λ →o LatticeInterval n Λ :=
  ⟨fun y => ⟨fun x => ⟨x.lo ⊓ y.lo, x.hi ⊓ y.hi, inf_le_inf x.le y.le, fun _ m => ⟨x.mul _ m.1, y.mul _ m.2⟩, x.full.inf y.full,
    (Abs.of_le inf_le_left).trans x.bdd⟩, fun _ _ l => ⟨fun _ m => ⟨l.1 m.1, m.2⟩, fun _ m => ⟨l.2 m.1, m.2⟩⟩⟩,
    fun _ _ l _ => ⟨fun _ m => ⟨m.1, l.1 m.2⟩, fun _ m => ⟨m.1, l.2 m.2⟩⟩⟩

theorem contract (s : Finset (LatticeInterval n Λ)) :
    ∃ (φ ψ : LatticeInterval n Λ →o LatticeInterval n Λ) (c : LatticeInterval n Λ), Relation.EqvGen (· ≤ ·) φ ψ ∧ ∀ x ∈ s, φ x = x ∧ ψ x = c := by
  obtain ⟨A, a, b, c⟩ : ∃ A, Abs n Λ A ∧ A ≤ Λ ∧ ∀ x ∈ s, A ≤ x.lo :=
    ⟨Λ ⊓ s.inf lo, (Abs.of_le le_rfl).inf (Finset.inf_induction (.of_le le_top) (fun _ a _ b => a.inf b) fun x _ => x.full), inf_le_left,
      fun _ m => inf_le_right.trans (Finset.inf_le m)⟩
  obtain ⟨M, e⟩ : ∃ M : ℕ → AddSubgroup V, ∀ k x, x ∈ M k ↔ n ^ k • x ∈ A := ⟨fun k => A.comap (nsmulAddMonoidHom (n ^ k)), fun _ _ => .rfl⟩
  let y (k) : LatticeInterval n Λ := pt (A := M k) (a.trans (.of_le fun x m => (e k x).2 (nsmul_mem m _))) ⟨k, fun x m => b ((e k x).1 m)⟩
  have path (k) : Relation.EqvGen (· ≤ ·) (meet (y k)) (meet (y 0)) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      have l : M k ≤ M (k + 1) := fun x m => by rw [e, pow_succ', mul_smul]; exact nsmul_mem ((e k x).1 m) _
      let z : LatticeInterval n Λ := ⟨M k, M (k + 1), l, fun x m => by rwa [e, smul_smul, ← pow_succ, ← e], (y k).full, (y (k + 1)).bdd⟩
      exact .trans _ (meet z) _ (.rel _ _ (meet.mono ⟨l, le_rfl⟩)) (.trans _ (meet (y k)) _ (.symm _ _ (.rel _ _ (meet.mono ⟨le_rfl, l⟩))) ih)
  obtain ⟨k, hk⟩ := (s.eventually_all.2 fun x _ => (x.bdd.trans a).ev).exists
  refine ⟨_, _, y 0, path k, fun x m => ?_⟩
  have u : x.hi ≤ M k := fun v q => (e k v).2 (hk x m v q)
  have l : M 0 ≤ x.lo := fun v q => c x m (by simpa [e] using q)
  exact ⟨LatticeInterval.ext (inf_eq_left.2 (x.le.trans u)) (inf_eq_left.2 u), LatticeInterval.ext (inf_eq_right.2 l) (inf_eq_right.2 (l.trans x.le))⟩

variable (h : ∀ g : H, Abs n (g • Λ) Λ)

@[simps] def move (g : H) (x : LatticeInterval n Λ) : LatticeInterval n Λ :=
  ⟨g • x.lo, g • x.hi, AddSubgroup.map_mono x.le, by rintro _ ⟨v, m, rfl⟩; exact ⟨_, x.mul v m, map_nsmul ..⟩,
    by simpa using ((h g⁻¹).trans x.full).smul g, (x.bdd.smul g).trans (h g)⟩

def act : H →* LatticeInterval n Λ ≃o LatticeInterval n Λ := .mk' (fun g => ⟨⟨move h g, move h g⁻¹, fun _ => by ext1 <;> simp, fun _ => by ext1 <;> simp⟩,
  and_congr AddSubgroup.pointwise_smul_le_pointwise_smul_iff AddSubgroup.pointwise_smul_le_pointwise_smul_iff⟩) fun a b =>
    RelIso.ext fun x => LatticeInterval.ext (mul_smul a b x.lo) (mul_smul a b x.hi)

theorem act_lo (g x) : (act h g x).lo = g • x.lo := rfl
theorem act_hi (g x) : (act h g x).hi = g • x.hi := rfl

theorem stab (x : LatticeInterval n Λ) : ∃ k : ℕ, ∀ g, act h g x = x → ∀ v ∈ Λ, n ^ k • g • v ∈ Λ := by
  obtain ⟨j, a⟩ := x.full
  obtain ⟨k, b⟩ := x.bdd
  refine ⟨k + j, fun g e v m => ?_⟩
  rw [pow_add, mul_smul]
  exact b _ (x.le ((congrArg lo e).le ⟨_, a v m, map_nsmul ..⟩))

open ArithmeticFunction (cardFactors cardFactors_mul)
def rank (x : LatticeInterval n Λ) : ℕ := cardFactors (x.lo.relIndex x.hi)
theorem rank_act (g x) : rank (act h g x) = rank x := congrArg cardFactors (AddSubgroup.relIndex_pointwise_smul ..)

variable [Module ℚ V] [FiniteDimensional ℚ V] (n0 : n ≠ 0)
include n0

theorem index_dvd (x : LatticeInterval n Λ) : x.lo.relIndex x.hi ∣ n ^ finrank ℚ V := by
  have := IsAddTorsionFree.of_module_rat V
  let Q := x.hi ⧸ x.lo.addSubgroupOf x.hi
  have key (s : Finset Q) : ∃ U : AddSubgroup Q, (s : Set Q) ⊆ U ∧ Nat.card U ∣ n ^ finrank ℚ V := by
    let L := Submodule.span ℤ (s.image fun q : Q => q.out.1 : Set V)
    have le : L ≤ x.hi.toIntSubmodule := Submodule.span_le.2 fun _ m => by obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m; exact q.out.2
    let f : L →+ Q := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion (H := L.toAddSubgroup) le)
    refine ⟨f.range, fun q m => ⟨⟨q.out.1, Submodule.subset_span (Finset.mem_image_of_mem _ m)⟩, q.out_eq⟩, ?_⟩
    have a : (nsmulAddMonoidHom n).range ≤ f.ker := by rintro _ ⟨v, rfl⟩; exact (QuotientAddGroup.eq_zero_iff _).2 (x.mul _ (le v.2))
    replace a := AddSubgroup.index_dvd_of_le a
    rw [AddSubgroup.index_ker, AddSubgroup.index_range_nsmul] at a
    refine a.trans (pow_dvd_pow n ?_)
    simpa using ((LinearIndependent.iff_fractionRing ℤ ℚ).1 ((finBasis ℤ L).linearIndependent.map' L.subtype L.ker_subtype)).fintype_card_le_finrank
  have pos := pow_ne_zero (finrank ℚ V) n0
  have : Fintype Q := fintypeOfFinsetCardLe (n ^ finrank ℚ V) fun s => by
    obtain ⟨U, a, b⟩ := key s
    have f : Finite U := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero pos b)
    simpa using (Nat.card_mono f a).trans (Nat.le_of_dvd pos.bot_lt b)
  obtain ⟨U, a, b⟩ := key .univ
  rwa [show U = ⊤ from top_unique fun q _ => a (Finset.mem_univ q), AddSubgroup.card_top] at b

theorem rank_le (x : LatticeInterval n Λ) : rank x ≤ finrank ℚ V * cardFactors n := by
  obtain ⟨c, e⟩ := index_dvd n0 x
  have ne := mul_ne_zero_iff.1 (e ▸ pow_ne_zero _ n0)
  rw [← ArithmeticFunction.cardFactors_pow, e, cardFactors_mul ne.1 ne.2]; exact Nat.le_add_right ..

theorem rank_mono : StrictMono (rank (n := n) (Λ := Λ)) := fun x y l => by
  have a : y.lo ≤ x.lo := l.le.1
  have ne := ne_zero_of_dvd_ne_zero (pow_ne_zero _ n0) (index_dvd n0 y)
  unfold rank
  rw [← AddSubgroup.relIndex_mul_relIndex y.lo x.hi y.hi (a.trans x.le) l.le.2, ← AddSubgroup.relIndex_mul_relIndex _ _ _ a x.le] at ne ⊢
  obtain ⟨u, w⟩ := mul_ne_zero_iff.1 ne
  obtain ⟨s, t⟩ := mul_ne_zero_iff.1 u
  rw [cardFactors_mul u w, cardFactors_mul s t]
  have z {A B : AddSubgroup V} (ne : A.relIndex B ≠ 0) (e : cardFactors (A.relIndex B) = 0) : B ≤ A :=
    AddSubgroup.relIndex_eq_one.1 ((ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.1 e).resolve_left ne)
  by_contra c
  exact l.not_ge ⟨@z y.lo x.lo s (by omega), @z x.hi y.hi w (by omega)⟩
end LatticeInterval
end

variable (K : Type) [Field K] [NumberField K] (N n : ℕ)

def ring : Subring K := ⨅ (w : Valuation K (WithZero (Multiplicative ℤ))) (_ : w n < 1), w.integer
def std : AddSubgroup (Fin N → K) := .pi .univ fun _ => (ring K n).toAddSubgroup

variable {K N n} in
theorem mem_ring {x} : x ∈ ring K n ↔ ∀ w : Valuation K (WithZero (Multiplicative ℤ)), w n < 1 → w x ≤ 1 := by
  simp only [ring, Subring.mem_iInf]; rfl

theorem absorb (x : K) : ∀ᶠ k : ℕ in .atTop, (n : K) ^ k * x ∈ ring K n := by
  have key (m : ℕ) : ∃ k : ℕ, (n : K) ^ k / m ∈ ring K n := by
    induction m using Nat.recOnMul with
    | zero | one => exact ⟨0, by simp⟩
    | mul a b u v => obtain ⟨j, u⟩ := u; obtain ⟨k, v⟩ := v; exact ⟨j + k, by convert mul_mem u v using 1; push_cast; ring⟩
    | prime q hq =>
      refine ⟨1, ?_⟩
      obtain c | ⟨c, e⟩ := Nat.coprime_or_dvd_of_prime hq n
      swap; · convert natCast_mem (ring K n) c; simp [e, hq.ne_zero]
      refine mem_ring.2 fun w l => ?_
      obtain ⟨a, b, e⟩ := c.cast (R := w.integer)
      replace e : (a : K) * q + b * n = 1 := congrArg Subtype.val e
      have lt (a : w.integer) {x} (l : w x < 1) : w (a * x) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' a.2).trans_lt l
      rw [pow_one, map_div₀]
      exact div_le_one_of_le₀ (not_lt.1 fun c => by simpa [e] using w.map_add_lt (lt a (c.trans l)) (lt b l)) zero_le'
  obtain ⟨m, y, m0, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ x)).exists_nsmul_eq (NumberField.RingOfIntegers K)
  have i : m • x ∈ ring K n := e ▸ mem_ring.2 fun w _ => (Valuation.integer.integers w).mem_of_integral y.isIntegral_coe.tower_top
  obtain ⟨j, h⟩ := key m
  filter_upwards [Filter.eventually_ge_atTop j] with k l
  convert mul_mem (pow_mem (natCast_mem _ n) (k - j)) (mul_mem h i) using 1
  rw [← pow_sub_mul_pow _ l, nsmul_eq_mul]; field_simp

theorem abs_gl (γ : GL (Fin N) K) : Abs n (γ • std K N n) (std K N n) := by
  obtain ⟨k, h⟩ := (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => absorb K n (γ.val i j)).exists
  refine ⟨k, ?_⟩
  rintro _ ⟨x, m, rfl⟩ i -
  change n ^ k • ∑ j, γ.val i j * x j ∈ ring K n
  rw [Finset.smul_sum]
  exact sum_mem fun j _ => by simpa [mul_assoc] using mul_mem (h i j) (m j trivial)

theorem abs_gal {G : Type} [Group G] [MulSemiringAction G K] (τ : G) : Abs n (τ • std K N n) (std K N n) := .of_le <| by
  rintro _ ⟨x, m, rfl⟩ i -
  exact mem_ring.2 fun w l => mem_ring.1 (m i trivial) (w.comap (MulSemiringAction.toRingHom G K τ)) (by rwa [Valuation.comap_apply, map_natCast])

end ArtinAllFields.SphereSpectrum.SmithTheory.LatticePosetChains

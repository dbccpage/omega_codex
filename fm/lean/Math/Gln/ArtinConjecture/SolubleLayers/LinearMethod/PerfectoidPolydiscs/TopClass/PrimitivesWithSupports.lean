import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
variable {ι : Type} [Fintype ι] {A B V : Set (Pt p R)} {φ ψ : AlexanderSpanierDeRhamCochain p R} {r r' : ℝ} {x : Pt p R} {a : R}

namespace Top
def con (x : Pt p R) : RingCon (AlexanderSpanierDeRhamCochain p R) :=
  (TwoSidedIdeal.mk' (deRhamComplex.null x : Set (AlexanderSpanierDeRhamCochain p R)) (zero_mem _) add_mem neg_mem (AlexanderSpanierDeRhamCochain.mul_null _) (AlexanderSpanierDeRhamCochain.null_mul · _)).ringCon

def CochainStalk (x : Pt p R) : Type := (con x).Quotient
instance : Ring (CochainStalk x) := inferInstanceAs (Ring (con x).Quotient)
instance : Algebra ℂ_[p] (CochainStalk x) := inferInstanceAs (Algebra ℂ_[p] (con x).Quotient)

def st (x : Pt p R) : AlexanderSpanierDeRhamCochain p R →ₐ[ℂ_[p]] CochainStalk x := ⟨(con x).mk', fun _ => rfl⟩

theorem st_eq : st x φ = st x ψ ↔ φ - ψ ∈ deRhamComplex.null x := (con x).eq
theorem null_iff : φ ∈ deRhamComplex.null x ↔ st x φ = 0 := by rw [← map_zero (st x), st_eq, sub_zero]
theorem d_eq : deRhamComplex.d φ = AlexanderSpanierDeRhamCochain.D φ := rfl
theorem st_D (h : deRhamComplex.d φ ∈ deRhamComplex.null x) : st x (AlexanderSpanierDeRhamCochain.D φ) = 0 := null_iff.1 h

theorem st_step {g : Pt p R → ℂ_[p]} {c} (h : ∀ᶠ y in 𝓝 x, g y = c) : st x (AlexanderSpanierDeRhamCochain.step g) = algebraMap _ _ c := by
  rw [← (st x).commutes, ← AlexanderSpanierDeRhamCochain.step.commutes, st_eq, ← map_sub]; exact AlexanderSpanierDeRhamCochain.null_step (h.mono fun _ => sub_eq_zero.2)

theorem st_in (h : x a < r) : st x (AlexanderSpanierDeRhamCochain.ind {y | y a ≤ r}) = 1 :=
  (st_step (c := 1) ((((Pt.continuous_val a).tendsto x).eventually_le_const h).mono (by simp +contextual))).trans (map_one _)
theorem st_out (h : r < x a) : st x (AlexanderSpanierDeRhamCochain.ind {y | y a ≤ r}) = 0 :=
  null_iff.1 (AlexanderSpanierDeRhamCochain.null_ind ((((Pt.continuous_val a).tendsto x).eventually_const_lt h).mono fun _ => not_le.2))
theorem stalk_rim_eq_zero (h : x a ≠ r) : st x (AlexanderSpanierDeRhamCochain.radialCocycle r a) = 0 := null_iff.1 (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne h)
theorem top_null (h : x a ≠ r) : AlexanderSpanierDeRhamCochain.top r a ∈ deRhamComplex.null x := AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne h) _

theorem st_dlog (h : 0 < r) (h' : 0 < r') (l : r < x a) (l' : r' < x a) : st x (AlexanderSpanierDeRhamCochain.dlog r a) = st x (AlexanderSpanierDeRhamCochain.dlog r' a) := by
  rw [st_eq, AlexanderSpanierDeRhamCochain.dlog, AlexanderSpanierDeRhamCochain.dlog, ← sub_mul, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.inv, ← map_sub]
  refine AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_fn ?_) _
  filter_upwards [(x.tendsto_coord a).eventually_const_lt l, (x.tendsto_coord a).eventually_const_lt l'] with u b c
  simp [CylinderFunction.inv_apply, h, h', b, c]

theorem dlog_deg : (AlexanderSpanierDeRhamCochain.dlog r a : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg 1 := by
  simpa only [zero_add, AlexanderSpanierDeRhamCochain.dlog, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.var] using AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn (p := p) (.inv r a)) (AlexanderSpanierDeRhamCochain.deg_D (AlexanderSpanierDeRhamCochain.deg_fn (.X a)))
theorem dlog_reg (h : r < x a) : AlexanderSpanierDeRhamCochain.dlog r a ∈ deRhamComplex.reg x := AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv h) (AlexanderSpanierDeRhamCochain.reg_D (AlexanderSpanierDeRhamCochain.reg_var a))
theorem dlog_cocycle (h : ∀ x ∈ Z, r < x a) : deRhamComplex.Cocycle Z 1 (AlexanderSpanierDeRhamCochain.dlog r a) :=
  ⟨dlog_deg, fun x m => dlog_reg (h x m), fun _ _ => by simp [d_eq, AlexanderSpanierDeRhamCochain.D_dlog]⟩

theorem dlog_mul_rim_eq_neg_top : (AlexanderSpanierDeRhamCochain.dlog (r / 2) a * AlexanderSpanierDeRhamCochain.radialCocycle r a : AlexanderSpanierDeRhamCochain p R) = -AlexanderSpanierDeRhamCochain.top r a := by
  rw [AlexanderSpanierDeRhamCochain.top, AlexanderSpanierDeRhamCochain.dlog_eq, AlexanderSpanierDeRhamCochain.mul_form (k := 1) (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := ∅) r a).deg (Submodule.subset_span ⟨.inv (r / 2) a, [a], rfl, by simp⟩)]; simp

theorem cocycle (h : deRhamComplex.Closed Z k φ) : deRhamComplex.Cocycle Z k φ := ⟨h.deg, h.reg, h.closed⟩
theorem one_cocycle : deRhamComplex.Cocycle Z 0 1 := by rw [← map_one AlexanderSpanierDeRhamCochain.step]; exact AlexanderSpanierDeRhamCochain.const_cocycle 1

theorem closed_of (h : deRhamComplex.Cocycle Z k φ) (c : IsCompact (Z ∩ A)) (n : ∀ x ∈ Z, x ∉ A → φ ∈ deRhamComplex.null x) : deRhamComplex.Closed Z k φ :=
  ⟨⟨h.deg, h.reg, _, inter_subset_left, c, fun x m => n x m.1 fun a => m.2 ⟨m.1, a⟩⟩, h.closed⟩

theorem exact_null (d : φ ∈ deRhamComplex.deg k) (h : deRhamComplex.NullOn Z φ) : deRhamComplex.Exact Z k φ := ⟨d, 0, Cx.Closed.zero.1, by simpa⟩

theorem list_cocycle {φ : ι → AlexanderSpanierDeRhamCochain p R} (c : ∀ i, deRhamComplex.Cocycle Z k (φ i)) (s : List ι) : deRhamComplex.Cocycle Z (k * s.length) (s.map φ).prod := by
  induction s with
  | nil => simpa using one_cocycle
  | cons i s ih => simpa [mul_add, add_comm] using (c i).mul ih

theorem prod_cocycle {φ : ι → AlexanderSpanierDeRhamCochain p R} (c : ∀ i, deRhamComplex.Cocycle Z k (φ i)) : deRhamComplex.Cocycle Z (k * Fintype.card ι) (AlexanderSpanierDeRhamCochain.prod φ) := by
  simpa [AlexanderSpanierDeRhamCochain.prod] using list_cocycle c Finset.univ.toList

theorem list_null {φ : ι → AlexanderSpanierDeRhamCochain p R} {i} {s : List ι} (m : i ∈ s) (h : φ i ∈ deRhamComplex.null x) : (s.map φ).prod ∈ deRhamComplex.null x := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m; simp [null_iff, null_iff.1 h]

theorem prod_null {φ : ι → AlexanderSpanierDeRhamCochain p R} (i) (h : φ i ∈ deRhamComplex.null x) : AlexanderSpanierDeRhamCochain.prod φ ∈ deRhamComplex.null x := list_null (by simp) h

theorem map_prod (φ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.map f (AlexanderSpanierDeRhamCochain.prod φ) = AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.map f (φ i) := by
  rw [AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]; rfl

theorem prod_smul (c : ι → ℂ_[p]) (φ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.prod (fun i => c i • φ i) = (∏ i, c i) • AlexanderSpanierDeRhamCochain.prod φ := by
  rw [AlexanderSpanierDeRhamCochain.prod, AlexanderSpanierDeRhamCochain.prod, ← Finset.prod_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons i s ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
end Top
open Top

namespace ChainIn
theorem of (c : deRhamComplex.Cocycle Z k φ) (n : deRhamComplex.NullOn (Z \ A) φ) : ChainIn Z A k φ := ⟨c.deg, c.reg, fun x a b => n x ⟨a, b⟩⟩
theorem mono (h : ChainIn Z A k φ) (s : V ⊆ Z) (le : V ∩ A ⊆ B) : ChainIn V B k φ :=
  ⟨h.1, fun x m => h.2 x (s m), fun x m n => h.3 x (s m) fun a => n (le ⟨m, a⟩)⟩
theorem smul (h : ChainIn Z A k φ) (c : ℂ_[p]) : ChainIn Z A k (c • φ) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_smul h.1 c, fun x m => AlexanderSpanierDeRhamCochain.reg_smul (h.2 x m) c, fun x m n => AlexanderSpanierDeRhamCochain.null_smul (h.3 x m n) c⟩
theorem mul (h : ChainIn Z A k φ) (h' : ChainIn Z B l ψ) : ChainIn Z (A ∩ B) (k + l) (φ * ψ) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 h'.1, fun x m => AlexanderSpanierDeRhamCochain.reg_mul (h.2 x m) (h'.2 x m),
    fun x m n => (not_and_or.1 n).elim (fun n => AlexanderSpanierDeRhamCochain.null_mul (h.3 x m n) _) fun n => AlexanderSpanierDeRhamCochain.mul_null _ (h'.3 x m n)⟩

theorem mul_dlog (h : ChainIn Z A k φ) (lt : ∀ x ∈ A, r < x a) : ChainIn Z A (k + 1) (φ * AlexanderSpanierDeRhamCochain.dlog r a) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 dlog_deg, fun x m => (em (x ∈ A)).elim (fun n => AlexanderSpanierDeRhamCochain.reg_mul (h.2 x m) (dlog_reg (lt x n)))
    fun n => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.null_mul (h.3 x m n) _), fun x m n => AlexanderSpanierDeRhamCochain.null_mul (h.3 x m n) _⟩

theorem chain (e : ChainIn Z V l ψ) (le : V ⊆ Z) (h : deRhamComplex.Chain V k φ) : deRhamComplex.Chain Z (k + l) (φ * ψ) := by
  obtain ⟨K, s, c, n⟩ := h.supp
  refine ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 e.1, fun x m => ?_, K, s.trans le, c, fun x m => ?_⟩ <;> by_cases v : x ∈ V
  exacts [AlexanderSpanierDeRhamCochain.reg_mul (h.2 x v) (e.2 x m), AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (e.3 x m v)), AlexanderSpanierDeRhamCochain.null_mul (n x ⟨v, m.2⟩) _, AlexanderSpanierDeRhamCochain.mul_null _ (e.3 x m.1 v)]
end ChainIn

theorem Top.closed_mul (h : deRhamComplex.Closed V k φ) (le : V ⊆ Z) (c : deRhamComplex.Cocycle Z l ψ) (n : deRhamComplex.NullOn (Z \ V) ψ) : deRhamComplex.Closed Z (k + l) (φ * ψ) := by
  refine ⟨(ChainIn.of c n).chain le h.1, fun x m => ?_⟩
  by_cases v : x ∈ V
  exacts [by simp [null_iff, d_eq, AlexanderSpanierDeRhamCochain.D_mul h.deg, st_D (h.2 x v), st_D (c.3 x m)], AlexanderSpanierDeRhamCochain.null_D (AlexanderSpanierDeRhamCochain.mul_null _ (n x ⟨m, v⟩))]

theorem Top.exact_mul (h : deRhamComplex.Exact V k φ) (le : V ⊆ Z) (c : deRhamComplex.Cocycle Z l ψ) (n : deRhamComplex.NullOn (Z \ V) ψ) : deRhamComplex.Exact Z (k + l) (φ * ψ) := by
  obtain ⟨d, b, hb, e⟩ := h
  refine ⟨AlexanderSpanierDeRhamCochain.deg_mul d c.1, _, add_sub_right_comm k l 1 ▸ (ChainIn.of c n).chain le hb, fun x m => ?_⟩
  rw [← st_eq, d_eq, AlexanderSpanierDeRhamCochain.D_mul hb.1]
  by_cases v : x ∈ V
  · simp [st_eq.2 (e x v), d_eq, st_D (c.3 x m)]
  · simp [null_iff.1 (n x ⟨m, v⟩), st_D (c.3 x m)]

namespace ExactIn
theorem anti (h : ExactIn Z A k φ) (s : V ⊆ Z) (le : V ∩ A ⊆ B) : ExactIn V B k φ := ⟨h.1, h.2.imp fun _ h => ⟨h.1.mono s le, fun x m => h.2 x (s m)⟩⟩
theorem mono (h : ExactIn Z A k φ) (le : Z ∩ A ⊆ B) : ExactIn Z B k φ := h.anti subset_rfl le
theorem of_null (d : φ ∈ deRhamComplex.deg k) (h : deRhamComplex.NullOn Z φ) : ExactIn Z A k φ := ⟨d, 0, ⟨zero_mem _, by simp, by simp⟩, by simpa⟩
theorem zero : ExactIn Z A k 0 := of_null (zero_mem _) fun _ _ => zero_mem _

theorem add (h : ExactIn Z A k φ) (h' : ExactIn Z A k ψ) : ExactIn Z A k (φ + ψ) :=
  let ⟨_, a, e⟩ := h.2; let ⟨_, b, e'⟩ := h'.2
  ⟨add_mem h.1 h'.1, _, ⟨add_mem a.1 b.1, fun x m => add_mem (a.2 x m) (b.2 x m), fun x m n => add_mem (a.3 x m n) (b.3 x m n)⟩,
    fun x m => by rw [map_add, add_sub_add_comm]; exact add_mem (e x m) (e' x m)⟩

theorem smul (h : ExactIn Z A k φ) (c : ℂ_[p]) : ExactIn Z A k (c • φ) :=
  let ⟨_, a, e⟩ := h.2; ⟨AlexanderSpanierDeRhamCochain.deg_smul h.1 c, _, a.smul c, fun x m => by rw [map_smul, ← smul_sub]; exact AlexanderSpanierDeRhamCochain.null_smul (e x m) c⟩

theorem map (h : ExactIn Z A k φ) (hf : MapsTo (Pt.comap f) Z' Z) : ExactIn Z' (Pt.comap f ⁻¹' A) k (AlexanderSpanierDeRhamCochain.map f φ) :=
  let ⟨b, a, e⟩ := h.2
  ⟨AlexanderSpanierDeRhamCochain.deg_map h.1, AlexanderSpanierDeRhamCochain.map f b, ⟨AlexanderSpanierDeRhamCochain.deg_map a.1, fun _ m => AlexanderSpanierDeRhamCochain.reg_map (a.2 _ (hf m)), fun _ m n => AlexanderSpanierDeRhamCochain.null_map (a.3 _ (hf m) n)⟩,
    fun x m => by rw [AlexanderSpanierDeRhamCochain.D_map, ← map_sub]; exact AlexanderSpanierDeRhamCochain.null_map (e _ (hf m))⟩

theorem mul_right (h : ExactIn Z A k φ) (c : deRhamComplex.Cocycle Z l ψ) (n : deRhamComplex.NullOn (Z \ B) ψ) : ExactIn Z (A ∩ B) (k + l) (φ * ψ) :=
  let ⟨_, a, e⟩ := h.2
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 c.1, _, add_sub_right_comm k l 1 ▸ a.mul (.of c n), fun x m => by simp [null_iff, AlexanderSpanierDeRhamCochain.D_mul a.1, st_eq.2 (e x m), st_D (c.3 x m)]⟩

theorem mul_left (h : ExactIn Z A k φ) (c : deRhamComplex.Cocycle Z l ψ) (n : deRhamComplex.NullOn (Z \ B) ψ) : ExactIn Z (A ∩ B) (l + k) (ψ * φ) :=
  let ⟨b, a, e⟩ := h.2
  ⟨AlexanderSpanierDeRhamCochain.deg_mul c.1 h.1, ψ * (-1 : ℂ_[p]) ^ l • b, by rw [add_sub_assoc, inter_comm]; exact .mul (.of c n) (a.smul _),
    fun x m => by simp [null_iff, AlexanderSpanierDeRhamCochain.D_mul c.1, st_eq.2 (e x m), st_D (c.3 x m), smul_smul, ← mul_zpow]⟩

theorem exact (h : ExactIn Z A k φ) (c : IsCompact (Z ∩ A)) : deRhamComplex.Exact Z k φ :=
  ⟨h.1, h.2.imp fun _ ⟨a, e⟩ => ⟨⟨a.1, a.2, _, inter_subset_left, c, fun x m => a.3 x m.1 fun a => m.2 ⟨m.1, a⟩⟩, e⟩⟩

theorem of_exact (h : deRhamComplex.Exact Z k φ) : ∃ A ⊆ Z, IsCompact A ∧ ExactIn Z A k φ :=
  let ⟨b, ⟨d, r, A, le, c, n⟩, e⟩ := h.2; ⟨A, le, c, h.1, b, ⟨d, r, fun x u v => n x ⟨u, v⟩⟩, e⟩

theorem cocycle (h : ExactIn Z A k φ) : deRhamComplex.Cocycle Z k φ :=
  let ⟨_, a, e⟩ := h.2
  ⟨h.1, fun x m => by simpa using add_mem (AlexanderSpanierDeRhamCochain.reg_of_null (e x m)) (AlexanderSpanierDeRhamCochain.reg_D (a.2 x m)), fun x m => by simpa [AlexanderSpanierDeRhamCochain.D_D, d_eq] using AlexanderSpanierDeRhamCochain.null_D (e x m)⟩

theorem null (h : ExactIn Z A k φ) : deRhamComplex.NullOn (Z \ A) φ := fun x m => by
  obtain ⟨_, a, e⟩ := h.2; simpa using add_mem (e x m.1) (AlexanderSpanierDeRhamCochain.null_D (a.3 x m.1 m.2))

theorem prod {A : ι → Set (Pt p R)} {φ ψ : ι → AlexanderSpanierDeRhamCochain p R} (h : ∀ i, ExactIn Z (A i) k (φ i - ψ i)) (c : ∀ i, deRhamComplex.Cocycle Z k (ψ i))
    (n : ∀ i, deRhamComplex.NullOn (Z \ A i) (ψ i)) : ExactIn Z (⋂ i, A i) (k * Fintype.card ι) (AlexanderSpanierDeRhamCochain.prod φ - AlexanderSpanierDeRhamCochain.prod ψ) := by
  suffices ∀ s : List ι, ExactIn Z (⋂ i ∈ s, A i) (k * s.length) ((s.map φ).prod - (s.map ψ).prod) by simpa [AlexanderSpanierDeRhamCochain.prod] using this Finset.univ.toList
  intro s
  induction s with
  | nil => simpa using zero
  | cons i s ih =>
    have := (h i).mul_right (B := ⋂ i ∈ s, A i) (list_cocycle c s) fun x m => by
      obtain ⟨j, a, b⟩ := not_forall₂.1 (mt mem_iInter₂.2 m.2); exact list_null a (n j x ⟨m.1, b⟩)
    convert this.add (((ih.mul_left (c i) (n i)).add (ih.mul_left (h i).cocycle (h i).null)).mono fun _ h => h.2.symm) using 1
    exacts [by simp, by simp; ring, by simp; noncomm_ring]

theorem base_mul {A ω} (h : ExactIn Z' A l ω) (pr : IsProper f (Z' ∩ A) Z) (hf : MapsTo (Pt.comap f) Z' Z) (c : deRhamComplex.Closed Z k φ) :
    deRhamComplex.Exact Z' (k + l) (AlexanderSpanierDeRhamCochain.map f φ * ω) :=
  let ⟨K, le, cp, n⟩ := c.supp
  (h.mul_left (B := Pt.comap f ⁻¹' K) ((Top.cocycle c).map hf) fun _ m => AlexanderSpanierDeRhamCochain.null_map (n _ ⟨hf m.1, m.2⟩)).exact (inter_assoc Z' _ _ ▸ pr.2 K le cp)
end ExactIn

namespace Top
theorem disc_in : ChainIn Z {x | x a ≤ r} 0 (AlexanderSpanierDeRhamCochain.ind {x | x a ≤ r}) := ⟨AlexanderSpanierDeRhamCochain.deg_ind _, fun _ _ => AlexanderSpanierDeRhamCochain.reg_step _, fun _ _ n => null_iff.2 (st_out (not_le.1 n))⟩

theorem ring_in : ChainIn Z {x | x a ∈ uIcc r r'} 0 (AlexanderSpanierDeRhamCochain.ind {x | x a ≤ r} - AlexanderSpanierDeRhamCochain.ind {x | x a ≤ r'}) := by
  refine ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_ind _) (AlexanderSpanierDeRhamCochain.deg_ind _), fun _ _ => sub_mem (AlexanderSpanierDeRhamCochain.reg_step _) (AlexanderSpanierDeRhamCochain.reg_step _), fun x _ n => st_eq.1 ?_⟩
  rcases not_and_or.1 n with h | h <;> simp only [not_le, lt_inf_iff, sup_lt_iff] at h
  exacts [by rw [st_in h.1, st_in h.2], by rw [st_out h.1, st_out h.2]]

theorem exactIn_rim_sub_rim (a : R) : ExactIn Z {x | x a ∈ uIcc r r'} 1 (AlexanderSpanierDeRhamCochain.radialCocycle r a - AlexanderSpanierDeRhamCochain.radialCocycle r' a) :=
  ⟨sub_mem (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := Z) _ _).1 (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := Z) _ _).1, _, ring_in, fun _ _ => by simp [AlexanderSpanierDeRhamCochain.radialCocycle]⟩

theorem st_top {ε} (h : 0 < ε) (l : ε < r) : st x (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.ind {x | x a ≤ r} * AlexanderSpanierDeRhamCochain.dlog ε a)) = st x (AlexanderSpanierDeRhamCochain.top r a) := by
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_ind _), AlexanderSpanierDeRhamCochain.D_dlog, mul_zero, smul_zero, add_zero, ← AlexanderSpanierDeRhamCochain.radialCocycle, AlexanderSpanierDeRhamCochain.top, map_mul, map_mul]
  by_cases e : x a = r
  · rw [st_dlog (r' := r / 2) h] <;> linarith
  · simp [stalk_rim_eq_zero e]

theorem top_radius (a : R) (h : 0 < r) (h' : 0 < r') : ExactIn Z {x | x a ∈ uIcc r r'} 2 (AlexanderSpanierDeRhamCochain.top r a - AlexanderSpanierDeRhamCochain.top r' a) := by
  obtain ⟨ε, e, l⟩ := exists_between (lt_min h h')
  exact ⟨sub_mem (AlexanderSpanierDeRhamCochain.top_cocycle (Z := Z) h a).1 (AlexanderSpanierDeRhamCochain.top_cocycle (Z := Z) h' a).1, _, ring_in.mul_dlog (a := a) fun _ m => l.trans_le m.1,
    fun _ _ => by simp only [← st_eq, sub_mul, map_sub, st_top e (lt_min_iff.1 l).1, st_top e (lt_min_iff.1 l).2]⟩

theorem proper_closed {W} (h : IsProper f Z' Z) (c : ClosedIn W Z') : IsProper f W Z := by
  obtain ⟨A, c, rfl⟩ := c
  exact ⟨fun _ m => h.1 m.1, fun V a b => by rw [above, inter_right_comm]; exact (h.2 V a b).inter_right c⟩

theorem proper_space (h : IsProper f Z' Z) (hZ : IsSpace Z) : IsSpace Z' := fun _ m =>
  let ⟨K, a, b, n⟩ := hZ _ (h.1 m)
  ⟨_, inter_subset_left, h.2 K a b, inter_mem self_mem_nhdsWithin ((Pt.continuous_comap f).continuousWithinAt.tendsto_nhdsWithin h.1 n)⟩
end Top
end ArtinSoluble.L.BerkovichSpaces

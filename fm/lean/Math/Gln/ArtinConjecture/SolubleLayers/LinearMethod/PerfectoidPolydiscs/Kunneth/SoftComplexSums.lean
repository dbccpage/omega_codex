import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.MayerVietoris
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
variable {X A J : Type} [TopologicalSpace X] [AddCommGroup A] {𝒞 : Cx X A} {Z V : Set X} {k : ℤ}

theorem exact_null {a : A} (d : a ∈ 𝒞.deg k) (h : 𝒞.NullOn Z a) : 𝒞.Exact Z k a := ⟨d, 0, Cx.Closed.zero.toChain, by simpa⟩
theorem exact_congr {a b : A} (h : 𝒞.Exact Z k (a - b)) : 𝒞.Exact Z k a ↔ 𝒞.Exact Z k b := ⟨fun e => by simpa using e.sub h, fun e => by simpa using h.add e⟩
theorem closedIn_of (c : IsClosed V) (l : V ⊆ Z) : ClosedIn V Z := ⟨V, c, (Set.inter_eq_right.2 l).symm⟩

section sum
variable (𝒞) (N : J → X → AddSubgroup A) (I : Set J)

def all (G : J → AddSubgroup A) : AddSubgroup (J →₀ A) where
  carrier := {ω | ∀ j, ω j ∈ G j}
  zero_mem' _ := zero_mem _
  add_mem' a b j := add_mem (a j) (b j)
  neg_mem' a j := neg_mem (a j)

abbrev part (j : J) : Cx X A := { 𝒞 with null := N j }

def directSumComplex : Cx X (J →₀ A) where
  d := Finsupp.mapRange.addMonoidHom 𝒞.d
  deg k := (Finsupp.supported A ℤ I).toAddSubgroup ⊓ all fun _ => 𝒞.deg k
  reg x := all fun _ => 𝒞.reg x
  null x := all (N · x)
  cut S := Finsupp.mapRange.addMonoidHom (𝒞.cut S)

variable {𝒞 N I} {ω : J →₀ A}

theorem soft_sum (h : ∀ j, (part 𝒞 N j).IsSoft) : (directSumComplex 𝒞 N I).IsSoft := by
  have op (G : J → X → AddSubgroup A) (ω : J →₀ A) (o : ∀ j, IsOpen {x | ω j ∈ G j x}) : IsOpen {x | ω ∈ all (G · x)} :=
    isOpen_iff_eventually.2 fun x m => (ω.support.eventually_all.2 fun j _ => (o j).eventually_mem (m j)).mono fun y H j =>
      (em _).elim (H j) fun n => Finsupp.notMem_support_iff.1 n ▸ zero_mem _
  exact ⟨fun a => Finsupp.ext fun j => (h j).d_d _, fun k l => eq_bot_iff.2 fun a m => Finsupp.ext fun j => ((h j).deg_neg k l).le (m.2 j),
    fun k a m => ⟨fun _ n => m.1 (Finsupp.support_mapRange (hf := map_zero _) n), fun j => (h j).d_deg k _ (m.2 j)⟩, fun x a m j => (h j).d_reg x _ (m j),
    fun x a m j => (h j).d_null x _ (m j), fun x a m j => (h j).le x (m j), fun k a m => op _ a fun j => (h j).isOpen_reg k _ (m.2 j),
    fun k a m => op _ a fun j => (h j).isOpen_null k _ (m.2 j), fun S k a m => ⟨fun _ n => m.1 (Finsupp.support_mapRange (hf := map_zero _) n), fun j => (h j).cut_deg S k _ (m.2 j)⟩,
    fun S x a m j => (h j).cut_reg S x _ (m j), fun S x a m j => (h j).cut_null S x _ (m j), fun S x a m j => (h j).cut_out S x _ m,
    fun S a => Finsupp.ext fun j => (h j).cut_compl S _⟩

theorem chain_sum : (directSumComplex 𝒞 N I).Chain Z k ω ↔ ↑ω.support ⊆ I ∧ ∀ j, (part 𝒞 N j).Chain Z k (ω j) := by
  refine ⟨fun h => ⟨h.deg.1, fun j => ⟨h.deg.2 j, fun x m => h.reg x m j, h.supp.imp fun _ k => ⟨k.1, k.2.1, fun x m => k.2.2 x m j⟩⟩⟩,
    fun ⟨s, h⟩ => ⟨⟨s, fun j => (h j).deg⟩, fun x m j => (h j).reg x m, ?_⟩⟩
  choose K a b c using fun j => (h j).supp
  exact ⟨_, Set.iUnion₂_subset fun j _ => a j, ω.support.isCompact_biUnion fun j _ => b j, fun x m j => (em (j ∈ ω.support)).elim
    (fun n => c j x ⟨m.1, fun e => m.2 (Set.mem_iUnion₂.2 ⟨j, n, e⟩)⟩) fun n => Finsupp.notMem_support_iff.1 n ▸ zero_mem _⟩

theorem closed_sum : (directSumComplex 𝒞 N I).Closed Z k ω ↔ ↑ω.support ⊆ I ∧ ∀ j, (part 𝒞 N j).Closed Z k (ω j) :=
  ⟨fun h => ⟨h.deg.1, fun j => ⟨(chain_sum.1 h.toChain).2 j, fun x m => h.closed x m j⟩⟩,
    fun h => ⟨chain_sum.2 ⟨h.1, fun j => (h.2 j).toChain⟩, fun x m j => (h.2 j).closed x m⟩⟩

theorem choose_fs {B : Type} [Zero B] (ω : J →₀ A) {P : J → A → B → Prop} (z : ∀ j, P j 0 0) (h : ∀ j, ∃ b, P j (ω j) b) :
    ∃ b : J →₀ B, b.support ⊆ ω.support ∧ ∀ j, P j (ω j) (b j) := by
  classical
  choose b h using h
  exact ⟨.indicator ω.support fun j _ => b j, Finsupp.support_indicator_subset _ _, fun j => by by_cases c : ω j = 0 <;> simp [c, z, h]⟩

theorem exact_sum (s : ↑ω.support ⊆ I) : (directSumComplex 𝒞 N I).Exact Z k ω ↔ ∀ j, (part 𝒞 N j).Exact Z k (ω j) := by
  refine ⟨fun ⟨d, b, c, n⟩ j => ⟨d.2 j, b j, (chain_sum.1 c).2 j, fun x m => n x m j⟩, fun h => ?_⟩
  obtain ⟨b, l, H⟩ := choose_fs ω (P := fun j a b => (part 𝒞 N j).Chain Z (k - 1) b ∧ (part 𝒞 N j).NullOn Z (a - 𝒞.d b))
    (fun j => ⟨Cx.Closed.zero.toChain, by simp [Cx.NullOn]⟩) fun j => (h j).prim
  exact ⟨⟨s, fun j => (h j).deg⟩, b, chain_sum.2 ⟨fun _ m => s (l m), fun j => (H j).1⟩, fun x m j => (H j).2 x m⟩
end sum

theorem chain_of {a b : A} {n} (c : 𝒞.Chain V k a) (l : V ⊆ Z) (h : 𝒞.IsSoft) (d : b ∈ 𝒞.deg n) (r : ∀ x, a ∈ 𝒞.reg x → b ∈ 𝒞.reg x)
    (z : ∀ x ∈ Z, (x ∈ V → a ∈ 𝒞.null x) → b ∈ 𝒞.null x) : 𝒞.Chain Z n b :=
  ⟨d, fun x m => (em _).elim (fun k => r x (c.reg x k)) fun k => h.le x (z x m k.elim),
    c.supp.imp fun _ k => ⟨k.1.trans l, k.2.1, fun x m => z x m.1 fun v => k.2.2 x ⟨v, m.2⟩⟩⟩

variable (𝒞) in
def bd (g : X → ℝ) (ρ : ℝ) : A →+ A := 𝒞.d.comp (𝒞.cut {x | g x ≤ ρ}) - (𝒞.cut {x | g x ≤ ρ}).comp 𝒞.d

variable (h : 𝒞.IsSoft)
include h

theorem acyclic [T3Space X] (pt : ∀ x, ∀ k ≠ 0, 𝒞.Vanishes {x} k) (sp : ∀ U ⊆ Z, ∀ V ⊆ Z, IsCompact U → IsCompact V → ∀ a, 𝒞.Closed (U ∩ V) 0 a →
    ∃ b c, 𝒞.Closed U 0 b ∧ 𝒞.Closed V 0 c ∧ 𝒞.NullOn (U ∩ V) (b + c - a)) (cZ : IsCompact Z) (k0 : k ≠ 0) : 𝒞.Vanishes Z k := by
  rcases k0.lt_or_gt with l | l
  · exact fun a c => (show a = 0 from (h.deg_neg k l).le c.deg) ▸ .zero
  have S {V : Set X} (c : IsCompact V) : IsSpace V := fun _ _ => ⟨V, le_rfl, c, self_mem_nhdsWithin⟩
  have st (k) (k0 : k ≠ 0) (u : ∀ U ⊆ Z, ∀ V ⊆ Z, IsCompact U → IsCompact V → ∀ a, 𝒞.Exact U k a → 𝒞.Exact V k a → 𝒞.Exact (U ∪ V) k a) :
      ∀ V ⊆ Z, IsCompact V → 𝒞.Vanishes V k := fun V l c a ca => by
    suffices H : ∃ U, V ⊆ U ∧ U ⊆ Z ∧ IsCompact U ∧ 𝒞.Exact U k a from let ⟨_, s, _, _, e⟩ := H; e.restrict (closedIn_of c.isClosed s)
    refine c.induction_on ⟨∅, le_rfl, by simp, by simp, exact_null ca.deg (by simp [Cx.NullOn])⟩ (fun _ _ s => Exists.imp fun _ => And.imp_left s.trans)
      (fun _ _ ⟨U, a, b, c, d⟩ ⟨V, a', b', c', d'⟩ => ⟨_, Set.union_subset_union a a', Set.union_subset b b', c.union c', u U b V b' c c' _ d d'⟩) fun x m => ?_
    obtain ⟨d, b, cb, n⟩ := pt x k k0 a (ca.restrict (closedIn_of isClosed_singleton (by simpa)))
    obtain ⟨U, mU, cl, s⟩ := exists_mem_nhds_isClosed_subset (((h.isOpen_reg _ b cb.deg).inter
      (h.isOpen_null k (a - 𝒞.d b) (sub_mem d (by simpa using h.d_deg _ _ cb.deg)))).mem_nhds ⟨cb.reg x rfl, n x rfl⟩)
    exact ⟨_, inter_mem_nhdsWithin V mU, _, le_rfl, fun _ m => l m.1, c.inter_right cl, d, b,
      ⟨cb.deg, fun _ m => (s m.2).1, _, le_rfl, c.inter_right cl, fun _ m => (m.2 m.1).elim⟩, fun _ m => (s m.2).2⟩
  suffices H : ∀ V ⊆ Z, IsCompact V → 𝒞.Vanishes V k from H Z le_rfl cZ
  clear k0; replace l : 1 ≤ k := l
  induction k, l using Int.le_induction with
  | succ k l ih =>
    exact st _ (by omega) fun U u V _ c c' a => SoftComplexes.exact_union h (S (c.union c')) (closedIn_of c.isClosed (by simp)) (closedIn_of c'.isClosed (by simp)) le_rfl
      (by simpa using ih _ (fun _ m => u m.1) (c.inter c'))
  | base =>
    refine st _ one_ne_zero fun U u V v c c' a ⟨d, b, cb, n⟩ ⟨_, b', cb', n'⟩ => ?_
    have ch {V a} (c : IsCompact V) (d r) : 𝒞.Chain V 0 a := ⟨d, r, V, le_rfl, c, fun _ m => (m.2 m.1).elim⟩
    obtain ⟨e, e', E, E', z⟩ := sp U u V v c c' (b' - b) ⟨ch (c.inter c') (sub_mem cb'.deg cb.deg) fun x m => sub_mem (cb'.reg x m.2) (cb.reg x m.1),
      fun x m => by simpa using sub_mem (n x m.1) (n' x m.2)⟩
    obtain ⟨g, cg, g1, g2⟩ := SoftComplexes.glue h (S (c.union c')) (closedIn_of c.isClosed (by simp)) (closedIn_of c'.isClosed (by simp))
      (ch c (add_mem cb.deg E.deg) fun x m => add_mem (cb.reg x m) (E.reg x m)) (ch c' (sub_mem cb'.deg E'.deg) fun x m => sub_mem (cb'.reg x m) (E'.reg x m))
      (by convert z using 1; abel)
    refine ⟨d, g, cg, fun x m => m.elim (fun m => ?_) fun m => ?_⟩
    · convert sub_mem (add_mem (n x m) (h.d_null _ _ (g1 x m))) (E.closed x m) using 1; simp only [map_sub, map_add]; abel
    · convert add_mem (add_mem (n' x m) (h.d_null _ _ (g2 x m))) (E'.closed x m) using 1; simp only [map_sub]; abel

variable {g : X → ℝ} {ρ ρ' : ℝ} {a : A} {x : X}
local notation "𝐀" ρ:max ρ':max => Z ∩ g ⁻¹' Set.Icc ρ ρ'

theorem d_bd : 𝒞.d (bd 𝒞 g ρ a) = -bd 𝒞 g ρ (𝒞.d a) := by simp [bd, h.d_d]
theorem bd_deg (d : a ∈ 𝒞.deg k) : bd 𝒞 g ρ a ∈ 𝒞.deg (k + 1) := sub_mem (h.d_deg _ _ (h.cut_deg _ _ _ d)) (h.cut_deg _ _ _ (h.d_deg _ _ d))

variable (hg : Continuous g)
include hg

theorem in_null (n : g x ≤ ρ → a ∈ 𝒞.null x) : 𝒞.cut {x | g x ≤ ρ} a ∈ 𝒞.null x :=
  (em _).elim (fun l => h.cut_null _ _ _ (n l)) fun l => h.cut_out _ _ _ (by rwa [(isClosed_le hg continuous_const).closure_eq])
theorem out_null (n : ρ ≤ g x → a ∈ 𝒞.null x) : a - 𝒞.cut {x | g x ≤ ρ} a ∈ 𝒞.null x := by
  rw [← eq_sub_of_add_eq' (h.cut_compl _ a)]
  exact (em _).elim (fun l => h.cut_null _ _ _ (n l)) fun l => h.cut_out _ _ _ fun m =>
    l (closure_minimal (fun _ => le_of_not_ge) (isClosed_le continuous_const hg) m)
theorem bd_null (m : x ∈ Z) (n : x ∈ (𝐀 ρ ρ) → a ∈ 𝒞.null x) : bd 𝒞 g ρ a ∈ 𝒞.null x := by
  by_cases l : ρ ≤ g x
  · exact sub_mem (h.d_null _ _ (in_null h hg fun k => n ⟨m, l, k⟩)) (in_null h hg fun k => h.d_null _ _ (n ⟨m, l, k⟩))
  · simpa [bd] using sub_mem (out_null (a := 𝒞.d a) h hg l.elim) (h.d_null _ _ (out_null (a := a) h hg l.elim))
theorem bd_chain (c : 𝒞.Chain (𝐀 ρ ρ) k a) : 𝒞.Chain Z (k + 1) (bd 𝒞 g ρ a) := chain_of c (fun _ m => m.1) h (bd_deg h c.deg)
  (fun _ r => sub_mem (h.d_reg _ _ (h.cut_reg _ _ _ r)) (h.cut_reg _ _ _ (h.d_reg _ _ r))) fun _ => bd_null h hg
theorem bd_closed (c : 𝒞.Closed (𝐀 ρ ρ) k a) : 𝒞.Closed Z (k + 1) (bd 𝒞 g ρ a) :=
  ⟨bd_chain h hg c.toChain, fun x m => by rw [d_bd h]; exact neg_mem (bd_null h hg m (c.closed x))⟩
theorem bd_exact (e : 𝒞.Exact (𝐀 ρ ρ) k a) : 𝒞.Exact Z (k + 1) (bd 𝒞 g ρ a) := by
  obtain ⟨-, b, c, n⟩ := e.neg
  exact ⟨bd_deg h e.deg, bd 𝒞 g ρ b, by simpa using bd_chain h hg c, fun x m => by simpa [d_bd h, add_comm] using neg_mem (bd_null h hg m (n x))⟩

theorem bd_move (l : ρ ≤ ρ') (c : 𝒞.Closed (𝐀 ρ ρ') k a) : 𝒞.Exact Z (k + 1) (bd 𝒞 g ρ' a - bd 𝒞 g ρ a) := by
  have z {a} (x) (m : x ∈ Z) (n : x ∈ (𝐀 ρ ρ') → a ∈ 𝒞.null x) : 𝒞.cut {x | g x ≤ ρ'} a - 𝒞.cut {x | g x ≤ ρ} a ∈ 𝒞.null x := by
    by_cases u : ρ ≤ g x
    · exact sub_mem (in_null h hg fun v => n ⟨m, u, v⟩) (in_null h hg fun v => n ⟨m, u, v.trans l⟩)
    · simpa using sub_mem (out_null (a := a) h hg u.elim) (out_null (a := a) h hg (mt l.trans u).elim)
  refine ⟨sub_mem (bd_deg h c.deg) (bd_deg h c.deg), _, chain_of c.toChain (fun _ m => m.1) h
    (by rw [add_sub_cancel_right]; exact sub_mem (h.cut_deg _ _ _ c.deg) (h.cut_deg _ _ _ c.deg)) (fun _ r => sub_mem (h.cut_reg _ _ _ r) (h.cut_reg _ _ _ r)) z, fun x m => ?_⟩
  convert neg_mem (z x m (c.closed x)) using 1; simp [bd]; abel

theorem bd_inj (l0 : 0 ≤ ρ) (l : ρ < ρ') (c : 𝒞.Closed (𝐀 ρ ρ') k a) {b} (cb : 𝒞.Chain Z k b) (n : 𝒞.NullOn Z (bd 𝒞 g ρ a - 𝒞.d b))
    (z : 𝒞.NullOn (𝐀 ρ' ρ') b) : ∃ e, 𝒞.Closed (𝐀 0 ρ') k e ∧ 𝒞.Exact (𝐀 ρ' ρ') k (a - e) := by
  have o : 𝒞.Chain (𝐀 0 ρ') k (a - 𝒞.cut {x | g x ≤ ρ} a) := chain_of c.toChain (fun _ m => ⟨m.1, l0.trans m.2.1, m.2.2⟩) h
    (sub_mem c.deg (h.cut_deg _ _ _ c.deg)) (fun _ r => sub_mem r (h.cut_reg _ _ _ r)) fun x m n => out_null h hg fun u => n ⟨m.1, u, m.2.2⟩
  have s := SoftComplexes.chain_add o (SoftComplexes.chain_res cb ⟨_, isClosed_Icc.preimage hg, rfl⟩)
  refine ⟨_, ⟨s, fun x m => ?_⟩, exact_null (sub_mem c.deg s.deg) fun x m => ?_⟩
  · convert sub_mem (out_null h hg fun u => c.closed x ⟨m.1, u, m.2.2⟩) (n x m.1) using 1; simp [bd]; abel
  · convert sub_mem (in_null (a := a) h hg (l.trans_le m.2.1).not_ge.elim) (z x m) using 1; abel

variable (g0 : ∀ x, 0 ≤ g x)
include g0

theorem bd_prim {b} (d : b ∈ 𝒞.deg (k + 1)) (z : ∀ x ∈ Z, ρ ≤ g x → b ∈ 𝒞.null x) (c : 𝒞.Chain (𝐀 0 ρ) k a) (n : 𝒞.NullOn (𝐀 0 ρ) (b - 𝒞.d a)) :
    𝒞.Closed (𝐀 ρ ρ) k a ∧ 𝒞.Exact Z (k + 1) (b + bd 𝒞 g ρ a) := by
  refine ⟨⟨SoftComplexes.chain_res c ⟨_, (isClosed_Ici (a := ρ)).preimage hg, Set.ext fun x => ⟨fun m => ⟨⟨m.1, g0 x, m.2.2⟩, m.2.1⟩, fun m => ⟨m.1.1, m.2, m.1.2.2⟩⟩⟩,
    fun x m => by simpa using sub_mem (z x m.1 m.2.1) (n x ⟨m.1, g0 x, m.2.2⟩)⟩, add_mem d (bd_deg h c.deg), 𝒞.cut {x | g x ≤ ρ} a,
    chain_of c (fun _ m => m.1) h (by simpa using h.cut_deg _ _ _ c.deg) (fun _ => h.cut_reg _ _ _) fun x m n => in_null h hg fun u => n ⟨m, g0 x, u⟩, fun x m => ?_⟩
  convert add_mem (out_null h hg (z x m)) (in_null h hg fun u => n x ⟨m, g0 x, u⟩) using 1; simp [bd]; abel

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth

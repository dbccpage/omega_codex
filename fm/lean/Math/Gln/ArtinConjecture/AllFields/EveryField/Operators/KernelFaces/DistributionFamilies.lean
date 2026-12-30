import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
noncomputable section
open scoped Classical
open Function Set Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx Lc
open Kron (Site IsTest IsDist kuhn)
open ArtinSoluble.Z.K (cob_map cob_congr cob_zero cob_mem map_cob)
variable {V V' X Y Q A M D D' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [CommRing A] {O U : Set X} {O' : Set Y} {μ : Set Y → A}

theorem integ_null {f : V → A} {μ : Set V → A} (h : ∀ y, f y = 0) (h0 : μ ∅ = 0) : integ μ f = 0 := by rw [funext h, integ]; exact finsum_eq_zero_of_forall_eq_zero fun w => by by_cases e : w = 0 <;> simp [e, h0, preimage_const, eq_comm (b := w)]

theorem cob_integ (d : IsDist O' μ) {f : List V → Y → A} (h : ∀ t, IsSch O' (f t)) (s) : cob (fun t => integ μ (f t)) s = integ μ fun y => cob (f · y) s := by
  suffices (IsSch O' fun y => cob (f · y) s) ∧ _ from this.2
  induction s generalizing f with
  | nil => exact ⟨.zero, (integ_zero d.empty).symm⟩
  | cons x s ih =>
    have k := ih fun t => h (x :: t)
    exact ⟨(h s).minus k.1, (congrArg (_ - ·) k.2).trans (integ_sub d (h s) k.1).symm⟩

theorem slice_smooth {C : Set (Y × Q)} (c : IsCompact C) (o : IsClopen C) : IsLocallyConstant fun y => {q | (y, q) ∈ C} := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  refine ((c.image continuous_snd).eventually_forall_of_forall_eventually (P := fun z q => (z, q) ∈ C ↔ (y, q) ∈ C) fun q _ => ?_).mono
    fun z h => ext fun q => ⟨fun m => (h q ⟨_, m, rfl⟩).1 m, fun m => (h q ⟨_, m, rfl⟩).2 m⟩
  have o' := o.preimage (f := fun z : Y × Q => (y, z.2)) (by fun_prop)
  exact Filter.mem_of_superset (((o.inter o').union (o.compl.inter o'.compl)).2.mem_nhds (by simp [em])) fun z h => iff_iff_and_or_not_and_not.2 h

structure IsKer (O' : Set Y) (O : Set X) (T : Set X → Y → A) : Prop where
  dist : ∀ y, IsDist O (T · y)
  sch : ∀ U, IsTest O U → IsSch O' (T U)

theorem slice_test [T2Space Y] {Φ : Y → Q → X} (e : IsClosedEmbedding (uncurry Φ)) (t : IsTest O U) (y) : IsTest univ (Φ y ⁻¹' U) := by
  refine ⟨?_, t.2.preimage (e.continuous.uncurry_left y), subset_univ _⟩
  convert ((e.isCompact_preimage t.1).inter_right (isClosed_singleton (x := y) |>.preimage continuous_fst)).image continuous_snd
  ext; simp

theorem isKer_slice [T2Space X] [T2Space Y] {Φ : Y → Q → X} (e : IsClosedEmbedding (uncurry Φ)) {O₁ : Set Q} {T : Y → Set Q → A} (d : ∀ y, IsDist O₁ (T y))
    (sm : ∀ W, IsTest O₁ W → IsLocallyConstant (T · W)) (le : ∀ y q, Φ y q ∈ O → y ∈ O' ∧ q ∈ O₁) : IsKer O' O fun U y => T y (Φ y ⁻¹' U) := by
  have k {U} (t : IsTest O U) (y) : IsTest O₁ (Φ y ⁻¹' U) := (slice_test e t y).of_sub fun q m => (le y q (t.3 m)).2
  refine ⟨fun y U W u w h => d y _ _ (k u y) (k w y) (h.preimage _), fun U t => ?_⟩
  have ne (y) (h : T y (Φ y ⁻¹' U) ≠ 0) : (Φ y ⁻¹' U).Nonempty := nonempty_iff_ne_empty.2 fun e => h (e ▸ (d y).empty)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .of_support_subset_isCompact ((e.isCompact_preimage t.1).image continuous_fst)
    fun y h => (ne y h).elim fun q m => ⟨(y, q), m, rfl⟩, fun y h => (ne y h).elim fun q m => (le y q (t.3 m)).1⟩
  filter_upwards [(slice_smooth (e.isCompact_preimage t.1) (t.isClopen.preimage e.continuous)).eventually_eq y, (sm _ (k t y)).eventually_eq y] with z a b
  exact (congrArg (T z) a).trans b

theorem isKer_prod [T2Space X] [T2Space Y] {ν : Set X → A} (d : IsDist O ν) (O' : Set Y) : IsKer O' (O' ×ˢ O) fun U y => ν {x | (y, x) ∈ U} :=
  isKer_slice (Φ := Prod.mk) .id (fun _ => d) (fun _ _ => .const _) fun _ _ => id

theorem IsKer.bind {T} (h : IsKer (A := A) O' O T) (d : IsDist O' μ) : IsDist O fun U => integ μ (T U) := fun U W u w e =>
  (congrArg _ (funext fun y => h.dist y U W u w e)).trans (integ_add d (h.sch U u) (h.sch W w))

theorem integ_erase {f : Y → A} (s : IsSch O' f) (h0 : μ ∅ = 0) : integ μ f = ∑ w ∈ s.finite.toFinset.erase 0, w • μ (f ⁻¹' {w}) := by
  rw [s.integ_eq h0, Finset.sum_erase _ (by simp)]; simp only [smul_eq_mul, mul_comm]

theorem IsKer.isSch {T} (h : IsKer (A := A) O' O T) {f : X → A} (s : IsSch O f) : IsSch O' fun y => integ (T · y) f := by
  simp only [fun y => integ_erase (μ := (T · y)) s (h.dist y).empty]
  exact .sum fun w m => (h.sch _ (s.fibre (Finset.ne_of_mem_erase m))).const_smul w

theorem IsKer.integ {T} (h : IsKer (A := A) O' O T) (d : IsDist O' μ) {f : X → A} (s : IsSch O f) :
    integ (fun U => integ μ (T U)) f = integ μ fun y => integ (T · y) f := by
  simp only [fun y => integ_erase (μ := (T · y)) s (h.dist y).empty]
  rw [integ_erase s (h.bind d).empty, integ_sum d fun w m => (h.sch _ (s.fibre (Finset.ne_of_mem_erase m))).const_smul w]
  exact Finset.sum_congr rfl fun w m => (integ_smul d (h.sch _ (s.fibre (Finset.ne_of_mem_erase m))) w).symm

variable {S : Site V X A} {S' : Site V' Y A} {π : V → V'} {T : List V → Set X → Y → A} {g n : ℕ}

theorem cochain_sub {c c'} (h : S.IsCochain c) (k : S.IsCochain c') : S.IsCochain (c - c') :=
  ⟨by simp [h.nil, k.nil], fun s a => (h.dist s a).sub (k.dist s a), fun s U a t d => by simp [h.supp s U a t d, k.supp s U a t d],
    fun g m s U a t => by simp [mul_sub, h.sym g m s U a t, k.sym g m s U a t]⟩

theorem cocycle_sub {c c'} (h : S.IsCocycle n c) (k : S.IsCocycle n c') : S.IsCocycle n (c - c') :=
  ⟨cochain_sub h.1 k.1, fun s l => by simp [h.deg s l, k.deg s l], fun s U a t => by simp [ArtinSoluble.Z.K.cob_sub, h.closed s U a t, k.closed s U a t]⟩

theorem exact_sub {c c' c''} (h : S.IsExact c) (k : S.IsExact c') (e : ∀ s U, S.allowed s → IsTest S.dom U → c'' s U = c s U - c' s U) : S.IsExact c'' := by
  obtain ⟨h, a, b⟩ := h; obtain ⟨h', a', b'⟩ := k
  exact ⟨_, cochain_sub a a', fun s U a t => by simp [ArtinSoluble.Z.K.cob_sub, e s U a t, b s U a t, b' s U a t]⟩

variable (S S' π T) in
structure IsFam : Prop where
  face : ∀ {s t}, S.allowed s → t ⊆ s → S.allowed t ∧ S'.allowed (t.map π)
  ker : ∀ s, IsKer S'.dom S.dom (T s)
  supp : ∀ s, S.allowed s → s ≠ [] → ∀ t ⊆ s, ∀ u ⊆ s, ∀ U, IsTest S.dom U → Disjoint U (S.supp s) → ∀ y ∈ S'.dom, y ∈ S'.supp (t.map π) → T u U y = 0
  sym : ∀ g ∈ S.sym, ∃ g' ∈ S'.sym, Surjective g'.2.1 ∧ IsUnit g'.2.2 ∧ ∃ r, g.2.2 * r = g'.2.2 ∧ ∀ s, S.allowed s → (∀ v ∈ s, π (g.1 v) = g'.1 (π v)) ∧
    ∀ U y, IsTest S.dom U → T (s.map g.1) (g.2.1 '' U) (g'.2.1 y) = r * T s U y

def cupIntegral (g : ℕ) (π : V → V') (c : List V' → Set Y → A) (T : List V → Set X → Y → A) : List V → Set X → A := cup g (fun s => integ (c (s.map π))) T

namespace IsFam
variable (h : IsFam S S' π T) {c c' : List V' → Set Y → A}
include h

theorem cochain (k : S'.IsCochain c) : S.IsCochain (cupIntegral g π c T) := by
  refine ⟨by ext; simp [cupIntegral, cup, k.nil, integ], fun s a => (h.ker _).bind (k.dist _ (h.face a (s.take_subset _)).2), fun s U a t d => ?_, fun x m s U a t => ?_⟩
  · by_cases ne : s = []
    · simp [cupIntegral, cup, k.nil, integ, ne]
    exact integ_eq_zero ((h.ker _).sch U t) fun W w le => k.supp _ W (h.face a (s.take_subset _)).2 w <|
      disjoint_left.2 fun y m e => le m (h.supp s a ne _ (s.take_subset _) _ (s.drop_subset _) U t d y (w.3 m) e)
  obtain ⟨x', m', su, ⟨v, hv⟩, r, hr, e⟩ := h.sym x m
  simp only [cupIntegral, cup, List.length_map, ← List.map_take, ← List.map_drop]
  have a₁ := h.face a (s.take_subset (s.length - g)); have a₂ := h.face a (s.drop_subset (s.length - (g + 1)))
  generalize s.take _ = u at a₁; generalize s.drop _ = w at a₂
  have sc := (h.ker w).sch U t
  have sy (W) := k.sym x' m' _ W a₁.2
  rw [← integ_image su, funext ((e w a₂.1).2 U · t), show (u.map x.1).map π = (u.map π).map x'.1 by simpa using (e u a₁.1).1]
  have d := k.dist _ a₁.2
  have sc' := sc.const_smul r
  refine (congrArg _ ((integ_congr sc' fun W w _ => v.eq_inv_mul_iff_mul_eq.2 (hv ▸ sy W w)).trans (integ_mul_left d.empty sc' _))).trans ?_
  rw [integ_smul d sc, smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_assoc _ r, hr, ← hv, v.inv_mul_cancel_left]

theorem cob_eq (k : S'.IsCochain c) {s} (a : S.allowed s) (t : IsTest S.dom U) : cob (cupIntegral g π c T · U) s =
    cupIntegral g π (fun s U => cob (c · U) s) T s U + (-1 : ℤ) ^ (s.length + g) • cupIntegral (g + 1) π c (fun s U y => cob (T · U y) s) s U := by
  refine (coboundary_alexanderWhitney₂ g (m := fun u w => integ (c (u.map π)) (T w U)) (by ext; simp [k.nil, integ]) s).trans ?_
  simp only [aw, cupIntegral, cup, cob_map]
  rw [cob_integ (k.dist _ (h.face a (s.take_subset _)).2) fun w => (h.ker w).sch U t,
    integ_cob (fun u le => k.dist _ (h.face a (List.Subset.trans le (s.take_subset _))).2) ((h.ker _).sch U t)]

variable (cl : ∀ s U y, S.allowed s → IsTest S.dom U → cob (T · U y) s = 0)
include cl

theorem of_cob (k : S'.IsCochain c) (e : ∀ s U, S'.allowed s → IsTest S'.dom U → c' s U = cob (c · U) s) {s} (a : S.allowed s) (t : IsTest S.dom U) :
    cupIntegral g π c' T s U = cob (cupIntegral g π c T · U) s := by
  simp only [h.cob_eq k a t]; simp only [cupIntegral, cup]
  rw [integ_null (cl _ U · (h.face a (s.drop_subset _)).1 t) (k.dist _ (h.face a (s.take_subset _)).2).empty, smul_zero, add_zero]
  exact integ_congr ((h.ker _).sch U t) fun W w _ => e _ W (h.face a (s.take_subset _)).2 w

theorem cocycle (k : S'.IsCocycle n c) : S.IsCocycle (n + g) (cupIntegral g π c T) := by
  refine ⟨h.cochain k.1, fun s l => funext fun U => ?_, fun s U a t => (h.of_cob cl k.1 (c' := 0) (fun s U a t => (k.closed s U a t).symm) a t).symm.trans ?_⟩
  · rw [cupIntegral, cup, k.deg _ (by simp; omega)]; simp [integ]
  · simp [cupIntegral, cup, integ]

theorem exact (k : S'.IsCochain c) (k' : S'.IsCochain c') (e : S'.IsExact (c - c')) : S.IsExact (cupIntegral g π c T - cupIntegral g π c' T) := by
  obtain ⟨b, hb, e⟩ := e
  refine ⟨cupIntegral g π b T, h.cochain hb, fun s U a t => .trans ?_ (h.of_cob cl hb e a t)⟩
  exact (integ_sub_left (k.dist _ (h.face a (s.take_subset _)).2).empty (k'.dist _ (h.face a (s.take_subset _)).2).empty ((h.ker _).sch U t)).symm

end IsFam

variable (S S') in
def both : Site (V × V') (X × Y) A := ⟨fun _ => True, S.dom ×ˢ S'.dom, fun s => S.supp (s.map Prod.fst) ×ˢ S'.supp (s.map Prod.snd),
  image2 (fun g h => (Prod.map g.1 h.1, Prod.map g.2.1 h.2.1, g.2.2 * h.2.2)) S.sym S'.sym⟩

variable (S) in
structure IsFull : Prop where
  all : ∀ s, S.allowed s
  supp : ∀ {s t}, t ⊆ s → S.supp t ⊆ S.supp s
  sym : ∀ g ∈ S.sym, Bijective g.2.1 ∧ IsUnit g.2.2

def slices (c : List V' → Set Y → A) (s : List (V × V')) (U : Set (X × Y)) (x : X) : A := c (s.map Prod.snd) {y | (x, y) ∈ U}

theorem isTest_slice [T2Space X] {U} (t : IsTest (O ×ˢ O') U) (x) : IsTest O' {y | (x, y) ∈ U} := (slice_test (Φ := Prod.mk) .id t x).of_sub fun _ m => (t.3 m).2

theorem isFam_slices [T2Space X] [T2Space Y] (h : IsFull S) (h' : IsFull S') {c} (k : S'.IsCochain c) : IsFam (both S S') S Prod.fst (slices c) := by
  refine ⟨fun _ _ => ⟨trivial, h.all _⟩, fun s => isKer_prod (k.dist _ (h'.all _)) _, fun s _ _ t a u b U te d x _ m => ?_, ?_⟩
  · exact k.supp _ _ (h'.all _) (isTest_slice te x) (disjoint_left.2 fun y e f => d.notMem_of_mem_left e ⟨h.supp (List.map_subset _ a) m, h'.supp (List.map_subset _ b) f⟩)
  rintro _ ⟨g, m, g', m', rfl⟩
  obtain ⟨u, hu⟩ := (h'.sym g' m').2
  refine ⟨g, m, (h.sym g m).1.2, (h.sym g m).2, u⁻¹.val, by simp [← hu], fun s _ => ⟨fun _ _ => rfl, fun U x t => u.eq_inv_mul_iff_mul_eq.2 ?_⟩⟩
  rw [slices, slices, ← k.sym g' m' _ _ (h'.all _) (isTest_slice t x), hu]
  congr 2
  · simp
  · ext; simp [(h.sym g m).1.1.eq_iff]

theorem cocycle_both [T2Space X] [T2Space Y] (h : IsFull S) (h' : IsFull S') {c c'} (k : S.IsCocycle n c) (k' : S'.IsCocycle g c') :
    (both S S').IsCocycle (n + g) (cupIntegral g Prod.fst c (slices c')) :=
  (isFam_slices h h' k'.1).cocycle (fun _ _ x _ t => (cob_map ..).symm.trans (k'.closed _ _ (h'.all _) (isTest_slice t x))) k

variable [Fintype D] [Fintype D'] [AddCommGroup M] {E : Type} [Fintype E]

theorem cube_apply (c : List V → V' → M) (v : Set D → V) (x) : cube c v x = cube (c · x) v := Kron.kuhn_apply ..
theorem cube_map (f : V → V') (c : List V' → M) (v : Set D → V) : cube (fun s => c (s.map f)) v = cube c fun T => f (v T) := Kron.kuhn_map ..
theorem cube_const_mul (r : A) (c : List V → A) (v : Set D → V) : cube (fun s => r * c s) v = r * cube c v := Kron.kuhn_const_mul ..
theorem isDist_cube {c : List V → Set X → A} (d : ∀ s, IsDist O (c s)) (v : Set D → V) : IsDist O (cube c v) := Kron.kuhn_mem (S := Kron.dists A O) fun s _ _ => d s
theorem isSch_cube {f : List V → X → A} (h : ∀ s, IsSch O (f s)) (v : Set D → V) : IsSch O fun x => cube (f · x) v := IsSch.sum fun _ _ => (h _).const_smul _

theorem cube_integ (d : IsDist O' μ) {f : List V → Y → A} (h : ∀ s, IsSch O' (f s)) (v : Set D → V) : cube (fun s => integ μ (f s)) v = integ μ fun y => cube (f · y) v := by
  simp only [cube, kuhn, ← Int.cast_smul_eq_zsmul A]
  rw [integ_sum d fun _ _ => (h _).const_smul _]; simp only [integ_smul d (h _)]

theorem cube_integ_left {c : List V → Set X → A} (d : ∀ s, IsDist O (c s)) {f : X → A} (h : IsSch O f) (v : Set D → V) :
    cube (fun s => integ (c s) f) v = integ (cube c v) f := by
  obtain ⟨L, e⟩ := h.exists_linear (R := A)
  simp only [e _ (d _).empty, e _ (isDist_cube d v).empty]; exact (Kron.map_kuhn ..).symm

theorem exists_sgn (e : D ⊕ D' ≃ E) : ∃ u : ℤˣ, ∀ (V M : Type) [AddCommGroup M] (m : List V → List V → M) (w : Set D → Set D' → V),
    (∀ i s t, (∀ x ∈ s, ∃ T T', i ∉ T ∧ w T T' = x) → m s t = 0) →
    cube (aw (Fintype.card D') m) (fun T => w {d | e (.inl d) ∈ T} {d | e (.inr d) ∈ T}) = (u : ℤ) • cube (fun s => cube (m s) (w univ)) (w · ∅) := by
  have k {n} (f : E ≃ Fin n) : ∃ u : ℤˣ, ∀ (V M : Type) [AddCommGroup M] (c : List V → M) (v : Set E → V), cube c v = (u : ℤ) • kuhn c fun T => v {d | f d ∈ T} := by
    obtain rfl : Fintype.card E = n := by simpa using Fintype.card_congr f
    refine ⟨Equiv.Perm.sign ((Fintype.equivFin E).symm.trans f), fun V M _ c v => ?_⟩
    rw [← Kron.kuhn_perm, cube]; simp [Equiv.symm_apply_eq]
  refine (k (e.symm.trans (((Fintype.equivFin D).sumCongr (Fintype.equivFin D')).trans finSumFinEquiv))).imp fun u k V M _ m w z => (k ..).trans (congrArg _ ?_)
  have := Kron.kuhn_cup m (fun T T' => w {d | Fintype.equivFin D d ∈ T} {d | Fintype.equivFin D' d ∈ T'}) fun i s t h =>
    z ((Fintype.equivFin D).symm i) s t fun x m => let ⟨T, T', a, b⟩ := h x m; ⟨_, _, by simpa using a, b⟩
  simp at this
  refine .trans ?_ this
  simp
  exact Kron.kuhn_congr fun s l _ => by rw [aw]; congr 2 <;> omega

def sgn (e : D ⊕ D' ≃ E) : ℤˣ := (exists_sgn e).choose

theorem cube_cupIntegral (e : D ⊕ D' ≃ E) (hg : Fintype.card D' = g) {c} (all : ∀ s, S'.allowed s) (k : S'.IsCochain c) (sch : ∀ s, IsSch S'.dom (T s U)) (w : Set D → Set D' → V)
    (z : ∀ i s t, (∀ x ∈ s, ∃ T T', i ∉ T ∧ w T T' = x) → ∀ y ∈ S'.supp (List.map π s), T t U y = 0) :
    cube (cupIntegral g π c T · U) (fun T => w {d | e (.inl d) ∈ T} {d | e (.inr d) ∈ T}) =
      (sgn e : ℤ) * integ (cube c fun T => π (w T ∅)) fun y => cube (T · U y) (w univ) := by
  subst hg
  refine ((exists_sgn e).choose_spec V A (fun s t => integ (c (s.map π)) (T t U)) w fun i s t h =>
    integ_eq_zero (sch t) fun W w le => k.supp _ W (all _) w (disjoint_left.2 fun y a b => le a (z i s t h y b))).trans ?_
  simp only [cube_integ (k.dist _ (all _)) sch]
  rw [cube_integ_left (fun _ => k.dist _ (all _)) (isSch_cube sch _), cube_map, zsmul_eq_mul, sgn]

end ArtinAllFields.EF.Op.KernelFaces

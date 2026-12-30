import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TameDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
noncomputable section
namespace ArtinSoluble.D
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U Z Z' : Set (Place p)} {B : Type} [CommRing B]
  [Algebra (PadicAlgCl p) B] {J P : Finset (Marked p)} {q : Marked p} {l : K.toSubgroup → ℤ_[p]}
  {x : Marked p → K.toSubgroup → ℤ_[p]} {F : K.toSubgroup → PadicAlgCl p}

theorem Homs.mono (h : S ⊆ T) : Homs K S ≤ Homs K T := fun _ a => ⟨a.1, a.2.1, fun w hw => a.2.2 w (mt (@h w) hw)⟩
theorem Tame.mono (h : S ⊆ T) : Tame K S ≤ Tame K T := fun _ a => ⟨Homs.mono h a.1, a.2⟩
theorem Homs.one (h : l ∈ Homs K T) : l 1 = 0 := by simpa using h.1 1 1
theorem Homs.inv (h : l ∈ Homs K T) (g) : l g⁻¹ = -l g :=
  eq_neg_of_add_eq_zero_left (by rw [← h.1, inv_mul_cancel, Homs.one h])
theorem Homs.conj (h : l ∈ Homs K T) (g a) : l (g * a * g⁻¹) = l a := by simp [h.1, Homs.inv h]
theorem Homs.pow (h : l ∈ Homs K T) (g) (n : ℕ) : l (g ^ n) = n * l g := by
  induction n with
  | zero => simp [Homs.one h]
  | succ n ih => simp [pow_succ, h.1, ih, add_mul]

theorem IsStd.coe_τ (h : IsStd K q) : (inK K.toSubgroup q.τ : 𝔾 p) = q.τ := by rw [inK_of_mem h.isTau.1.2]
theorem IsStd.coe_φ (h : IsStd K q) : (inK K.toSubgroup q.φ : 𝔾 p) = q.φ := by rw [inK_of_mem h.isFrob.1]

theorem Homs.τ (h : l ∈ Homs K T) (hq : IsStd K q) (hT : q.w ∉ T) : l (inK _ q.τ) = 0 :=
  h.2.2 _ hT _ (by rw [hq.coe_τ]; exact hq.isTau.1.1)

theorem Homs.exists_ker (h : l ∈ Homs K T) :
    ∃ N : Subgroup (𝔾 p), IsClosed (N : Set (𝔾 p)) ∧ ∀ g : K.toSubgroup, ↑g ∈ N ↔ l g = 0 :=
  ⟨(MonoidHom.mk' (G := Multiplicative ℤ_[p]) (fun g => .ofAdd (l g)) h.1).ker.map K.toSubgroup.subtype,
    K.isClosed.isClosedMap_subtype_val _ (show IsClosed {g | l g = 0} from isClosed_eq h.2.1 continuous_const),
    fun _ => Subgroup.mem_map_iff_mem (f := K.toSubgroup.subtype) Subtype.val_injective⟩

theorem Homs.drop (h : l ∈ Homs K (T ∪ q.w.prime K)) (hq : IsStd K q) (h0 : l (inK _ q.τ) = 0) : l ∈ Homs K T := by
  refine ⟨h.1, h.2.1, fun w hw g hg => ?_⟩
  by_cases k : w ∈ q.w.prime K
  · obtain ⟨a, ha, rfl⟩ := k
    obtain ⟨N, hN, m⟩ := Homs.exists_ker h
    rw [← Homs.conj h ⟨a, ha⟩⁻¹, ← m]
    exact hq.isTau.I_le hq.moving hN (hq.coe_τ ▸ (m _).2 h0) ⟨by simpa using Place.mem_I_smul.1 hg, SetLike.coe_mem _⟩
  · exact h.2.2 w (not_or.2 ⟨hw, k⟩) g hg

theorem Tame.drop (h : l ∈ Tame K (T ∪ q.w.prime K)) (hq : IsStd K q) (h0 : l (inK _ q.τ) = 0) : l ∈ Tame K T :=
  ⟨Homs.drop h.1 hq h0, h.2⟩

@[simp] theorem lev_empty : lev K T ∅ = T := by simp [lev]
theorem lev_insert : lev K T (insert q J) = lev K (T ∪ q.w.prime K) J := by
  rw [lev, Finset.set_biUnion_insert, lev, Set.union_assoc]
theorem lev_add : lev K (T ∪ Z) J = lev K T J ∪ Z := Set.union_right_comm ..
theorem lev_lev : lev K (lev K T J) P = lev K T (J ∪ P) := by simp only [lev, Finset.set_biUnion_union, Set.union_assoc]
theorem subset_lev : T ⊆ lev K T J := Set.subset_union_left
theorem add_subset_lev (h : q ∈ J) : T ∪ q.w.prime K ⊆ lev K T J :=
  Set.union_subset_union_right _ fun _ k => Set.mem_biUnion h k
theorem lev_mono (h : S ⊆ T) (k : J ⊆ P) : lev K S J ⊆ lev K T P :=
  Set.union_subset_union h (Set.biUnion_subset_biUnion_left k)
theorem isLevel_lev (h : IsLevel K T) (J) : IsLevel K (lev K T J) := h.union (System.isPrimeSet_biUnion Marked.w J)

theorem New.mono (h : New K T P) (k : J ⊆ P) (s : S ⊆ T) : New K S J :=
  ⟨fun q a => h.std q (k a), fun q a b => h.not_mem q (k a) (s b), h.distinct.mono k⟩

theorem New.lev (h : New K T (J ∪ P)) (d : Disjoint J P) : New K (lev K T J) P := by
  have k := h.mono Finset.subset_union_right subset_rfl
  refine ⟨k.std, fun q hq => not_or.2 ⟨k.not_mem q hq, fun m => ?_⟩, k.distinct⟩
  obtain ⟨a, ha, g, hg, e⟩ := Set.mem_iUnion₂.1 m
  exact Finset.disjoint_left.1 d ha (h.distinct a (by simp [ha]) q (by simp [hq]) g hg e ▸ hq)

theorem New.tail (h : New K T (insert q P)) (d : q ∉ P) : New K (T ∪ q.w.prime K) P := by
  simpa [D.lev] using New.lev (K := K) (T := T) (J := {q}) (P := P) (by simpa) (by simpa)

theorem IsDual.mono (h : IsDual K S P x) (k : J ⊆ P) (s : S ⊆ T) : IsDual K T J x :=
  ⟨fun w a => Tame.mono (Set.union_subset_union_left _ s) (h.tame w (k a)), fun w a => h.τ w (k a),
    fun w a z b => h.φ w (k a) z (k b)⟩

theorem HasChart.mono (h : HasChart K S P) (k : J ⊆ P) (s : S ⊆ T) : HasChart K T J :=
  ⟨h.x.imp fun _ a => a.mono k s, fun w a => (h.y w (k a)).imp fun _ b => ⟨Tame.mono s b.1, b.2.1, fun z c => b.2.2 z (k c)⟩⟩

variable (K T P) in
def Flat : Submodule ℤ_[p] (K.toSubgroup → ℤ_[p]) where
  carrier := {l | l ∈ Tame K T ∧ ∀ z ∈ P, l (inK _ z.φ) = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun w hw => by simp [a.2 w hw, b.2 w hw]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun w hw => by simp [a.2 w hw]⟩

theorem Fn.mono {G : Type} {M N : Submodule ℤ_[p] (G → ℤ_[p])} (h : M ≤ N) : Fn M ≤ Fn N :=
  Algebra.adjoin_mono (Set.image_mono h)
theorem Fn.mem {G : Type} {M : Submodule ℤ_[p] (G → ℤ_[p])} {l} (h : l ∈ M) : up l ∈ Fn M := Algebra.subset_adjoin ⟨l, h, rfl⟩
theorem Flat.mono (h : F ∈ Fn (Flat K S P)) (k : J ⊆ P) (s : S ⊆ T) : F ∈ Fn (Flat K T J) :=
  Fn.mono (M := Flat K S P) (N := Flat K T J) (fun _ a => ⟨Tame.mono s a.1, fun z b => a.2 z (k b)⟩) h
theorem Flat.tame (h : F ∈ Fn (Flat K S P)) : F ∈ Fn (Tame K S) := Fn.mono (M := Flat K S P) (fun _ a => a.1) h

theorem Flat.shift (h : F ∈ Fn (Flat K S P)) (hq : q ∈ P) (n : ℕ) (g) : F (inK _ q.φ ^ n * g) = F g := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨l, h, rfl⟩ := h; simp [h.1.1.1, Homs.pow h.1.1, h.2 q hq]
  | algebraMap r => rfl
  | add _ _ _ _ a b => simp [a, b]
  | mul _ _ _ _ a b => simp [a, b]

theorem IsDual.flat (h : IsDual K T P x) (hq : q ∈ P) : x q ∈ Flat K (T ∪ q.w.prime K) P := ⟨h.tame q hq, h.φ q hq⟩

theorem IsDual.prod_mem (h : IsDual K T P x) (k : J ⊆ P) : ∏ w ∈ J, up (x w) ∈ Fn (Flat K (lev K T J) P) :=
  Subalgebra.prod_mem _ fun _ hw => Flat.mono (Fn.mem (h.flat (k hw))) subset_rfl (add_subset_lev hw)

section prodPrimes
variable {M : Type} [CommMonoid M] {f : Place p → M}
@[simp] theorem prodPrimes_empty : prodPrimes K f ∅ = 1 := by simp [prodPrimes]
theorem prodPrimes_union (h : IsPrimeSet K Z) (h' : IsPrimeSet K Z') (hd : Disjoint Z Z') :
    prodPrimes K f (Z ∪ Z') = prodPrimes K f Z * prodPrimes K f Z' :=
  finprod_mem_union (hd.preimage Quotient.out) (System.finite_out h) (System.finite_out h')
theorem prodPrimes_prime {w : Place p} (h : ∀ g ∈ K, f (g • w) = f w) : prodPrimes K f (w.prime K) = f w := by
  simp only [prodPrimes, System.mem_prime_iff, Quotient.out_eq, finprod_cond_eq_left]
  obtain ⟨g, hg, e⟩ := (System.mem_prime_iff (K := K.toSubgroup) (w := w)).2 (Quotient.out_eq _)
  rw [← e, h g hg]
theorem prodPrimes_eq (h : IsPrimeSet K Z) :
    ∃ s : Finset (Place p), (∀ w ∈ s, w ∈ Z) ∧ ∀ (M : Type) [CommMonoid M] (f : Place p → M), prodPrimes K f Z = ∏ w ∈ s, f w :=
  ⟨(System.finite_out h).toFinset.map ⟨_, Quotient.out_injective⟩, by simp, fun _ _ f => by
    rw [Finset.prod_map]; exact finprod_mem_eq_finite_toFinset_prod _ (System.finite_out h)⟩
end prodPrimes

namespace Sys.NormRel
variable {θ : Sys K B} (h : θ.NormRel T)
include h

theorem mono (hU : IsLevel K U) (s : T ⊆ U) : θ.NormRel U :=
  ⟨hU, fun w hw => h.H_smul w (mt (@s w) hw), fun V hV k => h.norm V hV (s.trans k)⟩
theorem lev (J) : θ.NormRel (lev K T J) := h.mono (isLevel_lev h.level J) subset_lev
theorem add (w : Place p) : θ.NormRel (T ∪ w.prime K) := h.mono (h.level.union (w.isPrimeSet_prime _)) Set.subset_union_left

theorem map {B' : Type} [CommRing B'] [Algebra (PadicAlgCl p) B'] (f : B →ₐ[PadicAlgCl p] B') : (θ.map f).NormRel T := by
  refine ⟨h.level, fun w hw g hg => by simp [h.H_smul w hw g hg], fun U hU s w hw φ hφ F hF => ?_⟩
  simp only [map_m, map_H, LinearMap.comp_apply, h.norm U hU s w hw φ hφ F hF]
  rw [sum_over_range _ (by simp), sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le natDegree_map_le)]
  simp

theorem affine {w : Place p} (hw : w ∉ T) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) (hF : F ∈ Fn (Tame K T)) (u v : B)
    (e : ∀ n : ℕ, (θ.m T fun g => F (φ ^ n * g)) = u + n * v) :
    θ.m (T ∪ w.prime K) F = (θ.H w).eval 1 * u + (θ.H w).derivative.eval 1 * v := by
  rw [h.norm T h.level subset_rfl w hw φ hφ F hF, derivative_eval, eval_eq_sum]
  simp [e, Polynomial.sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem zero (hq : IsStd K q) (hT : q.w ∉ T) (h0 : (θ.H q.w).eval 1 = 0) (hF : F ∈ Fn (Flat K T P)) (hP : q ∈ P) :
    θ.m (T ∪ q.w.prime K) F = 0 := by
  simp [h.affine hT (φ := inK _ q.φ) (hq.coe_φ.symm ▸ hq.isFrob) (Flat.tame hF) (θ.m T F) 0 (by simp [Flat.shift hF hP]), h0]

theorem mul_unram (hq : IsStd K q) (hT : q.w ∉ T) (h0 : (θ.H q.w).eval 1 = 0) (hF : F ∈ Fn (Flat K T P)) (hP : q ∈ P)
    (hl : l ∈ Tame K T) : θ.m (T ∪ q.w.prime K) (F * up l) = -zq (l (inK _ q.φ)) • θ.cof q * θ.m T F := by
  rw [h.affine hT (φ := inK _ q.φ) (hq.coe_φ.symm ▸ hq.isFrob) (mul_mem (Flat.tame hF) (Fn.mem hl))
    (θ.m T (F * up l)) (zq (l (inK _ q.φ)) • θ.m T F) fun n => ?_]
  · simp [h0, cof]
  rw [← nsmul_eq_mul, ← _root_.map_smul, ← map_nsmul, ← _root_.map_add]
  congr 1; ext g
  simp [Flat.shift hF hP, hl.1.1, Homs.pow hl.1]; ring

omit h in
theorem _root_.ArtinSoluble.D.New.head (h : New K T (insert q P)) (d : q ∉ P) (k : J ⊆ P) : q.w ∉ D.lev K T J := fun m =>
  (New.lev (K := K) (T := T) (J := P) (P := {q}) (by simpa) (by simpa)).not_mem q (by simp) (lev_mono subset_rfl k m)

theorem congr (hP : New K T P) (h0 : ∀ q ∈ P, (θ.H q.w).eval 1 = 0) (hF : F ∈ Fn (Flat K T P)) (hx : IsDual K T P x)
    {u : Marked p → K.toSubgroup → PadicAlgCl p} (hu : ∀ q ∈ P, u q ∈ Fn (Flat K T P)) :
    θ.m (D.lev K T P) (F * ∏ q ∈ P, (up (x q) + u q)) = θ.m (D.lev K T P) (F * ∏ q ∈ P, up (x q)) := by
  induction P using Finset.induction_on generalizing T F with
  | empty => simp
  | insert q P hq ih =>
    have s := Finset.subset_insert q P
    have m := Finset.mem_insert_self q P
    have t : T ⊆ T ∪ q.w.prime K := Set.subset_union_left
    rw [Finset.prod_insert hq, Finset.prod_insert hq, lev_insert, ← mul_assoc,
      ih (h.add _) (hP.tail hq) (fun z k => h0 z (s k)) (mul_mem (Flat.mono hF s t)
        (add_mem (Flat.mono (Fn.mem (hx.flat m)) s subset_rfl) (Flat.mono (hu q m) s t))) (hx.mono s t)
        fun z k => Flat.mono (hu z (s k)) s t,
      mul_add, add_mul, _root_.map_add, mul_assoc, add_eq_left, lev_add]
    exact (h.lev P).zero (hP.std q m) (hP.head hq subset_rfl) (h0 q m)
      (mul_mem (Flat.mono (mul_mem hF (hu q m)) subset_rfl subset_lev) (hx.prod_mem s)) m

theorem shift (hP : New K T P) (h0 : ∀ q ∈ P, (θ.H q.w).eval 1 = 0) (hF : F ∈ Fn (Flat K T P)) (hx : IsDual K T P x)
    (a : K.toSubgroup) :
    θ.m (D.lev K T P) (F * fun g => (∏ q ∈ P, up (x q)) (a * g)) = θ.m (D.lev K T P) (F * ∏ q ∈ P, up (x q)) := by
  rw [← h.congr hP h0 hF hx (u := fun q => algebraMap _ _ (zq (x q a))) fun _ _ => Subalgebra.algebraMap_mem ..]
  congr 2; ext g
  simp only [Finset.prod_apply]
  exact Finset.prod_congr rfl fun q hq => by simp [(hx.tame q hq).1.1, add_comm]

theorem kuriharaNumber_eq_moment (hP : New K T P) (h0 : ∀ q ∈ P, (θ.H q.w).eval 1 = 0) (hx : IsDual K T P x) :
    θ.raw T P = θ.m (D.lev K T P) (∏ q ∈ P, up (x q)) := by
  have hy := Classical.epsilon_spec ⟨x, hx⟩
  have := h.congr hP h0 (one_mem _) hx (u := fun q => up (Classical.epsilon (IsDual K T P) q - x q)) fun q hq =>
    have k := sub_mem (hy.flat hq) (hx.flat hq)
    Fn.mem ⟨Tame.drop k.1 (hP.std q hq) (by simp [hx.τ q hq, hy.τ q hq]), k.2⟩
  simpa [raw, dualFn] using this

theorem kuriharaNumber_eq_eulerFactor_mul (hU : IsLevel K U) (s : T ⊆ U) (hP : New K U P) (h0 : ∀ q ∈ P, (θ.H q.w).eval 1 = 0)
    (hx : IsDual K T P x) : θ.raw U P = θ.eul (U \ T) * θ.raw T P := by
  nth_rw 1 [← Set.union_diff_cancel s]
  refine System.prime_induction (hU.toIsPrimeSet.diff h.level.stable)
    (P := fun Y => θ.raw (T ∪ Y) P = θ.eul Y * θ.raw T P) (by simp [eul]) fun Y sY hY w hw hwY ih => ?_
  have h1 := h.mono (h.level.union hY) Set.subset_union_left
  have x1 := hx.mono subset_rfl (Set.subset_union_left (t := Y))
  have s1 : T ∪ Y ⊆ U := Set.union_subset s (sY.trans Set.diff_subset)
  have P1 := hP.mono subset_rfl s1
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  have nw : w ∉ D.lev K (T ∪ Y) P := not_or.2 ⟨not_or.2 ⟨hw.2, hwY⟩, fun m => by
    obtain ⟨a, ha, g, hg, rfl⟩ := Set.mem_iUnion₂.1 m
    exact hP.not_mem a ha ((hU.stable.smul_mem_iff hg).1 hw.1)⟩
  rw [← Set.union_assoc, (h1.add w).kuriharaNumber_eq_moment (hP.mono subset_rfl (Set.union_subset s1 (System.prime_subset hU.stable hw.1)))
    h0 (x1.mono subset_rfl Set.subset_union_left), lev_add,
    (h1.lev P).affine nw (φ := ⟨φ, hφ.1⟩) hφ (Flat.tame (x1.prod_mem subset_rfl)) (θ.raw (T ∪ Y) P) 0 fun n => ?_, ih,
    eul, eul, prodPrimes_union hY (w.isPrimeSet_prime _) (System.disjoint_prime hY.stable hwY),
    prodPrimes_prime fun g hg => by rw [h.H_smul w hw.2 g hg]]
  · ring
  · simpa only [one_mul, mul_zero, add_zero, h1.kuriharaNumber_eq_moment P1 h0 x1] using h1.shift P1 h0 (one_mem _) x1 _

theorem moment (hP : New K T P) (h0 : ∀ q ∈ P, (θ.H q.w).eval 1 = 0) (hF : F ∈ Fn (Flat K T P)) (hx : IsDual K T P x)
    (hc : HasChart K T P) (hl : l ∈ Tame K (D.lev K T P)) {a b : Marked p → ℤ_[p]}
    (hab : ∀ q ∈ P, l (inK _ q.τ) = a q ∧ l (inK _ q.φ) = b q) {j : ℕ} (hj : j ≤ P.card) :
    θ.m (D.lev K T P) (F * up l ^ j) = if j = P.card then j.factorial • ∑ I ∈ P.powerset,
      (∏ q ∈ I, zq (a q)) • (∏ q ∈ P \ I, -zq (b q) • θ.cof q) * θ.m (D.lev K T I) (F * ∏ q ∈ I, up (x q)) else 0 := by
  induction P using Finset.induction_on generalizing T F l j with
  | empty => obtain rfl := Nat.le_zero.1 hj; simp
  | insert q P hq ih =>
    have s := Finset.subset_insert q P
    have m := Finset.mem_insert_self q P
    have t : T ⊆ T ∪ q.w.prime K := Set.subset_union_left
    have sq := hP.std q m
    obtain ⟨y, hy, y1, y0⟩ := hc.y q m
    have hu : a q • x q + b q • y ∈ Flat K (T ∪ q.w.prime K) P :=
      add_mem (Submodule.smul_mem _ _ ⟨hx.tame q m, fun z k => hx.φ q m z (s k)⟩)
        (Submodule.smul_mem _ _ ⟨Tame.mono t hy, fun z k => y0 z (s k) (ne_of_mem_of_not_mem k hq)⟩)
    set u := a q • x q + b q • y
    rw [lev_insert] at hl ⊢
    rw [Finset.card_insert_of_notMem hq] at hj ⊢
    have hv := sub_mem hl (Tame.mono subset_lev hu.1)
    have IH := fun (i j : ℕ) => ih (j := j) (h.add _) (hP.tail hq) (fun z k => h0 z (s k))
      (mul_mem (Flat.mono hF s t) (pow_mem (Fn.mem hu) i)) (hx.mono s t) (hc.mono s t) hv fun z k => by
        simp [hab z (s k), hu.2 z k, Homs.τ hu.1.1 (hP.std z (s k)) ((hP.tail hq).not_mem z k)]
    have Z : θ.m (D.lev K (T ∪ q.w.prime K) P) (F * up (l - u) ^ j) = 0 := by
      rw [lev_add] at hv ⊢
      refine (h.lev P).zero sq (hP.head hq subset_rfl) (h0 q m) (P := {q}) (mul_mem (Flat.mono hF (by simp) subset_lev)
        (pow_mem (Fn.mem (M := Flat K (D.lev K T P) {q}) ⟨Tame.drop hv sq ?_, ?_⟩) _)) (by simp)
      · simp [u, hab q m, hx.τ q m, Homs.τ hy.1 sq (hP.not_mem q m)]
      · simp [u, hab q m, hx.φ q m q m, y1]
    have E : F * up l ^ j = ∑ i ∈ Finset.range (j + 1), j.choose i • (F * up u ^ i * up (l - u) ^ (j - i)) := by
      rw [show up l = up u + up (l - u) by simp, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [E, _root_.map_sum, map_nsmul]
    rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, Z, smul_zero, add_zero]
    split_ifs with e
    swap
    · exact Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.1 hi
        rw [IH _ _ (by omega), if_neg (by omega), smul_zero]
    subst e
    rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i hi _ => by
      have := Finset.mem_range.1 hi
      rw [IH _ _ (by omega), if_neg (by omega), smul_zero]]
    rw [zero_add, Nat.add_sub_cancel, IH _ _ le_rfl, if_pos rfl, smul_smul, Nat.choose_one_right, Nat.factorial_succ,
      Finset.sum_powerset_insert hq, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun I hI => ?_)
    have hI := Finset.mem_powerset.1 hI
    have qI : q ∉ I := mt (@hI q) hq
    rw [Finset.insert_sdiff_of_notMem _ qI, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hq,
      Finset.prod_insert qI, Finset.prod_insert qI, Finset.prod_insert (by simp [hq]), lev_insert, lev_add,
      show F * up u ^ 1 * ∏ q ∈ I, up (x q) = (F * ∏ q ∈ I, up (x q)) * up (b q • y) +
        zq (a q) • (F * (up (x q) * ∏ q ∈ I, up (x q))) by ext; simp [u]; ring,
      _root_.map_add, LinearMap.map_smul, (h.lev I).mul_unram sq (hP.head hq hI) (h0 q m)
        (mul_mem (Flat.mono hF subset_rfl subset_lev) (hx.prod_mem (hI.trans s))) m (Submodule.smul_mem _ _ (Tame.mono subset_lev hy))]
    simp only [Pi.smul_apply, y1, smul_eq_mul, mul_one]
    simp only [Algebra.smul_def, _root_.map_mul]
    ring

end Sys.NormRel
end ArtinSoluble.D

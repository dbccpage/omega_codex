import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.Cover
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.ShtukaEquation

namespace ArthurParameters.Spectator.Surface

open Function

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]

namespace Power

open Polynomial

variable (P : Power k)

@[simp] theorem cast_q : (P.q : k) = 0 := by
  have := P.char
  have := P.one_lt
  rw [P.eq, Nat.cast_pow, CharP.cast_eq_zero, zero_pow fun h => by simp [P.eq, h] at this]

theorem card_roots [DecidableEq k] {f : k[X]} (h : f.Separable) : f.roots.toFinset.card = f.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots h), IsAlgClosed.card_roots_eq_natDegree]

open Classical in
def lines : Lines k :=
  have d : derivative (X - (X ^ P.q) ^ P.q : k[X]) = 1 := by simp only [derivative_sub, derivative_pow, cast_q]; simp
  { Z := (X ^ (P.q + 1) - C 1 : k[X]).roots.toFinset
    Λ := (X - (X ^ P.q) ^ P.q : k[X]).roots.toFinset
    κ := P.q
    pos := P.ne_zero.bot_lt
    card := by rw [card_roots (separable_X_pow_sub_C _ (by simp) one_ne_zero), natDegree_X_pow_sub_C]
    zero := by simp
    poly := X - (X ^ P.q) ^ P.q
    natDegree := (card_roots (by rw [Separable, d]; exact isCoprime_one_right)).symm
    taylor c h := by
      have : C c - (C c ^ P.q) ^ P.q = 0 := by simpa using congr(C $((isRoot_of_mem_roots (Multiset.mem_toFinset.1 h)).eq_zero))
      simp only [map_sub, taylor_pow, taylor_X, P.add_pow]
      linear_combination this
    coeff_zero := by simp [coeff_zero_eq_eval_zero]
    derivative := d }

theorem slope (z : P.lines.Z) : z.1 ^ P.q * z.1 = 1 := by
  classical
  simpa [sub_eq_zero, pow_succ] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 z.2)

theorem poly_eq : P.lines.poly = X - (X ^ P.q) ^ P.q := rfl

theorem card_Λ : P.lines.Λ.card = P.q * P.q := by
  rw [← Lines.natDegree, poly_eq, natDegree_sub_eq_right_of_natDegree_lt] <;> simp only [natDegree_pow, natDegree_X, mul_one]
  nlinarith [P.one_lt]

end Power

open PowerSeries Lines
open scoped Polynomial TensorProduct

def origin : Ser k →+* k := Polynomial.constantCoeff.comp constantCoeff

namespace Level

variable {P : Power k} {S : Level P}

section

variable {g : Bool × S.ι → k} (hg : S.T 0 0 g = g)
include hg

theorem exists_fst : ∃ V, S.T (P.lines.b.1 ^ P.p) (C .X) V = V ∧ ∀ n, constantCoeff (V n) = .C (g n) ∧ V n ∈ wt 1 0 := by
  have h (V : _ → Ser k) (m : ∀ n, V n ∈ wt 1 0) (n) : S.T (P.lines.b.1 ^ P.p) (C .X) V n ∈ wt 1 0 := by
    have q (n) : V n ^ P.q ∈ wt 1 0 := by simpa using pow_wt (m n) P.q
    have t : (C .X : Ser k) ∈ wt 1 1 := C_wt (by simp)
    rw [T, ← zsmul_eq_mul]
    exact sub_mem (q _) (zsmul_mem (mul_wt (mul_wt (pow_wt P.lines.b_wt _) (pow_wt t _) le_rfl)
      (sub_mem (mul_wt t (q _) le_rfl) (wt_mono (q _) (by simp))) (by have := P.prime.1.two_le; have := n.1.toNat_le; omega)) _)
  obtain ⟨V, e, H⟩ := hensel (W := algebraMap k _ ∘ g) (fun n => X_dvd_iff.2 (by
    obtain ⟨u, e, -⟩ := P.lines.exists_b
    simp [T, e, P.prime.1.ne_zero, ← congrFun hg n])) (fun n => sub_mem (h _ (fun _ => algebraMap_wt _) n) (algebraMap_wt _)) h
  exact ⟨V, e, fun n => ⟨(H n).1, by simpa using add_mem (H n).2 (algebraMap_wt (g n))⟩⟩

theorem exists_snd (z : P.lines.Z) :
    ∃ V, S.T (C P.lines.poly ^ P.p) (algebraMap k _ z + X) V = V ∧ ∀ n, origin (V n) = g n ∧ V n ∈ P.lines.low P.p := by
  have := P.char
  let L := P.lines
  let W := line (Polynomial.C ∘ g) (.C z.1) (.X ^ P.p)
  have sol : S.T (C L.poly ^ P.p) (algebraMap k (Ser k) z) (C ∘ W) = C ∘ W := by
    rw [← map_pow, P.poly_eq, sub_pow_char, pow_right_comm _ P.q P.p, pow_right_comm _ P.q P.p]
    have h := map Polynomial.C hg
    rw [map_zero] at h
    have := map C (T_line h (z := .C z.1) (by simpa using congr(Polynomial.C $(P.slope z))) (Polynomial.X ^ P.p))
    rwa [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq]
  have deg (n) : (W n).natDegree ≤ P.q * P.p := by
    simp only [W, line, comp_apply, ← map_pow, ← map_mul, ← map_sub, ← Polynomial.C_eq_intCast, Polynomial.natDegree_C_add]
    refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_C_mul_le ..).trans (by simp)) ?_))
    exact (Polynomial.natDegree_X_pow_le _).trans (Nat.le_mul_of_pos_left _ P.ne_zero.bot_lt)
  have w (n) {m} (l : m ≤ P.q) : C (W n) ^ m ∈ L.low P.p := by
    refine wt_mono (pow_wt (C_wt (Nat.cast_le.2 (deg n))) m) ?_
    rw [P.card_Λ]; norm_cast; rw [mul_assoc]; gcongr
  have x := L.pow_low L.b_low P.p
  have diff (n) : ∃ f ∈ L.low P.p, S.T (C L.poly ^ P.p) (algebraMap k (Ser k) z + X) (C ∘ W) n - (C ∘ W) n = X * (C L.poly ^ P.p * f) := by
    rw [← congrFun sol n]
    rcases n with ⟨_ | _, i⟩
    · exact ⟨_, zsmul_mem (w (true, S.π i) le_rfl) (-S.c i), by simp [T]; ring⟩
    · exact ⟨_, zsmul_mem (sub_mem (L.mul_low (L.t_low (z + z)) (w (true, S.π i) le_rfl) (by simp)) (w (false, S.π i) le_rfl)) (-S.c i), by simp [T]; ring⟩
  have large : 2 * P.p < L.κ := P.large
  obtain ⟨V, e, H⟩ := hensel (K := L.Λ.card * L.κ) (j := L.Λ.card * -1) (fun n => let ⟨_, _, e⟩ := diff n; ⟨_, e⟩)
    (fun n => let ⟨_, m, e⟩ := diff n; e ▸ L.mul_low L.X_low (L.mul_low x m le_rfl) (by omega)) fun V m n => by
      have q (n) := L.pow_low (m n) L.κ
      rw [T, ← zsmul_eq_mul]
      exact sub_mem (L.low_mono (q _) (by omega)) (zsmul_mem (L.mul_low (L.mul_low x (L.pow_low (L.t_low z) _) le_rfl)
        (sub_mem (L.mul_low (L.t_low z) (q _) (by simp)) (q _)) (by omega)) _)
  refine ⟨V, e, fun n => ⟨?_, by simpa using add_mem (L.low_mono (H n).2 (by omega)) (w n P.one_lt.le)⟩⟩
  simp [origin, (H n).1, W, line, Polynomial.coeff_zero_eq_eval_zero, P.prime.1.ne_zero]

theorem exists_sol : ∃ V, S.T (P.lines.b ^ P.p) P.lines.t V = V ∧
    ∀ n, constantCoeff (V n).1 = .C (g n) ∧ (∀ z, origin ((V n).2 z) = g n) ∧ V n ∈ P.lines.light P.p ∧ ∀ M, V n ∈ P.lines.glued M := by
  obtain ⟨A, a, ha⟩ := exists_fst hg
  choose B b hb using exists_snd hg
  refine ⟨_, T_pair (W := A) (V := B) (by rwa [Prod.pow_fst]) fun z => by rw [Prod.pow_snd, Pi.pow_apply]; exact b z, fun n =>
    ⟨(ha n).1, fun z => (hb z n).1, fun z => (hb z n).2, fun M => ⟨(ha n).2, fun z => ?_⟩⟩⟩
  have h := map (across z.1) a
  rw [map_pow, across_b, across_C, ← map_pow] at h
  have e : toNode ∘ B z = across z.1 ∘ A := by
    refine unique (R := k⟦X⟧⟦X⟧) (R' := k) (constantCoeff.comp constantCoeff) (map toNode (b z)) h (funext fun n => ?_)
    simp only [comp_apply, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_toNode, coeff_across]
    simpa [(ha n).1, origin] using (hb z n).1
  change (toNode ∘ B z) n - (across z.1 ∘ A) n ∈ _
  rw [e, sub_self]
  exact Ideal.zero_mem _

end

variable (S) in
def G : Type := {g : Bool × S.ι → k // S.T 0 0 g = g ∧ S.Prim g}

instance : Finite S.G := (finite_const.subset fun _ => And.left).to_subtype

def sol (g : S.G) : Bool × S.ι → P.lines.LineSeriesProduct := (exists_sol g.2.1).choose

theorem T_sol (g : S.G) : S.T (P.lines.b ^ P.p) P.lines.t (sol g) = sol g := (exists_sol g.2.1).choose_spec.1

theorem sol_spec (g : S.G) (n) : constantCoeff (sol g n).1 = .C (g.1 n) ∧ (∀ z, origin ((sol g n).2 z) = g.1 n) ∧ sol g n ∈ P.lines.light P.p ∧
    ∀ M, sol g n ∈ P.lines.glued M := (exists_sol g.2.1).choose_spec.2 n

variable (S) in
theorem exists_perm (z : P.lines.Z) (c : P.lines.Λ) : ∃ σ : Equiv.Perm S.G, ∀ g n, (sol (σ g) n).2 z = shift c.1 ((sol g n).2 z) := by
  have a (g : S.G) : S.T (C P.lines.poly ^ P.p) (algebraMap k _ z + X) (fun n => (sol g n).2 z) = fun n => (sol g n).2 z :=
    funext fun n => congr(($(T_sol g) n).2 z)
  have (g : S.G) : ∃ h : S.G, ∀ n, (sol h n).2 z = shift c.1 ((sol g n).2 z) := by
    have b := map (shift c.1) (a g)
    rw [map_pow, shift_C, P.lines.taylor c c.2, map_add, AlgHom.commutes, shift_X] at b
    have p := (prim_map origin (a g)).1 (by simpa only [comp_def, (sol_spec g _).2.1] using g.2.2)
    refine ⟨⟨_, ?_, (prim_map origin b).2 ((prim_map (shift c.1).toRingHom (a g)).2 p)⟩, congrFun (unique origin (a _) b (funext fun n => (sol_spec _ n).2.1 z))⟩
    have := map origin b
    rwa [map_pow, show origin (C P.lines.poly) = 0 from P.lines.coeff_zero, zero_pow P.prime.1.ne_zero, T_zero] at this
  choose σ h using this
  refine ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun g g' e => Subtype.ext (funext fun n => ?_)), h⟩
  rw [← (sol_spec g n).2.1 z, ← (sol_spec g' n).2.1 z]
  exact congrArg _ (PowerSeries.ext fun m => Polynomial.taylor_injective c.1 (by rw [← coeff_shift, ← h, e, h, coeff_shift]))

variable (S)

open Classical in
def cover : Cover P.lines where
  G := S.G
  fintype := .ofFinite _
  σ z c := (S.exists_perm z c).choose

def W (n : Bool × S.ι) : S.cover.O := ⟨fun g => sol g n, fun M => ⟨fun g => (sol_spec g n).2.2.2 M,
  fun g z c => ⟨0, (sub_eq_zero.2 ((S.exists_perm z c).choose_spec g n)).trans (mul_zero _).symm⟩⟩, _, fun g => (sol_spec g n).2.2.1⟩

theorem ev_W (g : S.cover.G) (n) : S.cover.ev g (S.W n) = sol g n := rfl

theorem nonempty_dual : Nonempty S.cover.Dual := by
  let Y := S.cover
  let f : Y.O ⊗[k] Y.O →ₐ[k] (Y.G × Y.G → P.lines.LineSeriesProduct) := .pi fun g => Algebra.TensorProduct.productMap (Y.ev g.1) (Y.ev g.2)
  have tmul (x y g) : f (x ⊗ₜ y) g = Y.ev g.1 x * Y.ev g.2 y := rfl
  let δ (n) : Y.O ⊗[k] Y.O := S.W n ⊗ₜ 1 - 1 ⊗ₜ S.W n
  have hδ (n g) : f (δ n) g = sol g.1 n - sol g.2 n := by simp only [δ, map_sub, Pi.sub_apply, tmul, map_one, mul_one, one_mul]; rfl
  have x (i) (l : i ≤ 2) : ∃ x, ∀ g, f x g = P.lines.b ^ P.p * P.lines.t ^ i := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (l.trans P.prime.1.two_le)
    exact ⟨(Y.a ^ i * Y.b ^ m) ⊗ₜ 1, fun g => by rw [tmul, map_one, map_mul, map_pow, map_pow, Cover.ev_a, Cover.ev_b, Lines.a, e]; ring⟩
  clear_value δ
  obtain ⟨E, one, zero⟩ := exists_separate f.toRingHom δ fun n => by
    obtain ⟨x, hx⟩ := x (n.1.toNat + 1) (by have := n.1.toNat_le; omega)
    obtain ⟨y, hy⟩ := ‹∀ i ≤ 2, _› n.1.toNat (by have := n.1.toNat_le; omega)
    have h (n) := Ideal.pow_le_pow_right P.one_lt (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := δ) n)) P.q)
    refine ⟨_, Ideal.sub_mem _ (h (!n.1, S.s n.2)) (Ideal.mul_mem_left _ (S.c n.2 : Y.O ⊗[k] Y.O)
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ x (h (true, S.π n.2))) (Ideal.mul_mem_left _ y (h (false, S.π n.2))))), funext fun g => ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_pow, map_intCast, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.intCast_apply,
      hx, hy, hδ, P.sub_pow]
    rw [← congrFun (T_sol g.1) n, ← congrFun (T_sol g.2) n, T, T]
    ring
  obtain ⟨s, e⟩ := TensorProduct.exists_finset E
  choose c hc using Y.exists_F
  refine ⟨s, ∑ i ∈ s, (c i.1 + c i.2), (·.1.1), (·.1.2), fun i => ?_, fun g h => ?_⟩
  · have := Finset.single_le_sum (f := fun i : _ × _ => c i.1 + c i.2) (by simp) i.2
    exact ⟨Y.F_mono (hc _) (by omega), Y.F_mono (hc _) (by omega)⟩
  trans f E (g, h)
  · rw [e, map_sum, Finset.sum_apply, ← s.sum_coe_sort]; rfl
  split
  · subst h
    have := (Ideal.span_le (I := RingHom.ker ((Pi.evalAlgHom k _ (g, g)).comp f))).2 (Set.range_subset_iff.2 fun n => (hδ n _).trans (sub_self _)) one
    rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  obtain ⟨n, hn⟩ := ne_iff.1 (mt Subtype.ext ‹_›)
  have z : f E (g, h) * (sol g n - sol h n) = 0 := hδ n (g, h) ▸ congrFun (zero n) (g, h)
  refine Prod.ext ((mul_eq_zero.1 congr(($z).1)).resolve_right fun e => hn ?_) (funext fun c => (mul_eq_zero.1 congr(($z).2 c)).resolve_right fun e => hn ?_)
  · exact Polynomial.C_injective (by rw [← (sol_spec g n).1, ← (sol_spec h n).1, sub_eq_zero.1 e])
  · exact ((sol_spec g n).2.1 c).symm.trans ((congrArg origin (sub_eq_zero.1 e)).trans ((sol_spec h n).2.1 c))

end Level

end

end ArthurParameters.Spectator.Surface

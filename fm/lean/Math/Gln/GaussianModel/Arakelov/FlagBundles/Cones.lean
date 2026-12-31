import Gln.GaussianModel.Arakelov.FlagBundles.SmoothFactor
import Gln.GaussianModel.Arakelov.FlagBundles.ImagesAndKernels

noncomputable section
namespace Arakelov.Flag
open GaussianVarieties Statement Filter
open MvPolynomial hiding funext funext_iff X
open Module (finrank)
variable {σ τ K I J : Type} [Fintype σ] [Fintype τ] [Fintype I] [Fintype J] [Field K] {X : Factor} {S : Set (MvPolynomial σ ℤ)} {T : Set (MvPolynomial τ ℤ)}

theorem eventually_zero {f} (h : ∀ v ∈ cone Qbar S, v ≠ 0 → aeval (R := ℤ) v f = 0) :
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p], ∀ v ∈ cone K S, v ≠ 0 → aeval v f = 0 := by
  have rad (j) : (.X j * f).map (Int.castRingHom ℚ) ∈ (Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' S)).radical :=
    (vanishingIdeal_zeroLocus_eq_radical (K := Qbar) _).le fun v m => by
      obtain rfl | n := eq_or_ne v 0; · simp
      rw [Weil.aeval_rat, map_mul, h v (fun g k => (Weil.aeval_rat ..).symm.trans (m _ (Ideal.subset_span ⟨g, k, rfl⟩))) n, mul_zero]
  choose n m using rad
  filter_upwards [Count.exists_good (E' := S) (E := .range fun j => (.X j * f) ^ n j) (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; rw [map_pow]; exact Count.le_sat _ (m j))] with p h K _ _ v m z
  obtain ⟨j, n⟩ := Function.ne_iff.1 z
  simpa [show v j ≠ 0 from n] using eq_zero_of_pow_eq_zero ((map_pow ..).symm.trans (h K v z m _ ⟨j, rfl⟩))

theorem Linear.ev_zero [Algebra ℤ K] {c Φ Ψ} (h : Linear S T c Φ Ψ) : ev Φ (0 : σ → K) = 0 :=
  funext fun j => by simpa [ev] using Weil.aeval_smul (h.homogeneous j) (0 : K) 0

theorem Linear.eventually {c Φ Ψ} (h : Linear S T c Φ Ψ) (k : Linear T S c Ψ Φ) :
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p] [Finite K], (cone K S \ {0}).ncard ≤ (cone K T \ {0}).ncard := by
  obtain ⟨s, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial τ ℤ) T).1 (IsNoetherian.noetherian _)
  filter_upwards [(eventually_all_finset s).2 fun f i => eventually_zero fun v m n => (aeval_ev Φ v f).trans ((h.maps v m n).1 f (l i)), eventually_gt_atTop c.natAbs,
    eventually_all.2 fun j => eventually_zero (S := S) (f := aeval Φ (Ψ j) - C c * MvPolynomial.X j) fun v m n => by
      rw [map_sub, aeval_ev, sub_eq_zero]; simpa using! congrFun (h.maps v m n).2 j] with p a big b K _ _ _
  have z : (c : K) ≠ 0 := fun k => h.ne_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff K p _).1 k) big)
  have inv {v} (m : v ∈ cone K S \ {0}) : ev Ψ (ev Φ v) = (c : K) • v := funext fun j => by simpa [aeval_ev, sub_eq_zero, -aeval_eq_bind₁] using! b j K v m.1 m.2
  exact Set.ncard_le_ncard_of_injOn (ev Φ) (fun v m => ⟨fun f i => Submodule.span_le (s := s) (p := RingHom.ker (aeval (R := ℤ) (ev Φ v))) |>.2
    (fun f i => (aeval_ev Φ v f).symm.trans (a f i K v m.1 m.2)) (e.le (Submodule.subset_span i)), fun (e : ev Φ v = 0) => smul_ne_zero z m.2 (by rw [← inv m, e, k.ev_zero])⟩)
    fun v m w n e => smul_right_injective _ z ((inv m).symm.trans (e ▸ inv n))

theorem le_rank_iff {M : Matrix J I K} {n} : n ≤ M.rank ↔ ∃ (p : Fin n → J) (q : _), (M.submatrix p q).det ≠ 0 := by
  refine ⟨fun l => ?_, fun ⟨p, q, z⟩ => .trans (by simp [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 z.isUnit)]) (M.rank_submatrix_le p q)⟩
  obtain ⟨p, h⟩ := exists_rows M rfl
  obtain ⟨_, q, h⟩ := exists_minor (M.submatrix (p ∘ Fin.castLE l) id) ((h.comp _ (Fin.castLE_injective l)).rank_matrix.trans (Fintype.card_fin n))
  exact ⟨_, q, h⟩

theorem eventually_rank (M : Matrix J I (MvPolynomial σ ℤ)) {r} (h : ∀ v ∈ cone Qbar S, v ≠ 0 → (M.map (aeval v)).rank = r) :
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p], ∀ v ∈ cone K S, v ≠ 0 → (M.map (aeval v)).rank = r := by
  have e {K : Type} [Field K] [Algebra ℤ K] (v : σ → K) {n} : (M.map (aeval v)).rank < n ↔ ∀ p : (Fin n → J) × _, aeval v (M.submatrix p.1 p.2).det = 0 := by
    simp [← not_le, le_rank_iff, AlgHom.map_det, Matrix.submatrix_map]
  filter_upwards [eventually_all.2 fun p => eventually_zero fun v m n => (e v).1 (Nat.lt_succ_of_le (h v m n).le) p,
    eventually_zero (f := 1) (S := S ∪ .range fun p : (Fin r → J) × _ => (M.submatrix p.1 p.2).det) fun v m n =>
      (((e v).2 fun p => m _ (.inr ⟨p, rfl⟩)).ne (h v (m · <| .inl ·) n)).elim] with p a b K _ _ v m n
  exact (Nat.le_of_lt_succ ((e v).2 (a · K v m n))).eq_of_not_lt fun l => by simpa using b K v (fun f => Or.rec (m f) fun ⟨p, k⟩ => k ▸ (e v).1 l p) n

section
variable [Algebra ℤ K] {x y : X.points K}

theorem rep_mem (x : X.points K) (t : K) : (t * x.1.rep ·) ∈ cone K X.eqs := fun f m => by
  rw [Weil.aeval_smul (X.homogeneous m).choose_spec]; convert mul_eq_zero_of_right _ (x.2 f m) <;> exact Subsingleton.elim ..

theorem exists_point {v} (h : v ∈ cone K X.eqs) (n : v ≠ 0) : ∃ (x : X.points K) (t : K), v = (t * x.1.rep ·) := by
  obtain ⟨t, e⟩ := Projectivization.exists_smul_eq_mk_rep K v n
  refine ⟨⟨.mk K v n, fun f m => ?_⟩, t.1⁻¹, by simp [← e, Units.smul_def]⟩
  rw [← e]; convert (Weil.aeval_smul (X.homogeneous m).choose_spec t.1 v).trans (mul_eq_zero_of_right _ (h f m)) <;> exact Subsingleton.elim ..

theorem point_eq {v w : J → K} (n : v ≠ 0) (e : ∀ a j, x.1.rep a * v j = y.1.rep a * w j) : x = y ∧ v = w := by
  obtain ⟨j, n : _ ≠ (0 : K)⟩ := Function.ne_iff.1 n
  obtain rfl : x = y := Subtype.ext <| x.1.mk_rep.symm.trans <| .trans ((Projectivization.mk_eq_mk_iff' ..).2 ⟨w j / v j, funext fun a => by have := e a j; simp; grind⟩) y.1.mk_rep
  obtain ⟨a, n⟩ := Function.ne_iff.1 x.1.rep_nonzero
  exact ⟨rfl, funext fun j => mul_left_cancel₀ n (e a j)⟩

variable (S) in
def IsCone (e : σ ≃ X.Var × J) (E : X.points K → Submodule K (J → K)) : Prop :=
  (∀ x, ∀ w ∈ E x, (fun s => x.1.rep (e s).1 * w (e s).2) ∈ cone K S) ∧ ∀ z ∈ cone K S, z ≠ 0 → ∃ x, ∃ w ∈ E x, z = fun s => x.1.rep (e s).1 * w (e s).2

theorem IsCone.ncard [Finite K] {e : σ ≃ X.Var × J} {E r} (h : IsCone (K := K) S e E) (rank : ∀ x, finrank K (E x) = r) :
    (cone K S \ {0}).ncard = (X.points K).ncard * (Nat.card K ^ r - 1) := by
  classical
  have := Fintype.ofFinite (X.points K); have := Fintype.ofFinite K
  have inj {x y : X.points K} {v w : J → K} (n : v ≠ 0) (k : (fun s => x.1.rep (e s).1 * v (e s).2) = fun s => y.1.rep (e s).1 * w (e s).2) :=
    point_eq (x := x) (y := y) (w := w) n fun a j => by simpa using congrFun k (e.symm (a, j))
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective (fun p : Σ x, {w : E x // w ≠ 0} => ⟨_, h.1 _ _ p.2.1.2, fun z => p.2.2 <| Subtype.ext
    (inj (y := p.1) (w := 0) (by simpa using p.2.2) (z.trans (by simp; rfl))).2⟩) ⟨?_, ?_⟩, Nat.card_sigma]
  · simp [Module.card_eq_pow_finrank (K := K) (V := E _), rank]
  · rintro ⟨x, ⟨v, _⟩, n⟩ ⟨y, ⟨w, _⟩, _⟩ k
    obtain ⟨rfl, rfl⟩ := inj (v := v) (w := w) (x := x) (y := y) (by simpa using n) congr($k.1); rfl
  rintro ⟨z, m, n⟩
  obtain ⟨x, w, i, rfl⟩ := h.2 z m n
  exact ⟨⟨x, ⟨w, i⟩, by rintro ⟨⟩; exact n (by simp; rfl)⟩, rfl⟩

theorem ncard_cone [Finite K] (X : Factor) : (cone K X.eqs \ {0}).ncard = (X.points K).ncard * (Nat.card K ^ 1 - 1) :=
  IsCone.ncard (e := (Equiv.prodPUnit.{0, 0} _).symm) (E := fun _ => ⊤) ⟨fun x w _ => by simpa [mul_comm] using rep_mem x (w ()),
    fun _ m n => have ⟨x, t, e⟩ := exists_point m n; ⟨x, fun _ => t, by simp [e, mul_comm]⟩⟩ (by simp)
end

theorem eventually_nullity (Q : Arrow X J I) {r} (h : ∀ x, finrank Qbar (Q.at x).ker = r) :
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p] (x : X.points K), finrank K (valueAt x.1.rep Q.val).ker = r := by
  have sum {K : Type} [Field K] [Algebra ℤ K] (v : _ → K) : (Q.val.map (aeval v)).rank + finrank K (valueAt v Q.val).ker = Fintype.card J :=
    (valueAt v Q.val).finrank_range_add_finrank_ker.trans (by simp)
  have key (v) (m : v ∈ cone Qbar X.eqs) (n : v ≠ 0) : (Q.val.map (aeval v)).rank + r = Fintype.card J := by
    obtain ⟨x, t, rfl⟩ := exists_point m n
    have z : t ≠ 0 := left_ne_zero_of_smul (b := x.1.rep) n
    rw [← sum (t * x.1.rep ·), valueAt_scale (t := fun _ => t) _ (fun _ _ => mem_forms_unit (Q.homogeneous ..)) fun _ => z, LinearMap.ker_smul _ _ (by simp [z, hyper]), ← h x]; rfl
  obtain l | l := le_or_gt r (Fintype.card J)
  · filter_upwards [eventually_rank Q.val fun v m n => Nat.eq_sub_of_add_eq (key v m n)] with p h K _ _ x
    have := sum x.1.rep; rw [h K _ x.2 x.1.rep_nonzero] at this; omega
  filter_upwards [eventually_zero (f := 1) fun v m n => (l.not_ge (le_add_self.trans (key v m n).le)).elim] with p h K _ _ x
  simpa using h K _ x.2 x.1.rep_nonzero

def Cellular (X : Factor) : Prop := ∃ P : Polynomial ℕ, ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p] [Finite K], (X.points K).ncard = P.eval (Nat.card K)

end Arakelov.Flag

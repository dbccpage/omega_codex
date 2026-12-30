import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.Radical

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Finset
section
variable {M : Type} [AddCommGroup M] (v : AddMonoid.End M) {D : Subring (AddMonoid.End M)} {a b : AddMonoid.End M} {x : M}
def TopologicallyNilpotentSubgroup (a : AddMonoid.End M) : AddSubgroup M := ⟨⟨⟨{x | ∀ n, ∀ᶠ K : ℕ in atTop, (a ^ K) x ∈ AddMonoidHom.range (v ^ n :)}, fun h g n => ((h n).and (g n)).mono fun K o => map_add (a ^ K) _ _ ▸ add_mem o.1 o.2⟩,
  fun _ => .of_forall fun K => (map_zero (a ^ K)).symm ▸ zero_mem _⟩, fun h n => (h n).mono fun K o => map_neg (a ^ K) _ ▸ neg_mem o⟩
variable (D) in
def Cv : Prop := v ∈ D ∧ ∀ a ∈ D, Commute a v ∧ ∀ b ∈ D, ∃ c ∈ D, a * b = b * a + v * c
variable {v}
theorem apply_mem_range_pow_of_commute (c : Commute a v) {n : ℕ} (h : x ∈ AddMonoidHom.range (v ^ n :)) : a x ∈ AddMonoidHom.range (v ^ n :) := h.elim fun y e => ⟨a y, e ▸ DFunLike.congr_fun (c.pow_right n).eq.symm y⟩
theorem mem_topologicallyNilpotentSubgroup_of_range (c : Commute a v) (h : ∀ n : ℕ, ∃ K : ℕ, (a ^ K) x ∈ AddMonoidHom.range (v ^ n :)) : x ∈ TopologicallyNilpotentSubgroup v a := fun n => (h n).elim fun K o => (eventually_ge_atTop K).mono fun _ l => pow_sub_mul_pow a l ▸ apply_mem_range_pow_of_commute (c.pow_left _) o
theorem subset_topologicallyNilpotentSubgroup (c : Commute a v) {W : Set M} (h : ∀ x ∈ W, ∀ n : ℕ, ∃ K : ℕ, ∃ y ∈ W, (a ^ K) x - v y ∈ AddMonoidHom.range (v ^ n :)) : W ⊆ TopologicallyNilpotentSubgroup v a := fun x m => mem_topologicallyNilpotentSubgroup_of_range c fun n => by
  induction n generalizing x with
  | zero => exact ⟨0, x, rfl⟩
  | succ n I =>
    obtain ⟨K, y, o, e⟩ := h x m (n + 1)
    obtain ⟨K', z, f⟩ := I y o
    refine ⟨K' + K, ?_⟩
    suffices (a ^ K') (v y) ∈ AddMonoidHom.range (v ^ (n + 1) :) by rw [pow_add a]; change (a ^ K') ((a ^ K) x) ∈ _; simpa only [map_sub, sub_add_cancel] using add_mem (apply_mem_range_pow_of_commute (c.pow_left K') e) this
    refine ⟨z, ?_⟩
    exact ((DFunLike.congr_fun (pow_succ' v n) z).trans (congrArg v f)).trans (DFunLike.congr_fun (c.pow_left K').eq y).symm
theorem commutative_mod_subring_closure {G : Set (AddMonoid.End M)} (m : v ∈ G) (h : ∀ a ∈ G, Commute a v ∧ ∀ b ∈ G, ∃ c ∈ Subring.closure G, a * b = b * a + v * c) : Cv v (Subring.closure G) := by
  have c : ∀ a ∈ Subring.closure G, Commute a v := fun a o => (Subring.closure_le (t := Subring.centralizer {v})).2 (fun a o _ e => e ▸ (h a o).1.eq.symm) o v rfl |>.symm
  have k {b} (g : ∀ a ∈ G, ∃ c ∈ Subring.closure G, a * b = b * a + v * c) (a) (o : a ∈ Subring.closure G) : ∃ c ∈ Subring.closure G, b * a = a * b + v * c := by
    induction o using Subring.closure_induction with
    | mem a o => exact let ⟨c, u, e⟩ := g a o; ⟨-c, neg_mem u, by simp [e]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | one => exact ⟨0, zero_mem _, by simp⟩
    | add a a' _ _ u w => exact let ⟨c, u, e⟩ := u; let ⟨c', w, e'⟩ := w; ⟨c + c', add_mem u w, by rw [mul_add, e, e']; noncomm_ring⟩
    | neg a _ u => exact let ⟨c, u, e⟩ := u; ⟨-c, neg_mem u, by rw [mul_neg, e]; noncomm_ring⟩
    | mul a a' o o' u w => exact let ⟨d, u, e⟩ := u; let ⟨d', w, e'⟩ := w; ⟨d * a' + a * d', add_mem (mul_mem u o') (mul_mem o w), by rw [← mul_assoc, e, add_mul, mul_assoc, e', mul_add, mul_add, ← mul_assoc a v, (c a o).eq]; noncomm_ring⟩
  exact ⟨Subring.subset_closure m, fun a o => ⟨c a o, k fun b u => k (fun a w => (h a w).2 b u) a o⟩⟩
variable (H : Cv v D) (ma : a ∈ D) (mb : b ∈ D)
include H ma mb
theorem apply_mem_topologicallyNilpotentSubgroup (h : x ∈ TopologicallyNilpotentSubgroup v a) : b x ∈ TopologicallyNilpotentSubgroup v a := subset_topologicallyNilpotentSubgroup (H.2 a ma).1 (W := {y | ∃ b ∈ D, y = b x}) (by
  rintro _ ⟨b, mb, rfl⟩ n
  obtain ⟨K, o⟩ := (h n).exists
  obtain ⟨c, u, e⟩ := (H.2 _ (pow_mem ma K)).2 b mb
  exact ⟨K, _, ⟨c, u, rfl⟩, (show _ = (a ^ K * b) x - _ from eq_sub_of_add_eq (DFunLike.congr_fun e x).symm) ▸ apply_mem_range_pow_of_commute (H.2 b mb).1 o⟩) ⟨b, mb, rfl⟩
theorem mem_topologicallyNilpotentSubgroup_combination {c d} (mc : c ∈ D) (md : d ∈ D) (h : x ∈ TopologicallyNilpotentSubgroup v a) (g : x ∈ TopologicallyNilpotentSubgroup v b) : x ∈ TopologicallyNilpotentSubgroup v (c * a + d * b) := subset_topologicallyNilpotentSubgroup (H.2 _ (add_mem (mul_mem mc ma) (mul_mem md mb))).1 (W := (TopologicallyNilpotentSubgroup v a ⊓ TopologicallyNilpotentSubgroup v b :)) (fun x m n => by
  let r : RingCon D := ⟨⟨⟨fun y z => ∃ e ∈ D, y.1 = z + v * e, fun _ => ⟨0, zero_mem _, by simp⟩, fun ⟨e, u, w⟩ => ⟨-e, neg_mem u, by simp [w]⟩, fun ⟨e, u, w⟩ ⟨e', u', w'⟩ => ⟨e' + e, add_mem u' u, by rw [w, w', mul_add, add_assoc]⟩⟩,
    fun {_ y z _} ⟨e, u, w⟩ ⟨e', u', w'⟩ => ⟨y * e' + e * z, add_mem (mul_mem y.2 u') (mul_mem u z.2), by rw [D.coe_mul, D.coe_mul, w, add_mul, mul_add v, ← mul_assoc v y.1, ← (H.2 _ y.2).1.eq, mul_assoc y.1, ← add_assoc, ← mul_add, ← w', mul_assoc]⟩⟩,
    fun ⟨e, u, w⟩ ⟨e', u', w'⟩ => ⟨e + e', add_mem u u', by rw [D.coe_add, D.coe_add, w, w', mul_add]; abel⟩⟩
  have cm : ∀ y z : D, Commute (r.mk' y) (r.mk' z) := fun y z => (map_mul ..).symm.trans ((Quotient.sound ((H.2 _ y.2).2 _ z.2)).trans (map_mul r.mk' z y))
  obtain ⟨K, o, o'⟩ := ((m.1 n).and (m.2 n)).exists
  lift a to D using ma; lift b to D using mb; lift c to D using mc; lift d to D using md
  obtain ⟨⟨s⟩, ⟨t⟩, e⟩ := Submodule.mem_span_pair.1 ((Ideal.span {r.mk' a ^ K, r.mk' b ^ K}).add_pow_mem_of_pow_mem_of_le_of_commute (a := r.mk' (c * a)) (b := r.mk' (d * b)) (m := K) (n := K) (k := K + K)
    (by rw [map_mul, (cm ..).mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl))) (by rw [map_mul, (cm ..).mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr rfl))) (by omega) (cm ..))
  obtain ⟨f, u, w⟩ : r ((c * a + d * b) ^ (K + K)) (s * a ^ K + t * b ^ K) := Quotient.exact e.symm
  exact ⟨K + K, f x, ⟨apply_mem_topologicallyNilpotentSubgroup H a.2 u m.1, apply_mem_topologicallyNilpotentSubgroup H b.2 u m.2⟩, (show _ = ((c.1 * a + d * b) ^ (K + K)) x - _ from eq_sub_of_add_eq (DFunLike.congr_fun w x).symm) ▸ add_mem (apply_mem_range_pow_of_commute (H.2 _ s.2).1 o) (apply_mem_range_pow_of_commute (H.2 _ t.2).1 o')⟩) ⟨h, g⟩
end
section
open PowerSeries
variable {Y S : Type} [CommRing S] {x : Y → S⟦X⟧}
abbrev sc (Y : Type) {S : Type} [CommRing S] := Module.toAddMonoidEnd S⟦X⟧ (Y → S⟦X⟧)
theorem mem_range_X_pow_iff_dvd {n : ℕ} : x ∈ AddMonoidHom.range (sc Y (X : S⟦X⟧) ^ n :) ↔ ∀ y, X ^ n ∣ x y := by
  rw [← map_pow]; exact ⟨fun ⟨z, e⟩ y => ⟨z y, congrFun e.symm y⟩, fun h => ⟨fun y => (h y).choose, funext fun y => (h y).choose_spec.symm⟩⟩
theorem eq_zero_of_topologically_nilpotent_one (h : x ∈ TopologicallyNilpotentSubgroup (sc Y X) 1) : x = 0 := funext fun y => PowerSeries.ext fun n => (h (n + 1)).exists.elim fun K o => X_pow_dvd_iff.1 (mem_range_X_pow_iff_dvd.1 (by rw [one_pow] at o; exact o) y) n n.lt_succ_self
def IsAdicallyClosed (W : Set (Y → S⟦X⟧)) : Prop := ∀ x : Y → S⟦X⟧, (∀ n, ∃ z ∈ W, ∀ y, X ^ n ∣ x y - z y) → x ∈ W
theorem isAdicallyClosed_topologicallyNilpotentSubgroup {a} (c : Commute a (sc Y (X : S⟦X⟧))) : IsAdicallyClosed (TopologicallyNilpotentSubgroup (sc Y X) a : Set (Y → S⟦X⟧)) := fun x h n => let ⟨z, m, e⟩ := h n; (m n).mono fun K o => by simpa using add_mem (apply_mem_range_pow_of_commute (c.pow_left K) (mem_range_X_pow_iff_dvd (x := x - z) |>.2 e)) o
set_option maxHeartbeats 600000 in
theorem exists_projection_Nv {u} (c : Commute u (sc Y (X : S⟦X⟧))) (h : ∀ n, ((u * (1 - u)) ^ n) x ∈ AddMonoidHom.range (sc Y (X : S⟦X⟧) ^ n :)) : ∃ y ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u), x - y ∈ TopologicallyNilpotentSubgroup (sc Y X) u ∧ ∀ W : AddSubgroup _, IsAdicallyClosed (W : Set (Y → S⟦X⟧)) → (∀ z ∈ W, u z ∈ W) → x ∈ W → y ∈ W := by
  choose α β e using fun n => IsCoprime.pow (m := n) (n := n) (show IsCoprime Polynomial.X (1 - Polynomial.X : Polynomial ℤ) from ⟨1, 1, by simp⟩)
  have k (n) {P : Polynomial ℤ} (o : (Polynomial.X * (1 - Polynomial.X)) ^ n ∣ P) : Polynomial.aeval u P x ∈ AddMonoidHom.range (sc Y (X : S⟦X⟧) ^ n :) := o.elim fun Q f => by
    simpa [f, mul_comm _ Q] using apply_mem_range_pow_of_commute (a := Polynomial.aeval u Q) (Q.induction_on' (fun _ _ a b => by rw [map_add]; exact a.add_left b) fun i a => by simpa using (Int.cast_commute a _).mul_left (c.pow_left i)) (h n)
  obtain ⟨y, hy⟩ : ∃ y, ∀ n, y - Polynomial.aeval u (α n * .X ^ n) x ∈ AddMonoidHom.range (sc Y (X : S⟦X⟧) ^ n :) := ⟨fun t => mk fun j => coeff j (Polynomial.aeval u (α (j + 1) * .X ^ (j + 1)) x t), fun n => mem_range_X_pow_iff_dvd.2 fun t => X_pow_dvd_iff.2 fun j l => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
    have := X_pow_dvd_iff.1 (mem_range_X_pow_iff_dvd.1 (k (j + 1) (P := α (j + 1) * .X ^ (j + 1) - α (j + 1 + m) * .X ^ (j + 1 + m)) ⟨α (j + 1) * β (j + 1 + m) * (1 - .X) ^ m - α (j + 1 + m) * β (j + 1) * .X ^ m, by
      rw [mul_pow]; linear_combination (α (j + 1 + m) * .X ^ (j + 1 + m)) * e (j + 1) - (α (j + 1) * .X ^ (j + 1)) * e (j + 1 + m)⟩) t) j j.lt_succ_self
    rw [map_sub] at this
    rw [Pi.sub_apply, map_sub, coeff_mk, ← map_sub]; exact this⟩
  have c' := (Commute.one_left _).sub_left c
  refine ⟨y, mem_topologicallyNilpotentSubgroup_of_range c' fun n => ⟨n, by
      have := k n (P := (1 - .X) ^ n * (α n * .X ^ n)) ⟨α n, by rw [mul_pow]; ring⟩
      rw [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at this
      exact Set.mem_of_eq_of_mem ((congrArg _ (sub_add_cancel y _).symm).trans (map_add ((1 - u) ^ n) ..)) (add_mem (apply_mem_range_pow_of_commute (c'.pow_left n) (hy n)) this)⟩,
    mem_topologicallyNilpotentSubgroup_of_range c fun n => ⟨n, by
      have := k n (P := .X ^ n * (1 - α n * .X ^ n)) ⟨β n, by rw [mul_pow]; linear_combination (-.X ^ n) * e n⟩
      rw [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at this
      exact Set.mem_of_eq_of_mem ((congrArg _ (sub_sub_sub_cancel_right x y _).symm).trans (map_sub (u ^ n) ..)) (sub_mem this (apply_mem_range_pow_of_commute (c.pow_left n) (hy n)))⟩, fun W cl st m => cl y fun n => ⟨_, ?_, mem_range_X_pow_iff_dvd.1 (hy n)⟩⟩
  exact Polynomial.induction_on' (motive := fun P : Polynomial ℤ => Polynomial.aeval u P x ∈ W) _ (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun i a => by
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]; exact zsmul_mem (show (u ^ i) x ∈ W from i.rec m fun i I => by rw [pow_succ']; exact st _ I) a
end
section
open Polynomial hiding constantCoeff
theorem exists_dvd_separable_pow_after_localization {D : Type} [CommRing D] [IsDomain D] [CharZero D] {f : D[X]} (f0 : f ≠ 0) : ∃ d ≠ (0 : D), ∀ (S : Type) [CommRing S] (φ : D →+* S), IsUnit (φ d) → ∃ (G : S[X]) (N : ℕ), G.Monic ∧ G.Separable ∧ f.map φ ∣ G ^ N := by
  classical
  let K := FractionRing D
  have i := IsFractionRing.injective D K
  obtain ⟨N, h, e⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow ((Polynomial.map_ne_zero_iff i).2 f0)
  obtain ⟨u, v, s⟩ := PerfectField.separable_iff_squarefree.2 (UniqueFactorizationMonoid.squarefree_radical (a := f.map (algebraMap D K)))
  have g0 := UniqueFactorizationMonoid.radical_ne_zero (a := f.map (algebraMap D K))
  generalize UniqueFactorizationMonoid.radical (f.map (algebraMap D K)) = g at e s g0
  choose b b0 P hP using fun p : K[X] => show ∃ b ≠ (0 : D), ∃ P : D[X], P.map (algebraMap D K) = C (algebraMap D K b) * p from let ⟨b, m, o⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) p; ⟨b, nonZeroDivisors.ne_zero m, _, o.trans (Algebra.smul_def ..)⟩
  have l0 : (P g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun o => by simpa [o, g0, b0] using hP g
  have e1 : C (b v) * P u * P g + C (b u) * P v * derivative (P g) = C (b u * b v * b g) := map_injective _ i (by simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, hP, map_C, derivative_C_mul, map_mul]; linear_combination C (algebraMap D K (b u)) * C (algebraMap D K (b v)) * C (algebraMap D K (b g)) * s)
  have e2 : C (b h) * P g ^ N = f * (C (b g) ^ N * P h) := map_injective _ i (by simp only [Polynomial.map_mul, Polynomial.map_pow, hP, map_C, mul_pow, e]; ring)
  refine ⟨b u * b v * b g * (b h * (P g).leadingCoeff), by simp [b0, l0], fun S _ φ o => ?_⟩
  rw [map_mul, map_mul φ (b h), IsUnit.mul_iff, IsUnit.mul_iff] at o
  obtain ⟨⟨w, hw⟩, o, y, hy⟩ := o
  refine ⟨C y⁻¹.1 * (P g).map φ, N, monic_of_natDegree_le_of_coeff_eq_one _ ((natDegree_C_mul_le ..).trans natDegree_map_le) (by simp [← hy]), ⟨C (w⁻¹.1 * y) * (C (b v) * P u).map φ, C (w⁻¹.1 * y) * (C (b u) * P v).map φ, ?_⟩, ?_⟩
  · replace e1 := congrArg (Polynomial.map φ) e1
    rw [map_C, ← hw, Polynomial.map_add, Polynomial.map_mul _ (q := P g), Polynomial.map_mul _ (q := derivative _), ← derivative_map] at e1
    rw [derivative_C_mul, mul_mul_mul_comm, mul_mul_mul_comm _ _ _ (derivative _), ← mul_add, e1, ← C_mul, ← C_mul]; simp
  rw [mul_pow, ← Polynomial.map_pow]
  exact Dvd.dvd.mul_left ((o.map C).dvd_mul_left.1 (by rw [← map_C, ← Polynomial.map_mul, e2, Polynomial.map_mul]; exact dvd_mul_right ..)) _
open PowerSeries in
theorem hensel_monic_separable_eq_prod_X_sub_C {k : Type} [Field k] [IsAlgClosed k] {G : k⟦X⟧[X]} (m : G.Monic) (s : G.Separable) : ∃ (J : Finset k) (l : J → k⟦X⟧), (∀ j, constantCoeff (l j) = j) ∧ G = ∏ j, (.X - .C (l j)) := by
  classical
  have s' := s.map (f := constantCoeff (R := k))
  have e (a : k) (P : k⟦X⟧[X]) : constantCoeff (P.eval (PowerSeries.C a)) = (P.map constantCoeff).eval a := by rw [← eval₂_at_apply, ← eval_map, constantCoeff_C]
  choose l l1 l2 using fun j : (G.map constantCoeff).roots.toFinset => HenselianRing.is_henselian (I := .span {(X : k⟦X⟧)}) G m (PowerSeries.C j.1) (Ideal.mem_span_singleton.2 (X_dvd_iff.2 ((e ..).trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 j.2)))))
    (.map _ (isUnit_iff_constantCoeff.2 (Ne.isUnit (by rw [e, ← derivative_map]; exact s'.aeval_derivative_ne_zero (isRoot_of_mem_roots (Multiset.mem_toFinset.1 j.2))))))
  replace l2 : ∀ j, constantCoeff (l j) = j := fun j => by simpa [sub_eq_zero] using X_dvd_iff.1 (Ideal.mem_span_singleton.1 (l2 j))
  refine ⟨_, l, l2, eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..) m (Fintype.prod_dvd_of_coprime (fun i j o => isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_constantCoeff.2 (Ne.isUnit (by simpa [l2, sub_eq_zero] using o)))) fun j => dvd_iff_isRoot.2 (l1 j)) ?_⟩
  rw [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots s'), ← (IsAlgClosed.splits _).natDegree_eq_card_roots, m.natDegree_map]
theorem isAlgebraic_of_isAlgebraic_algebraicClosure {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] {f : S} (m : IsAlgebraic (Subalgebra.algebraicClosure R S) f) : IsAlgebraic R f := m.restrictScalars R
open PowerSeries in
theorem powerSeriesSubalgebra_A {k : Type} [Field k] [CharZero k] {A : Subalgebra k k⟦X⟧} (t : Transcendental A (X : k⟦X⟧)) (d : ∀ f ∈ A, derivative (R := k) f ∈ A) : ∃ A' ≥ A, Transcendental A' (X : k⟦X⟧) ∧ (∀ f ∈ A', derivative (R := k) f ∈ A') ∧ ∀ f, IsAlgebraic A' f → f ∈ A' := by
  classical
  have : CharZero A := (algebraMap k A).charZero_iff (algebraMap k A).injective |>.1 ‹_›
  refine ⟨(Subalgebra.algebraicClosure A k⟦X⟧).restrictScalars k, fun f m => isAlgebraic_algebraMap (⟨f, m⟩ : A), t.subalgebraAlgebraicClosure, fun f m => ?_, fun f m => isAlgebraic_of_isAlgebraic_algebraicClosure (R := A) m⟩
  have ex : ∃ n, ∃ P : A[X], P ≠ 0 ∧ Polynomial.aeval f P = 0 ∧ P.natDegree = n := let ⟨P, o⟩ := m; ⟨_, P, o.1, o.2, rfl⟩
  obtain ⟨P, p0, p1, p2⟩ := Nat.find_spec ex
  have n0 : P.natDegree ≠ 0 := fun o => p0 (by rw [eq_C_of_natDegree_eq_zero o] at p1 ⊢; simpa using p1)
  have al (Q : A[X]) : IsAlgebraic A (Polynomial.aeval f Q) := Algebra.adjoin_le (S := Subalgebra.algebraicClosure A k⟦X⟧) (Set.singleton_subset_iff.2 m) (aeval_mem_adjoin_singleton A f)
  obtain ⟨Q, e⟩ : ∃ Q : A[X], derivative (R := k) (Polynomial.aeval f P) = Polynomial.aeval f P.derivative * derivative (R := k) f + Polynomial.aeval f Q := P.induction_on' (fun _ _ ⟨Q, e⟩ ⟨Q', e'⟩ => ⟨Q + Q', by simp only [map_add, e, e']; ring⟩)
    fun n a => ⟨.monomial n ⟨_, d _ a.2⟩, by simp [derivative_monomial, Derivation.leibniz_pow, Subalgebra.algebraMap_def]; ring⟩
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun o => Nat.find_min ex (p2 ▸ natDegree_derivative_lt n0) ⟨_, mt derivative_eq_zero.1 n0, o, rfl⟩) (al _) (eq_neg_of_add_eq_zero_left (e.symm.trans (by rw [p1, map_zero])) ▸ (al Q).neg)
end
end ProPGrothendieck.SO.A.U

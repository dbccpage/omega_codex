import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory FiniteCoverTheory.Statement Polynomial
open Maass.Legs (primesAbove eventually_primesAbove)
open QuaternionForms (WeilReal)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z} {F : Type}
  [Field F] [NumberField F] {H H' : Subgroup Z} {d a : ℕ} {ι : WeilReal →ₜ* Z} {α β : Ideles.Place F → Multiset ℂ}

abbrev Unitary (H : Subgroup Z) (d : ℕ) := H →ₜ* Matrix.unitaryGroup (Fin d) ℂ

def Still (ρ : Unitary H d) : Prop := ∀ (t : ℝ) (x : H), x.1 = Z.real t → ρ x = 1

def toRep (o : IsOpen (H : Set Z)) {ρ : Unitary H d} (s : Still ρ) (a : ℕ) : Rep Z := ⟨⟨H, o⟩, d, ρ, fun t _ => s t _ rfl, a⟩

theorem exists_units_pow (u : ℂˣ) {n : ℕ} (h : n ≠ 0) : ∃ v : ℂˣ, v ^ n = u :=
  have ⟨v, e⟩ := IsAlgClosed.exists_pow_nat_eq u.1 (Nat.pos_of_ne_zero h)
  ⟨.mk0 v (ne_zero_pow h (e ▸ u.ne_zero)), Units.ext (by simpa)⟩

theorem conj_mem (o : IsOpen (H : Set Z)) (ι : ℂˣ →ₜ* Z) (g u) : g * ι u * g⁻¹ ∈ H := by
  have := Automorphic.Curve.finite_cosets o
  have := H.finiteIndex_of_finite_quotient
  obtain ⟨v, rfl⟩ := exists_units_pow u (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore))
  exact map_pow ι v _ ▸ H.normalCore.pow_index_mem (ι v) g

theorem size_infinite (i : IsInfinite N ι) (g) (u : ℂˣ) : size a (g * ι (toWeil u) * g⁻¹) = ‖u.1‖ ^ a := by
  have e : ‖(toWeil u).1.1‖ ^ 2 = ‖u.1‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm, Quaternion.normSq_def', Complex.normSq_apply]
    change u.1.re ^ 2 + u.1.im ^ 2 + 0 ^ 2 + 0 ^ 2 = _
    ring
  rw [size_conj, size_eq (x := ‖u.1‖ ^ 2) (by simp [sq]) ((i.choose_spec.2.pos _).trans (congrArg Real.log e)), Real.sqrt_sq (norm_nonneg _)]

theorem isAlgebraic_toRep (i : IsInfinite N ι) (o : IsOpen (H : Set Z)) {ρ : Unitary H d} (s : Still ρ) :
    (toRep o s a).IsAlgebraic (ι.comp toWeil) ↔ HasWeight ι ρ a := by
  refine forall_congr' fun g => exists_congr fun h => and_congr_right' (forall_congr' fun u => ?_)
  have m := conj_mem o (ι.comp toWeil) g u
  rw [tr_of_mem (toRep o s a) m, show size _ (g * ι.comp toWeil u * g⁻¹) = _ from size_infinite i g u, Complex.ofReal_pow]
  exact ⟨fun e => ⟨⟨_, m⟩, rfl, e⟩, by rintro ⟨⟨_, _⟩, ⟨⟩, e⟩; exact e⟩

theorem hasWeight_zero (o : IsOpen (H : Set Z)) {ρ : Unitary H d} :
    HasWeight ι ρ 0 ↔ ∀ g u (x : H), x.1 = g * ι (toWeil u) * g⁻¹ → ρ x = 1 := by
  refine ⟨fun h g u x e => ?_, fun h g => ⟨0, by simp, fun u => ⟨⟨_, conj_mem o (ι.comp toWeil) g u⟩, rfl, by rw [h g u _ rfl]; simp⟩⟩⟩
  obtain ⟨k, l, h⟩ := h g
  obtain ⟨y, f, tr⟩ := h u
  obtain rfl := Subtype.ext (e.trans f.symm)
  exact eq_one_of_trace (by simpa [Nat.le_zero.1 (l _)] using tr)

theorem hasWeight_comp {ρ : Unitary H d} {c : H' →ₜ* H} {g : Z} (onto : Function.Surjective c) (e : ∀ x, (c x).1 = g * x * g⁻¹)
    (h : HasWeight ι ρ a) : HasWeight ι (ρ.comp c) a := fun y => (h (g * y)).imp fun _ => .imp_right <| forall_imp fun u k =>
  (onto.exists.1 k).imp fun x => .imp_left fun k => by
    apply (MulAut.conj g).injective
    rw [MulAut.conj_apply, ← e, k]; simp [mul_assoc]

variable {Λ : Labels N F} {ρ : Unitary Λ.group d}

theorem charpoly_frob (s : Still ρ) (a) {v u} (f : Λ.IsFrob v u) (e : (ρ u).1.charpoly.roots = α v) :
    ((toRep Λ.isOpen s a).Θ u).charpoly = polynomial α a v := by
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), roots_of_mem (toRep Λ.isOpen s a) u.2,
    size_eq (x := v.asIdeal.absNorm) (by simpa [Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using v.ne_bot) f.pos, Multiset.map_map,
    polynomial, ← e, Complex.ofReal_pow]
  rfl

theorem powerSum_mem {E : Subfield ℂ} {Q : ℂ[X]} (m : Q.Monic) (h : ∀ i, Q.coeff i ∈ E) (k) : Forms.powerSum Q.roots k ∈ E := by
  obtain ⟨P, rfl, -, m⟩ := lifts_and_degree_eq_and_monic (f := E.subtype) ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  let b := AdjoinRoot.powerBasis m.ne_zero
  rw [← (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic m), ← Matrix.charpoly_map, Forms.powerSum,
    ← Motives.Induction.trace_pow, ← RingHom.mapMatrix_apply, ← map_pow]
  exact sum_mem fun i _ => Subtype.mem _

theorem norm_conjugate_pow {x y : ℂ} {c : ℝ} {n : ℕ} (i : IsIntegral ℤ x) (h : ∀ y ∈ (minpoly ℚ x).aroots ℂ, ‖y‖ = c)
    (m : y ∈ (minpoly ℚ (x ^ n)).aroots ℂ) : ‖y‖ = c ^ n := by
  obtain ⟨τ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root m
  rw [map_pow, norm_pow, h (τ x) (mem_aroots.2 ⟨minpoly.ne_zero i.tower_top, minpoly.aeval_algHom ℚ τ.toRingHom.toRatAlgHom x⟩)]

theorem weilOn_of_isWeil (s : Still ρ) (e : HasEigenvalues Λ ρ α) : IsWeil α a → WeilOn N (toRep Λ.isOpen s a) := by
  refine Exists.imp fun E => .imp_right fun h => ?_
  filter_upwards [Λ.eventually_prime, eventually_primesAbove.2 (h.and e)] with p prime h z f r _
  by_cases m : z ^ r ∈ (toRep Λ.isOpen s a).H
  swap; exact ⟨tr_of_notMem _ m ▸ zero_mem _, fun x i => by simp [root_of_notMem _ m i, isIntegral_zero]⟩
  obtain ⟨v, above, dvd, u, pow, frob⟩ := prime z f
  obtain ⟨n, rfl⟩ := (dvd r).1 m
  obtain ⟨h, e⟩ := h v above
  rw [← charpoly_frob s a frob (e u frob)] at h
  rw [pow_mul, ← pow]
  refine ⟨tr_pow (toRep Λ.isOpen s a) u.2 n ▸ powerSum_mem (Matrix.charpoly_monic _) h.1 n, ?_⟩
  rw [roots_pow (toRep Λ.isOpen s a) u.2, Multiset.forall_mem_map_iff]
  intro x i
  obtain ⟨int, pure⟩ := h.2 x i
  exact ⟨int.pow n, fun y m => by
    rw [norm_conjugate_pow int pure m, norm_pow, pure x (mem_aroots.2 ⟨minpoly.ne_zero int.tower_top, minpoly.aeval ..⟩)]⟩

theorem charpoly_of_weilAt {R : Rep Z} {E z} (m : z ∈ R.H) (h : ∀ r > 0, WeilAt R E (z ^ (r : ℕ))) : (∀ i, (R.Θ z).charpoly.coeff i ∈ E) ∧
    ∀ x ∈ (R.Θ z).charpoly.roots, IsIntegral ℤ x ∧ ∀ y ∈ (minpoly ℚ x).aroots ℂ, ‖y‖ = size R.a z := by
  refine ⟨SlidingFunctions.Traces.coeff_mem (F := E.toSubring) (Matrix.charpoly_monic _) (SlidingFunctions.Traces.esymm_mem (F := E) fun k => ?_), fun x i => ?_⟩
  · obtain rfl | pos := k.eq_zero_or_pos
    · simp
    · exact (congrArg (· ∈ E) (tr_pow R m k)).mp (h k pos).1
  · rw [← norm_root R m i]; exact (pow_one z ▸ h 1 one_pos).2 x i

variable [Integers.Large L]

theorem WeilOn.isWeil {s : Still ρ} (h : WeilOn N (toRep Λ.isOpen s a)) (e : HasEigenvalues Λ ρ α) : IsWeil α a := by
  refine h.imp fun E => .imp_right fun h => eventually_primesAbove.1 ?_
  filter_upwards [h, eventually_primesAbove.2 (Λ.eventually_exists.and e)] with p h e v above
  obtain ⟨⟨u, frob⟩, e⟩ := e v above
  obtain ⟨q, z, m, f, pow⟩ := frob.power
  obtain rfl := eq_of_primesAbove above m
  replace h r (pos : 0 < r) : WeilAt (toRep Λ.isOpen s a) E (u.1 ^ r) := by rw [pow, ← pow_mul]; exact h z f _ (mul_pos (primeDegree_pos v) pos)
  rw [← charpoly_frob s a frob (e u frob),
    ← size_eq (x := v.asIdeal.absNorm) (by simpa [Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using v.ne_bot) frob.pos]
  exact charpoly_of_weilAt (R := toRep Λ.isOpen s a) u.2 h

theorem hasEigenvalues_of_exists (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ (ρ u).1.charpoly.roots = α v) : HasEigenvalues Λ ρ α := by
  filter_upwards [h, Λ.eventually_conj ρ Motives.Local.noSmall_unitary] with v ⟨u, f, e⟩ conj u' f'
  obtain ⟨g, c⟩ := conj u u' f f'
  rw [c, ← e, map_mul, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]

variable (ρ) in
theorem exists_eigenvalues : ∃ α, HasEigenvalues Λ ρ α :=
  ⟨fun v => (ρ (Classical.epsilon (Λ.IsFrob v))).1.charpoly.roots,
    hasEigenvalues_of_exists (Λ.eventually_exists.mono fun _ h => ⟨_, Classical.epsilon_spec h, rfl⟩)⟩

theorem exists_relabel [Integers.Large L'] (m : IsMorphism N' N (.id Z)) (Λ : Labels N F) (Λ' : Labels N' F) :
    ∃ (g : Z) (c : Λ'.group →ₜ* Λ.group), Function.Surjective c ∧ (∀ x, (c x).1 = g * x * g⁻¹) ∧
      ∀ {d} {ρ : Unitary Λ.group d} {α}, HasEigenvalues Λ ρ α → HasEigenvalues Λ' (ρ.comp c) α := by
  obtain ⟨g, mem, same⟩ := Λ'.exists_conj (Λ.comap m Function.surjective_id)
  refine ⟨g, ⟨.mk' (fun u => ⟨g * u * g⁻¹, (mem u).1 u.2⟩) fun _ _ => Subtype.ext (by simp), .subtype_mk (by fun_prop) _⟩,
    fun x => ⟨⟨g⁻¹ * x * g, (mem _).2 (show _ ∈ Λ.group by simp [mul_assoc])⟩, Subtype.ext (show g * (g⁻¹ * x * g) * g⁻¹ = _ by group)⟩,
    fun _ => rfl, fun {d ρ α} h => eventually_primesAbove.1 ?_⟩
  obtain ⟨Y, π, lie, a, b⟩ := exists_through Λ.isOpen Λ.cls ρ lie_ideleClasses Motives.Local.noSmall_unitary
  filter_upwards [eventually_primesAbove.2 (h.and same), m.frobenius π lie] with p h conj v above u' f
  let u : Λ.group := ⟨g * u' * g⁻¹, (mem u').1 u'.2⟩
  obtain ⟨c, q, θ, n, k, pow⟩ := ((h v above).2 u' u rfl).1 f
  obtain rfl := eq_of_primesAbove above n
  obtain ⟨x, e : π θ = _⟩ := conj _ θ (isFrobenius_frob N p) k
  replace e : π u = π ((x * frob N p * x⁻¹) ^ primeDegree v) := by rw [show u.1 = _ from pow, map_pow, map_pow, e]
  obtain ⟨w, a⟩ := a u _ e
  have := (h v above).1 ⟨_, w⟩ ⟨a.trans c, p, _, above, (isFrobenius_frob N p).conj x, rfl⟩
  rwa [(b u _ e).2] at this

def toGL (d : ℕ) : Matrix.unitaryGroup (Fin d) ℂ →ₜ* GL (Fin d) ℂ :=
  ⟨Unitary.toUnits, Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩⟩

theorem polynomial_zero {A : Matrix (Fin d) (Fin d) ℂ} {v} (e : A.charpoly.roots = α v) : A.charpoly = polynomial α 0 v := by
  simpa [polynomial, e] using (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic

theorem fromFiniteGroup (e : HasEigenvalues Λ ρ α) (h : (Set.range ρ).Finite) : FromFiniteGroup α d :=
  ⟨ρ.1.range.map (toGL d).1, (h.image _).to_subtype, (Λ.eventually_exists.and e).mono fun _ ⟨⟨u, f⟩, e⟩ =>
    ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, polynomial_zero (e u f)⟩⟩

end FiniteCoverTheory.Join

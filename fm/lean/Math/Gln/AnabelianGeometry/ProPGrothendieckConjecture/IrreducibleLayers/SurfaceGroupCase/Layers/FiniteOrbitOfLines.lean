import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.LogarithmOfPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem Ho_smul_add_smul {f g : X.F} (a : IsZeroExtendedHom O f) (b : IsZeroExtendedHom O g) (s t : ℂ_[p]) : IsZeroExtendedHom O (s • f + t • g) :=
  ⟨(a.1.const_smul s).add (b.1.const_smul t), fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, b.2.2 x m y n]; ring⟩
theorem Ho_pow_eq_zero_of_mem_closure_zpowers {f : X.F} (a : IsZeroExtendedHom O f) {x z : X.Q} {n : ℕ} (m : x ^ n ∈ O) (h : f (x ^ n) = 0) (c : z ∈ (Subgroup.zpowers x).topologicalClosure) : f (z ^ n) = 0 := by
  refine closure_minimal (t := {z | f (z ^ n) = 0}) ?_ (isClosed_eq (a.1.comp (continuous_pow n)) continuous_const) c
  rintro _ ⟨i, rfl⟩
  have := (MonoidHom.mk' (fun u : O => Multiplicative.ofAdd (f u)) fun u v => congrArg _ (a.2.2 _ u.2 _ v.2)).ker.zpow_mem (x := ⟨_, m⟩) h i
  show f _ = 0
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact this
theorem Lg_pow_eq_zero_of_finite_orbit_of_lines (o : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) {x : X.Q} {n : ℕ} (m : x ^ n ∈ O) {u : X.E} {r : ℕ} (r0 : r ≠ 0) (H : ∀ k, ∃ q, X.κ ((u ^ r) ^ p ^ k) x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure)
    {g : X.F} (a : IsZeroExtendedHom O g) (h : g (x ^ n) = 0) : ActionLogarithm u g (x ^ n) = 0 := by
  choose q hq using H
  have cj : ∀ t, ∀ v ∈ O, t * v * t⁻¹ ∈ O := fun t => o.2 (MulAut.conj t) (show Continuous fun v => t * v * t⁻¹ by fun_prop)
  have : Finite (X.Q ⧸ O) := O.quotient_finite_of_isOpen o.1
  obtain ⟨c, hc⟩ : ∃ c : X.Q ⧸ O, ∃ᶠ k in atTop, ((q k)⁻¹ : X.Q) = c := by
    by_contra! b
    obtain ⟨k, b⟩ := (eventually_all.2 b).exists
    exact b _ rfl
  obtain ⟨t, rfl⟩ := (QuotientGroup.mk_surjective.comp inv_surjective) c
  have k1 : ∀ f : X.F, IsZeroExtendedHom O f → f (t * x ^ n * t⁻¹) = 0 → ∃ᶠ k in atTop, f (X.κ ((u ^ r) ^ p ^ k) (x ^ n)) = 0 := fun f b e => hc.mono fun k d => by
    replace d : q k * t⁻¹ ∈ O := by simpa using QuotientGroup.eq.1 d
    rw [map_pow (X.κ _)]
    refine Ho_pow_eq_zero_of_mem_closure_zpowers b (by rw [conj_pow]; exact cj _ _ m) ?_ (hq k)
    have i := b.2.2 _ (cj (q k) _ m) _ d
    rw [show q k * x ^ n * (q k)⁻¹ * (q k * t⁻¹) = q k * t⁻¹ * (t * x ^ n * t⁻¹) by group, b.2.2 _ d _ (cj t _ m), e] at i
    rw [conj_pow]
    linear_combination -i
  have ev : ∀ f : X.F, IsZeroExtendedHom O f → f ∈ evS X := fun f b => mem_evS_of_polynomialOnSubgroup an_holds₂ o.1 (polynomial_two_of_isZeroExtendedHom O f b)
  have a' : IsZeroExtendedHom O fun v => g (t * v * t⁻¹) := ⟨a.1.comp (by fun_prop), fun v b => a.2.1 _ fun d => b (by simpa [mul_assoc] using cj t⁻¹ _ d), fun v b w d => by
    rw [← a.2.2 _ (cj t v b) _ (cj t w d)]
    exact congrArg g (by group)⟩
  have b := Ho_smul_add_smul a' a (g (t * x ^ n * t⁻¹)) (-g (t * (t * x ^ n * t⁻¹) * t⁻¹))
  have z := tendsto_nhds_unique_of_frequently_eq (tendsto_action_pow_prime_pow an_holds₂ (u ^ r) (ev _ b) (x ^ n)) tendsto_const_nhds (k1 _ b (by simp [mul_comm]))
  have := tendsto_nhds_unique_of_frequently_eq (tendsto_difference_quotient_pow_mul_lg an_holds₂ u (ev _ a) (x ^ n) r) (tendsto_const_nhds (x := 0)) ((k1 g a (by simpa [h] using z)).mono fun k e => by simp only [e, h, sub_zero, mul_zero])
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 r0)
theorem nf_of (go : PowerOrbitsOfUnboundedRank) : NoCyclicClassFixedByOpen := by
  intro p _ X G a1 a2 a3 a4 x hx U
  by_contra! H
  obtain ⟨O, k, o, m, u, f, h, d⟩ := go p X G a1 a2 a3 a4 x hx 2
  obtain ⟨v, v0, w⟩ : ∃ v : Fin 2 → ℂ_[p], v ≠ 0 ∧ v 0 * f 0 (x ^ p ^ k) + v 1 * f 1 (x ^ p ^ k) = 0 := by
    by_cases z : f 0 (x ^ p ^ k) = 0
    · exact ⟨![1, 0], fun t => by simpa using congrFun t 0, by simp [z]⟩
    · exact ⟨![-f 1 (x ^ p ^ k), f 0 (x ^ p ^ k)], fun t => z (congrFun t 1), by simp [mul_comm]⟩
  have e i : f i ∈ evS X := mem_evS_of_polynomialOnSubgroup an_holds₂ o.1 (polynomial_two_of_isZeroExtendedHom O _ (h i))
  have e' i := (evS X).smul_mem (v i) (e i)
  refine d (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, funext fun i => ?_⟩)
  have : Finite (X.E ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨r, r0, -, ru⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (u i).1
  have z := Lg_pow_eq_zero_of_finite_orbit_of_lines o m r0.ne' (fun l => H _ (pow_mem (pow_mem (u i).2 r) _) (pow_mem ru _)) (Ho_smul_add_smul (h 0) (h 1) (v 0) (v 1)) w
  rw [(evOp_logarithm an_holds₂ _).add _ (e' 0) _ (e' 1), (evOp_logarithm an_holds₂ _).smul _ _ (e 0), (evOp_logarithm an_holds₂ _).smul _ _ (e 1)] at z
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using z
end ProPGrothendieck.IR

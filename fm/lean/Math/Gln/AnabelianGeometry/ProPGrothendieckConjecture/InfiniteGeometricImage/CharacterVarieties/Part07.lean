import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR Submodule Module Multiplicative
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
theorem wp_mu {ζ : ℂ_[p]} {n : ℕ} (e : ζ ^ p ^ n = 1) : ∃ μ : Polynomial ℤ_[p], μ.Monic ∧ μ ≠ 1 ∧ μ.eval₂ (zC p) ζ = 0 ∧ ∀ c : Fin μ.natDegree → ℤ_[p], ∑ j, zC p (c j) * ζ ^ (j : ℕ) = 0 → c = 0 := by
  let _ : Algebra ℤ_[p] ℂ_[p] := (zC p).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ℤ_[p]) (S := ℚ_[p]) (A := ℂ_[p]) fun _ => rfl
  have i : IsIntegral ℤ_[p] ζ := .of_pow (pow_pos hp.out.pos n) (e ▸ isIntegral_one)
  refine ⟨_, minpoly.monic i, minpoly.ne_one _ _, minpoly.aeval _ _, fun c o => funext fun j => Subtype.ext ?_⟩
  have := linearIndependent_pow (K := ℚ_[p]) ζ
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' _ i, (minpoly.monic i).natDegree_map] at this
  exact Fintype.linearIndependent_iff.1 this (fun j => c j) (by simp only [Algebra.smul_def]; exact o) j
theorem wp_ae {e : padicIntMvPowerSeries p h →+* ℂ_[p]} (c : Continuous e) (t) (μ : Polynomial ℤ_[p]) : e (μ.aeval t) = μ.eval₂ (zC p) (e t) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  exact congrArg (μ.eval₂ · _) (RingHom.ext (continuous_ringHom_apply_C c))
theorem exists_eq_sum_pow_mul_add_aeval_mul {μ : Polynomial ℤ_[p]} (m : μ.Monic) (o : μ ≠ 1) (a) (π : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h) (c : Continuous π) (k : ∀ y, ∃ r : ℤ_[p], th p y = π (th p y) * th p (r • a)) (f) :
    ∃ (u : Fin μ.natDegree → _) (g : _), f = ∑ j : Fin μ.natDegree, th p a ^ (j : ℕ) * π (u j) + μ.aeval (th p a) * g := by
  have : CompactSpace (padicIntMvPowerSeries p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  let Φ : (Fin μ.natDegree → padicIntMvPowerSeries p h) × padicIntMvPowerSeries p h →ₗ[ℤ_[p]] padicIntMvPowerSeries p h := ⟨⟨fun u => ∑ j : Fin μ.natDegree, th p a ^ (j : ℕ) * π (u.1 j) + μ.aeval (th p a) * u.2, fun u v => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring⟩, by simp [Finset.smul_sum]⟩
  have cl : IsClosed (LinearMap.range Φ : Set (padicIntMvPowerSeries p h)) := (isCompact_range (show Continuous fun u : (Fin μ.natDegree → padicIntMvPowerSeries p h) × padicIntMvPowerSeries p h => ∑ j : Fin μ.natDegree, th p a ^ (j : ℕ) * π (u.1 j) + μ.aeval (th p a) * u.2 by fun_prop)).isClosed
  obtain ⟨u, e⟩ := (eq_top_of_isClosed_of_groupElement_mem _ cl fun y => by
    obtain ⟨r, e⟩ := k y
    rw [e]
    refine PadicInt.denseRange_natCast.induction_on (p := fun r => π (th p y) * th p (r • a) ∈ LinearMap.range Φ) r (cl.preimage (continuous_const.mul (continuous_th.comp (by fun_prop)))) fun n => ?_
    refine ⟨⟨fun j => (.X ^ n %ₘ μ).coeff j • th p y, π (th p y) * (.X ^ n /ₘ μ).aeval (th p a)⟩, ?_⟩
    have := congrArg (Polynomial.aeval (th p a)) (Polynomial.modByMonic_add_div (.X ^ n) μ)
    rw [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_modByMonic_lt _ m o), Finset.sum_range] at this
    rw [Nat.cast_smul_eq_nsmul, groupElement_nsmul, ← this, mul_add, Finset.mul_sum, mul_left_comm]
    simp [Φ, mul_comm]).ge (mem_top (x := f))
  exact ⟨u.1, u.2, e.symm⟩
theorem wp_pt (L : End ℤ_[p] (Fin h → ℤ_[p])) {e ev : padicIntMvPowerSeries p h →+* ℂ_[p]} (u : Tq e) (v : Tq ev) : ∃ ev', Tq ev' ∧ ∀ y, ev' (th p y) = e (th p (L y)) * ev (th p (y - L y)) := by
  obtain ⟨⟨m, u⟩, n, v⟩ := And.intro u v
  obtain ⟨ev', ⟨l, k⟩, -⟩ := existsUnique_point_of_character (n := m + n) ((e.toMonoidHom.comp (ktH p h)).comp (AddMonoidHom.toMultiplicative L.toAddMonoidHom) * (ev.toMonoidHom.comp (ktH p h)).comp (AddMonoidHom.toMultiplicative (1 - L).toAddMonoidHom))
    (MonoidHom.ext fun y => show (e (th p _) * ev (th p _)) ^ p ^ (m + n) = 1 by rw [mul_pow, pow_add, pow_mul, u.2, pow_mul', v.2]; simp)
  exact ⟨ev', ⟨_, l⟩, k⟩
theorem wp_of (_ : IwasawaAlgebraBasics) : WallEquation := by
  intro p hp h ev a ⟨n, l⟩ s o
  obtain ⟨i, w, q⟩ : ∃ i w, w * a i = 1 := by
    by_contra! H
    choose b e using fun i => (PadicInt.norm_lt_one_iff_dvd (a i)).1 (PadicInt.not_isUnit_iff.1 fun u => u.exists_left_inv.elim (H i))
    obtain rfl : a = (p : ℤ_[p]) • b := funext e
    obtain ⟨c, e⟩ := mem_span_singleton.1 (s b (mem_span_singleton_self _))
    rw [smul_smul, ← sub_eq_zero, ← one_smul ℤ_[p] b, smul_smul, ← sub_smul, mul_one, smul_eq_zero, sub_eq_zero] at e
    exact PadicInt.prime_p.not_isUnit (.of_mul_eq_one_right c (e.resolve_right (right_ne_zero_of_smul o)))
  let L : End ℤ_[p] (Fin h → ℤ_[p]) := 1 - (w • LinearMap.proj i).smulRight a
  have La : L a = 0 := by simp [L, q]
  have Ly : ∀ y, y - L y = (w * y i) • a := fun y => by simp [L]
  have LL : ∀ y, L (L y) = L y := fun y => by rw [eq_comm, ← sub_eq_zero, ← map_sub, Ly, map_smul, La, smul_zero]
  obtain ⟨π, c, t⟩ := exists_continuous_algHom_th L
  obtain ⟨μ, m, n1, z, ind⟩ := wp_mu (l.2 a)
  refine ⟨μ.aeval (th p a), fun u => (u.map ev).ne_zero ((wp_ae l.1 _ _).trans z), fun f H => ?_⟩
  obtain ⟨u, g, rfl⟩ := exists_eq_sum_pow_mul_add_aeval_mul m n1 a π c (fun y => ⟨_, by rw [t, ← Ly, ← groupElement_add, add_sub_cancel]⟩) f
  have K : ∀ e, Tq e → ∑ j : Fin μ.natDegree, ev (th p a) ^ (j : ℕ) * e (π (u j)) = 0 := fun e k => by
    obtain ⟨ev', k', v⟩ := wp_pt L k ⟨n, l⟩
    have b : ∀ b ∈ ℤ_[p] ∙ a, ev' (th p b) = ev (th p b) := fun b m => by
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 m
      simp [v, La, groupElement_zero]
    have d : ∀ f, ev' (π f) = e (π f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := ev'.comp π.toRingHom) (e' := e.comp π.toRingHom) (k'.choose_spec.1.comp c) (k.choose_spec.1.comp c) fun i => by
      have := v (L (Pi.single i 1))
      rw [LL, sub_self, groupElement_zero, ← t, groupElement_single_eq_one_add_X] at this
      simpa using this)
    simpa [wp_ae k'.choose_spec.1, b a (mem_span_singleton_self _), z, d] using H ev' ⟨k', b⟩
  refine ⟨g, add_eq_right.2 (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ((iwasawaAlgebraBasics_holds p h).2.2.1 _ fun e ⟨N, k⟩ => ?_))⟩
  choose A hA using fun j => (existsUnique_coeffs_eval_eq_finsum N (π (u j))).exists
  have := eq_zero_of_finsum_mul_ev_th_eq_zero (fun y => ∑ j, zC p (A j y) * ev (th p a) ^ (j : ℕ)) fun e k => by
    rw [← K e ⟨N, k⟩]
    simp only [hA _ e k, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hA j e k]
  exact finsum_eq_zero_of_forall_eq_zero fun y => by rw [show A j y = 0 from congrFun (ind (A · y) (congrFun this y)) j, map_zero, zero_mul]
end ProPGrothendieck.CharacterVariety

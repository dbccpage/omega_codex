import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_value_eq_algebraMap_of_inertia_trivial {K M : Type} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v) (h : ∀ η ∈ thI K hv, η = 1) {π : M} (π0 : π ≠ 0) :
    ∃ g : K, v π = v (algebraMap K M g) := by
  have := Fintype.ofFinite (thD K v)
  have p0 := v.pos π0
  have u : ∀ τ : thD K v, v (τ.1 π / π) = 1 := fun τ => by rw [map_div₀, τ.2, div_self p0.ne']
  obtain ⟨w, w1, e⟩ : ∃ w, v w ≤ 1 ∧ v (∑ q : thD K v, q.1 (π * w)) = v π := by
    by_contra! H
    have li := (linearIndependent_monoidHom (thW hv) (thW hv ⧸ thm hv)).comp (residueQuotientHom hv (K := K)) (fun q q' e => inv_mul_eq_one.1 (h _ fun a a1 => by
      have k := (abv_residue_eq_iff_sub_lt_one hv ((q.2 a).trans_le a1) ((q'.2 a).trans_le a1)).1 (DFunLike.congr_fun e ⟨a, a1⟩)
      rw [← q.2, map_sub, v.map_sub]
      rwa [show q.1 ((q⁻¹ * q').1 a) = q'.1 a from congrArg (fun τ : thD K v => τ.1 a) (mul_inv_cancel_left q q')]))
    refine (u 1).not_lt ((abv_residue_eq_zero_iff_lt_one hv (u _).le).1 (Fintype.linearIndependent_iff.1 li (fun q => thr hv (q.1 π / π)) (funext fun w => ?_) 1))
    have b : ∀ q : thD K v, v (q.1 (π * w.1)) ≤ v π := fun q => by rw [q.2, map_mul]; exact mul_le_of_le_one_right p0.le w.2
    have t : ∀ q : thD K v, thr hv (q.1 π / π) * residueQuotientHom hv q w = thr hv (q.1 (π * w.1) / π) := fun q => by
      rw [show residueQuotientHom hv q w = thr hv (q.1 w.1) from rfl, ← th_rmul hv (u _).le ((q.2 _).trans_le w.2), map_mul, div_mul_eq_mul_div]
    have s := nonarch_sum_le_of_forall_le hv Finset.univ (fun q : thD K v => q.1 (π * w.1)) p0.le fun q _ => b q
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_congr rfl fun q _ => t q, ← thr_sum hv _ _ (fun q _ => by rw [map_div₀]; exact div_le_one_of_le₀ (b q) p0.le), ← Finset.sum_div,
      abv_residue_eq_zero_iff_lt_one hv (by rw [map_div₀]; exact div_le_one_of_le₀ s p0.le), map_div₀, div_lt_one p0]
    exact lt_of_le_of_ne s (H w.1 w.2)
  obtain ⟨g, hg⟩ := df_holds K M (thW hv) _ (v.pos_iff.1 (e ▸ p0)) fun σ o => by
    rw [map_sum]; exact Equiv.sum_comp (Equiv.mulLeft (⟨σ, th_dec hv o⟩ : thD K v)) fun τ => τ.1 (π * w)
  exact ⟨g, by rw [← e]; exact (th_eq hv (by rw [v.map_sub]; exact abv_lt_of_valuation_lt hv hg)).symm⟩
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} {V : OpenNormalSubgroup X.P}
theorem exists_inertial_aut_moving_rootOfUnity (md : X.IsModelOverPadicField N) : ∃ θ : RingAut X.T.KK, (∀ a ∈ N, θ a = a) ∧ (∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1) ∧ ∃ (m : ℕ) (z : Qb p), z ^ p ^ m = 1 ∧ θ (algebraMap _ _ z) ≠ algebraMap _ _ z := by
  by_contra! H
  have inj := (algebraMap (Qb p) X.T.KK).injective
  have : CharZero X.T.KK := charZero_of_injective_algebraMap inj
  have : CharZero N := ⟨fun a b h => Nat.cast_injective (R := X.T.KK) (by simpa using congrArg Subtype.val h)⟩
  have : IsGalois N X.T.KK := { to_isSeparable := have := md.2.2.2; inferInstance, to_normal := md.2.2.2 }
  obtain ⟨q0, q1⟩ := T1.H.val_prime_pos_and_lt_one (Gs_v_x X).1
  obtain ⟨π, -, π0, f, i, e⟩ := M.Md_exists_value_generator md (natCast_mem N p) (X.v.pos_iff.1 q0)
  have π1 : X.v π < 1 := by_contra fun o => q1.not_ge (e ▸ one_le_pow₀ (not_lt.1 o))
  obtain ⟨m, n, e1, l⟩ : ∃ m n, p ^ m = n + 1 ∧ i * m < n := by
    have := Nat.lt_pow_self (n := 2 * i + 1) hp.out.one_lt
    refine ⟨(2 * i + 1) * 2, _, (Nat.sub_add_cancel (pow_pos hp.out.pos _)).symm, Nat.lt_sub_of_add_lt ?_⟩
    rw [pow_mul]
    nlinarith
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (n + 1)
  have z' := z.map_of_injective inj
  generalize hy : algebraMap (Qb p) X.T.KK ζ = y at z'
  have : FiniteDimensional N N⟮y⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have : Normal N N⟮y⟯ := normal_iff_forall_map_le'.2 fun σ => by
    obtain ⟨j, -, o⟩ := z'.eq_pow_of_pow_eq_one (ξ := σ y) (by rw [← map_pow, z'.pow_eq_one, map_one])
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    exact (show y ^ j = _ from o) ▸ pow_mem (mem_adjoin_simple_self N y) j
  have : IsGalois N N⟮y⟯ := ⟨⟩
  obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean X.v X.gd.1
  have k : ∀ a ∈ N⟮y⟯, X.v a < 1 → X.v a ≤ X.v π := fun a o a1 => by
    by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨g, u⟩ := exists_value_eq_algebraMap_of_inertia_trivial (K := N) (v := X.v.comp (algebraMap N⟮y⟯ X.T.KK).injective) (fun x y => X.gd.1 _ _) (fun η w => by
      obtain ⟨t, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R N⟮y⟯ (η.1.liftNormal _) fun x b d => (r2 _).2 (by rw [show η.1.liftNormal _ x = _ from η.1.liftNormal_commutes _ ⟨x, b⟩]; exact w ⟨x, b⟩ ((r1 x).1 d))
      refine Subtype.ext (AlgEquiv.coe_toAlgHom_injective (adjoin_algHom_ext N fun x b => Subtype.ext ?_))
      obtain rfl : x = y := b
      have := H t (fun a o => t.commutes ⟨a, o⟩) (fun a o => (r2 _).1 (t1 a ((r1 a).2 o))) m ζ (e1 ▸ z.pow_eq_one)
      rw [hy] at this
      exact (η.1.liftNormal_commutes X.T.KK _).symm.trans ((t2 x (mem_adjoin_simple_self N x)).symm.trans this)) (π := ⟨a, o⟩) fun q => a0 (congrArg Subtype.val q)
    replace u : X.v a = X.v g := u
    obtain ⟨j, w⟩ := f g g.2 (X.v.pos_iff.1 (u ▸ X.v.pos a0))
    rw [u, w] at a1 ⊢
    simpa using zpow_le_zpow_right_of_le_one₀ (X.v.pos π0) π1.le (show 1 ≤ j from (zpow_lt_one_iff_right_of_lt_one₀ (X.v.pos π0) π1).1 a1)
  have t := Finset.prod_le_prod₀ (s := Finset.range n) (fun j _ => X.v.nonneg (1 - y ^ (j + 1))) fun j _ => k _ (sub_mem (one_mem _) (pow_mem (mem_adjoin_simple_self N y) _)) (by
    rw [← hy, ← map_pow, ← map_one (algebraMap (Qb p) X.T.KK), ← map_sub, X.gd.2.1, norm_sub_rev]
    exact AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime_pow₅ m (by rw [e1, pow_right_comm, z.pow_eq_one]; simp))
  rw [← map_prod, z'.prod_one_sub_pow_eq_order, ← Nat.cast_succ, Nat.succ_eq_add_one, ← e1, Nat.cast_pow, map_pow, e, ← pow_mul, Finset.prod_const, Finset.card_range] at t
  exact t.not_gt (pow_lt_pow_right_of_lt_one₀ (X.v.pos π0) π1 l)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

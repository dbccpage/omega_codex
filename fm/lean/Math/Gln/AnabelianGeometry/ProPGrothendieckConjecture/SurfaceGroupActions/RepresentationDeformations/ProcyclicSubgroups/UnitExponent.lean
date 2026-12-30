import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.ClosureOfPowers

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem conj_notMem_powerFiltration_one {x s : X.Q} (hx : x ≠ 1) (h : s⁻¹ * x * s ∈ nfC x 1) : False := by
  have key : ∀ r : ℕ, (s ^ r)⁻¹ * x * s ^ r ∈ nfC x r := by
    intro r
    induction r with
    | zero => simpa [nfC] using nf_mem x
    | succ r ih =>
      have h1 := nf_conj s⁻¹ (y := x ^ p ^ r) ih
      rw [show s⁻¹ * ((s ^ r)⁻¹ * x * s ^ r) * s⁻¹⁻¹ = (s ^ (r + 1))⁻¹ * x * s ^ (r + 1) by group,
        ← conj_pow, inv_inv] at h1
      refine nf_cl_le (isClosed_powerFiltration x (r + 1)) ?_ h1
      rw [add_comm]
      exact nf_pow h r
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x)) (Ne.symm hx)
  obtain ⟨r, hr⟩ := exists_pow_pow_mem_openNormalSubgroup N x
  have h1 : (s ^ r)⁻¹ * x * s ^ r ∈ N.toSubgroup := nf_cl_le (N.toSubgroup.isClosed_of_isOpen N.isOpen) hr (key r)
  have h2 := N.isNormal'.conj_mem _ h1 (s ^ r)
  rw [show s ^ r * ((s ^ r)⁻¹ * x * s ^ r) * (s ^ r)⁻¹ = x by group] at h2
  exact hN h2 (Set.mem_singleton x)

theorem exists_action_pow_eq_conj_pow_mul {x q : X.Q} {e : X.E} {a K : ℕ} (hz : q⁻¹ * X.κ e x * q ∈ (Subgroup.zpowers x).topologicalClosure)
    (hd : (x ^ a)⁻¹ * (q⁻¹ * X.κ e x * q) ∈ nfC x K) (N : ℕ) :
    ∃ s y : X.Q, y ∈ nfC x K ∧ X.κ (e ^ N) x = s * (x ^ a ^ N * y) * s⁻¹ := by
  induction N with
  | zero => exact ⟨1, 1, (nfC x K).one_mem, by simp⟩
  | succ N ih =>
    obtain ⟨s, y', hy', h⟩ := ih
    set z := q⁻¹ * X.κ e x * q with hzdef
    set y := (x ^ a)⁻¹ * z with hydef
    have k2 : X.κ e x = q * z * q⁻¹ := by rw [hzdef]; group
    have hw : q⁻¹ * X.κ e y' * q ∈ nfC x K := by
      have h1 := nf_map (X.κ e).toMonoidHom (continuous_kappa₃ e) (y := x ^ p ^ K) hy'
      have h2 := nf_conj q⁻¹ h1
      rw [inv_inv] at h2
      refine nf_cl_le (isClosed_powerFiltration x K) ?_ h2
      have : q⁻¹ * (X.κ e).toMonoidHom (x ^ p ^ K) * q = z ^ p ^ K := by
        rw [map_pow]
        show q⁻¹ * (X.κ e x) ^ p ^ K * q = _
        rw [k2, conj_pow]
        group
      rw [this]
      simpa using nf_pow (show z ∈ nfC x 0 by rw [powerFiltration_zero]; exact hz) K
    have hc : Commute (x ^ a) y := nf_comm (Subgroup.pow_mem _ (nf_mem x) _) (powerFiltration_le_closure_zpowers x K hd)
    have k4 : z ^ a ^ N = x ^ a ^ (N + 1) * y ^ a ^ N := by
      rw [show z = x ^ a * y by rw [hydef, mul_inv_cancel_left], hc.mul_pow, ← pow_mul, pow_succ' a N]
    refine ⟨X.κ e s * q, y ^ a ^ N * (q⁻¹ * X.κ e y' * q), (nfC x K).mul_mem ((nfC x K).pow_mem hd _) hw, ?_⟩
    rw [pow_succ' e N, map_mul, MulAut.mul_apply, h, map_mul, map_mul, map_inv, map_mul, map_pow, k2, conj_pow, k4]
    group

theorem prime_pow_dvd_pow_totient_sub_one {a : ℕ} (h : ¬ p ∣ a) (K : ℕ) : p ^ (K + 1) ∣ a ^ (p ^ K * (p - 1)) - 1 := by
  have hp : p.Prime := Fact.out
  have hc : a.Coprime (p ^ (K + 1)) := Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
  have := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime_pow_succ hp] at this
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun e => h (by rw [e]; exact dvd_zero p)))).1 this.symm

theorem nf_unit {x q q' : X.Q} {e : X.E} {a K : ℕ} (hx : x ≠ 1) (hd : (x ^ a)⁻¹ * (q⁻¹ * X.κ e x * q) ∈ nfC x (K + 1))
    (hq' : X.κ e⁻¹ x ∈ (Subgroup.zpowers (q' * x * q'⁻¹)).topologicalClosure) : ¬ p ∣ a := by
  rintro ⟨t, rfl⟩
  have z1 : q⁻¹ * X.κ e x * q ∈ nfC x 1 := by
    have h1 : x ^ (p * t) ∈ nfC x 1 := by rw [pow_mul]; exact (nfC x 1).pow_mem (by simpa using pow_pow_mem_powerFiltration x 1) t
    simpa using (nfC x 1).mul_mem h1 (powerFiltration_antitone₂ x (by omega) hd)
  have h1 := nf_map (X.κ e).toMonoidHom (continuous_kappa₃ e) hq'
  have e1 : (X.κ e).toMonoidHom (X.κ e⁻¹ x) = x := by
    show X.κ e (X.κ e⁻¹ x) = x
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have e2 : (X.κ e).toMonoidHom (q' * x * q'⁻¹) = (X.κ e q' * q) * (q⁻¹ * X.κ e x * q) * (X.κ e q' * q)⁻¹ := by
    show X.κ e (q' * x * q'⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    group
  rw [e1, e2] at h1
  have h2 := nf_conj (X.κ e q' * q)⁻¹ h1
  rw [show (X.κ e q' * q)⁻¹ * ((X.κ e q' * q) * (q⁻¹ * X.κ e x * q) * (X.κ e q' * q)⁻¹) * (X.κ e q' * q)⁻¹⁻¹ =
    q⁻¹ * X.κ e x * q by group, inv_inv] at h2
  exact conj_notMem_powerFiltration_one hx (nf_cl_le (isClosed_powerFiltration x 1) z1 h2)

end ProPGrothendieck.SurfaceGroupOuterActions

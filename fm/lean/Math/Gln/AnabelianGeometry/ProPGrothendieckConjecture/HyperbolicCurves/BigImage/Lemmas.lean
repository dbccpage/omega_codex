import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Topology
theorem padic_power_statement_holds : PowersReducibleOfScalarOpenSubgroup := by
  intro p hp r E _ _ _ _ _ ρ hr _ lim W k hk hW top
  have iv (g) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  let S := (Subgroup.center _).comap ρ.toHomUnits
  have sc (g) (c : ℂ_[p]) (e : ρ g = c • 1) : g ∈ S := Subgroup.mem_center_iff.2 fun u => Units.ext (show u.1 * ρ g = ρ g * u.1 by simp [e])
  have all (z) (h : ∀ g, Commute (ρ (g ^ p ^ k)) z) : ∃ c : ℂ_[p], z = c • 1 := by
    have : ⊤ ≤ (Subalgebra.centralizer ℂ_[p] {z}).toSubmodule := top ▸ Submodule.span_le.2 (by
      rintro _ ⟨g, m, rfl⟩ _ rfl
      induction m using Subgroup.closure_induction with
      | mem _ m => obtain ⟨g, rfl⟩ := m; exact (h g).symm
      | one => simp
      | mul a b _ _ i j => rw [map_mul]; exact Commute.mul_right i j
      | inv a _ i => exact Commute.units_inv_right (u := ρ.toHomUnits a) i)
    obtain ⟨c, e⟩ := Matrix.mem_range_scalar_of_commute_single (M := z) fun i j _ => (this trivial z rfl).symm
    exact ⟨c, by rw [← e, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  have cm (g) (m : g ∈ S) (u) : Commute (ρ u) (ρ g) := congrArg Units.val (Subgroup.mem_center_iff.1 m (ρ.toHomUnits u))
  have sc' (g) (m : g ∈ S) := all _ fun u => cm g m _
  have : Finite (E ⧸ S) := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (fun g m => let ⟨c, e⟩ := hW g m; sc g c e) W.isOpen)
  have pw (g) : ∃ a, g ^ p ^ a ∈ S := by
    obtain ⟨t, f⟩ := Finite.exists_infinite_fiber fun a : ℕ => (g ^ p ^ a : E ⧸ S)
    obtain ⟨a, rfl⟩ := (Set.infinite_coe_iff.1 f).nonempty
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.closed_of_finiteDimensional (Submodule.span ℂ_[p] {ρ (g ^ p ^ a)})).mem_of_frequently_of_tendsto
      ((Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 f)).mono fun b e => by
        obtain ⟨c, w⟩ := sc' _ (QuotientGroup.eq.1 (Eq.symm e))
        exact Submodule.mem_span_singleton.2 ⟨c, by rw [← map_pow, ← mul_inv_cancel_left (g ^ p ^ a) (g ^ p ^ b), map_mul _ (g ^ p ^ a), w]; simp⟩) (lim g))
    have n : c ≠ 0 := by rintro rfl; simp at e
    exact ⟨a, sc _ c⁻¹ (by rw [← e, inv_smul_smul₀ n])⟩
  have pg : IsPGroup p (E ⧸ S) := fun g => g.inductionOn fun g => (pw g).imp fun a m => (QuotientGroup.eq_one_iff _).2 m
  have : Nontrivial (E ⧸ S) := not_subsingleton_iff_nontrivial.1 fun s => by
    obtain ⟨i, j, n⟩ := exists_pair_ne (Fin r)
    obtain ⟨c, e⟩ := all (Matrix.single i j 1) fun g => by
      obtain ⟨c, e⟩ := sc' _ ((QuotientGroup.eq_one_iff (g ^ p ^ k)).1 (Subsingleton.elim _ _))
      rw [e]; exact (Commute.one_left _).smul_left c
    simpa [n] using congrFun (congrFun e i) j
  have := pg.center_nontrivial
  obtain ⟨⟨z, m⟩, n⟩ := exists_ne (1 : Subgroup.center (E ⧸ S))
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨c, e⟩ := all (ρ z) fun g => by
    obtain ⟨c, e⟩ := sc' _ (QuotientGroup.eq.1 (show ((z * g : E) : E ⧸ S) = (g * z : E) from (Subgroup.mem_center_iff.1 m g).symm))
    have e1 : ρ (g * z) = c • ρ (z * g) := by rw [← mul_inv_cancel_left (z * g) (g * z), map_mul _ (z * g), e]; simp
    have e2 (n : ℕ) : ρ (g ^ n) * ρ z = c ^ n • (ρ z * ρ (g ^ n)) := by
      induction n with
      | zero => simp
      | succ n i => rw [pow_succ, map_mul, mul_assoc, ← map_mul, e1, map_mul, mul_smul_comm, ← mul_assoc, i, smul_mul_assoc, smul_smul, pow_succ', mul_assoc]
    have c1 : c ^ r = 1 := by
      have := congrArg Matrix.det e
      rw [map_mul, Matrix.det_mul, map_mul, Matrix.det_mul_comm, ← map_mul, mul_comm, ← Matrix.det_mul, iv] at this
      simpa using this.symm
    obtain ⟨a, h⟩ := pw g
    have c2 : c ^ p ^ a = 1 := by
      have := congrArg (· * ρ (z * g ^ p ^ a)⁻¹) (e2 (p ^ a))
      simp only [(cm _ h z).symm.eq, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one] at this
      simpa using (congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩).symm
    obtain ⟨b, -, o⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one c2)
    rw [Commute, SemiconjBy, e2, orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.out.one_lt).1
      ((Nat.le_of_dvd (by omega) (o ▸ orderOf_dvd_of_pow_eq_one c1)).trans hk))), one_smul]
  exact n (Subtype.ext ((QuotientGroup.eq_one_iff z).2 (sc z c e)))
end ProPGrothendieck.HyperbolicCurves

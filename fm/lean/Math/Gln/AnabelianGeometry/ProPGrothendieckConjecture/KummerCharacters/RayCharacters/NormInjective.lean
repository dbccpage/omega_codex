import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Polynomial

theorem exists_eigenvector_of_aeval_eq_zero {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] (T : Module.End K V) (W : Submodule K V)
    (hW : ∀ v ∈ W, T v ∈ W) (n : ℕ) : ∀ (Φ : K[X]), Φ.natDegree = n → Φ ≠ 0 → ∀ v ∈ W, v ≠ 0 → aeval T Φ v = 0 →
      ∃ ψ, Φ.eval ψ = 0 ∧ ∃ w ∈ W, w ≠ 0 ∧ T w = ψ • w := by
  induction n with
  | zero =>
    intro Φ hd h0 v _ hv h
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    simp [Algebra.algebraMap_eq_smul_one, hc, hv] at h
  | succ n ih =>
    intro Φ hd h0 v hvW hv h
    obtain ⟨ψ, hψ⟩ := IsAlgClosed.exists_root Φ (by
      rw [degree_eq_natDegree h0, hd]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hψ
    have hQ0 : Q ≠ 0 := by rintro rfl; simp [hQ] at h0
    by_cases h1 : T v - ψ • v = 0
    · exact ⟨ψ, hψ, v, hvW, hv, sub_eq_zero.1 h1⟩
    · have hn : Q.natDegree = n := by
        rw [hQ, natDegree_mul (X_sub_C_ne_zero ψ) hQ0, natDegree_X_sub_C] at hd; omega
      obtain ⟨a, ha, hw⟩ := ih Q hn hQ0 _ (W.sub_mem (hW v hvW) (W.smul_mem ψ hvW)) h1 (by
        rw [hQ, mul_comm, map_mul] at h
        simpa [Algebra.algebraMap_eq_smul_one] using h)
      exact ⟨a, by rw [hQ, eval_mul, ha, mul_zero], hw⟩

theorem norm_sum_pow_injective_of_finite_eigenvalues {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] (T : Module.End K V) (W : Submodule K V)
    (hW : ∀ v ∈ W, T v ∈ W) (hE : {ψ : K | ∃ w ∈ W, w ≠ 0 ∧ T w = ψ • w}.Finite) (p : ℕ) (hp : (p : K) ≠ 0) :
    ∃ M > 0, ∀ k, ∀ v ∈ W, ∑ e ∈ Finset.range p, (T ^ (M * k * e)) v = 0 → v = 0 := by
  classical
  refine ⟨∏ ψ ∈ hE.toFinset.filter IsOfFinOrder, orderOf ψ, Finset.prod_pos fun ψ h => (Finset.mem_filter.1 h).2.orderOf_pos, ?_⟩
  set M := ∏ ψ ∈ hE.toFinset.filter IsOfFinOrder, orderOf ψ with hM
  intro k v hvW h
  by_contra hv
  have hev : ∀ x : K, (∑ e ∈ Finset.range p, (X : K[X]) ^ (M * k * e)).eval x = ∑ e ∈ Finset.range p, (x ^ (M * k)) ^ e := by
    intro x; simp [eval_finset_sum, pow_mul]
  obtain ⟨ψ, h1, h2⟩ := exists_eigenvector_of_aeval_eq_zero T W hW _ (∑ e ∈ Finset.range p, (X : K[X]) ^ (M * k * e)) rfl
    (fun h0 => hp (by simpa [h0] using (hev 1).symm)) v hvW hv (by simpa [LinearMap.sum_apply] using h)
  rw [hev] at h1
  have h3 : ψ ^ (M * k) ≠ 1 := fun h => hp (by simpa [h] using h1)
  have h4 : (ψ ^ (M * k)) ^ p = 1 := by
    have := geom_sum_mul (ψ ^ (M * k)) p
    rw [h1, zero_mul] at this
    exact (sub_eq_zero.1 this.symm)
  have h5 : IsOfFinOrder ψ := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨M * k * p, Nat.pos_of_ne_zero fun h0 => ?_, by rw [pow_mul, h4]⟩
    rcases Nat.mul_eq_zero.1 h0 with h0 | h0
    · exact h3 (by rw [h0, pow_zero])
    · exact hp (by simp [h0])
  exact h3 (orderOf_dvd_iff_pow_eq_one.1 ((Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hE.mem_toFinset.2 h2, h5⟩)).mul_right k))
end ProPGrothendieck.KummerCharacters₂.E

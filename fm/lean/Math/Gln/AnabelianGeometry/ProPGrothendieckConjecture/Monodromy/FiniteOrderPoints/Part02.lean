import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open scoped Classical
theorem closedMatrixGroupDescendingChain_holds : ClosedMatrixGroupDescendingChain := by
  intro p h hp G _ _ _ π 𝒮 c ne cl
  let φ := (PadicInt.toZMod (p := p)).mapMatrix (m := Fin h)
  have k0 : ∀ A B, φ A = φ B ↔ ∃ C, A = B + (p : ℤ_[p]) • C := fun A B => ⟨fun e => by
    have : ∀ i j, (p : ℤ_[p]) ∣ A i j - B i j := fun i j => by rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ e i j))
    choose C a using this
    exact ⟨C, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (a i j)⟩, by rintro ⟨C, rfl⟩; ext; simp [φ]⟩
  let L := fun (S : Subgroup G) (n : ℕ) => φ '' {A | ∃ g ∈ S, π g = 1 + (p : ℤ_[p]) ^ (n + 2) • A}
  have mo : ∀ S, Monotone (L S) := fun S => monotone_nat_of_le_succ fun n => by
    rintro _ ⟨A, ⟨g, m, e⟩, rfl⟩
    obtain ⟨B, q⟩ : ∃ B, π g ^ p = 1 + (p : ℤ_[p]) • (p : ℤ_[p]) ^ (n + 2) • A + ((p : ℤ_[p]) ^ (n + 2)) ^ 2 • B := by
      rw [e]
      generalize (p : ℤ_[p]) ^ (n + 2) = t
      suffices ∀ k : ℕ, ∃ B, (1 + t • A) ^ k = 1 + (k : ℤ_[p]) • t • A + t ^ 2 • B from this p
      exact fun k => k.rec ⟨0, by simp⟩ fun k ⟨B, i⟩ => ⟨B + (k : ℤ_[p]) • (A * A) + t • (B * A), by rw [pow_succ, i]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; push_cast; module⟩
    exact ⟨_, ⟨_, pow_mem m p, by rw [map_pow, q]; module⟩, (k0 _ _).2 ⟨(p : ℤ_[p]) ^ n • B, rfl⟩⟩
  obtain ⟨_, ⟨S, m, rfl⟩, mi⟩ := (wellFounded_lt (α := Set (Matrix (Fin h) (Fin h) (ZMod p)))).has_min ((fun S => ⨆ n, L S n) '' 𝒮) (ne.image _)
  refine ⟨S, m, fun S' m' le g o => ?_⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨_, mo S'⟩
  have e : ∀ n ≥ N, L S n ≤ L S' n := fun n l => ((le_iSup _ n).trans (eq_of_le_of_not_lt (iSup_mono fun n => Set.image_mono fun A => .imp fun g => .imp_left (le ·)) (mi _ ⟨S', m', rfl⟩)).ge).trans
    (iSup_le fun k => (mo S' (le_max_left k N)).trans ((hN _ (le_max_right k N)).symm.trans (hN n l)).le)
  let ψ := ((PadicInt.toZModPow (p := p) (N + 2)).mapMatrix.toMonoidHom.comp π).toHomUnits
  have := (cl S' m').isCompact
  have k : ∀ n, ∃ s ∈ S', ∃ A, π (g ^ orderOf (ψ g) * s) = 1 + (p : ℤ_[p]) ^ (N + n + 2) • A := fun n => n.rec (by
    have q := congrArg Units.val ((map_pow ψ g _).trans (pow_orderOf_eq_one _))
    have : ∀ i j, (p : ℤ_[p]) ^ (N + 2) ∣ (π (g ^ orderOf (ψ g)) - 1) i j := fun i j => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      exact congrFun₂ ((map_sub (PadicInt.toZModPow (p := p) (N + 2)).mapMatrix _ 1).trans (sub_eq_zero.2 (q.trans (map_one _).symm))) i j
    choose A a using this
    exact ⟨1, one_mem _, A, by rw [mul_one, ← sub_eq_iff_eq_add']; exact Matrix.ext a⟩) fun n ⟨s, u, A, q⟩ => by
    obtain ⟨B, ⟨t, v, w⟩, z⟩ := e (N + n) le_self_add ⟨A, ⟨_, mul_mem (pow_mem o _) (le u), q⟩, rfl⟩
    obtain ⟨C, rfl⟩ := (k0 _ _).1 z.symm
    refine ⟨_, mul_mem u (inv_mem v), C * π t⁻¹, ?_⟩
    rw [← mul_assoc, map_mul, q, smul_add, ← add_assoc, ← w, add_mul, ← map_mul, mul_inv_cancel, map_one, smul_smul, smul_mul_assoc, ← pow_succ]; rfl
  choose s s1 A s2 using k
  obtain ⟨t, u, v⟩ := this.exists_mapClusterPt (f := Filter.atTop) (u := s) (Filter.tendsto_principal.2 (.of_forall s1))
  refine ⟨_, (orderOf_pos (ψ g)).ne', t⁻¹, inv_mem u, ?_⟩
  have : π (g ^ orderOf (ψ g)) * π t = 1 := Matrix.ext fun i j => by
    have l : Filter.Tendsto (fun n => (π (g ^ orderOf (ψ g)) * π (s n)) i j) Filter.atTop (nhds ((1 : Matrix _ _ ℤ_[p]) i j)) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => by
      simp only [← map_mul, s2, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, add_right_comm N n, pow_add _ _ n, mul_right_comm _ (_ ^ n), norm_mul _ (_ ^ n), norm_pow]
      exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)))
    exact eq_of_nhds_neBot ((v.continuousAt_comp (f := fun s => (π (g ^ orderOf (ψ g)) * π s) i j) (by fun_prop)).clusterPt.mono l)
  rw [← mul_inv_cancel_right (g ^ _) t, map_mul, map_mul, this, one_mul]
end ProPGrothendieck.MonodromyTensorLemmas.S

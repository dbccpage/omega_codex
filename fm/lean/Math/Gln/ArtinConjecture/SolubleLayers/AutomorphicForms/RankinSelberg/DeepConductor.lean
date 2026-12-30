import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.DeepRamification.ExtendCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.DeepRamification.Clifford
noncomputable section
namespace ArtinSoluble.X.A12
open LocalCorrespondence LocalCorrespondence.LF Slope Filter ArtinGaloisProofs Matrix Finset
open WeilDeligneDictionary (ramFix Through IsCond)
namespace Deep
variable {x : LF} {n f j : ℕ} {V : WD x n}

theorem ind_of (hn : n.Prime) (ir : V.Irr) {Φ : x.W} (hΦ : deg Φ = -1) : (∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ V.tr * nrm z = V.tr) →
    ∃ N v χ, Ind V.ρ Φ N v χ ∧ ∀ w, (n : ℤ) ∣ deg w → w ∈ N := fun ⟨z, ne, e⟩ => by
  obtain ⟨ν, hν⟩ : ∃ ν : x.W →* ℂ, ∀ w, ν w = ((x.q : ℂ) ^ z) ^ deg w :=
    ⟨⟨⟨fun w => ((x.q : ℂ) ^ z) ^ deg w, zpow_zero _⟩, fun a b => zpow_add₀ (by simp [(one_pos.trans (Slope.one_lt_q x)).ne']) (deg a) (deg b)⟩, fun _ => rfl⟩
  let π : x.W →* Mat n := ⟨⟨fun w => ν w • V.ρ w, by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul_comm]⟩
  obtain ⟨A, hA⟩ := DworkFamily.C.brauerNesbittIrreducibleCase_holds ℂ n x.W V.ρ.toHomUnits π.toHomUnits (.inl ringChar.eq_zero) (fun w => (congrFun e w).symm.trans (by
    rw [Pi.mul_apply, nrm, Complex.cpow_int_mul, ← hν, mul_comm]; exact (trace_smul (ν w) (V.ρ w)).symm)) ir.2
  obtain ⟨v, χ, h⟩ := exists_ind (ρ := V.ρ) (Φ := Φ) hn ν (by simpa [hν, hΦ]) A.isUnit fun w =>
    (congrArg Units.val (mul_eq_of_eq_mul_inv (hA w))).symm.trans (smul_mul_assoc (ν w) (V.ρ w) A.1)
  have : ((x.q : ℂ) ^ z) ^ n = 1 := by simpa [hν, hΦ, Deep.deg_pow] using h.mem
  exact ⟨_, v, χ, h, fun w ⟨k, e⟩ => by simp [hν, e, _root_.zpow_mul, this]⟩

variable {L : FiniteGaloisIntermediateField x.K x.Kb}

theorem codim_le₂ (S : Submodule ℂ (Fin n → ℂ)) : cd S ≤ n := by simp [cd]
theorem codim_ramFix_eq_zero_iff {i} : cd (ramFix V L.1 i) = 0 ↔ ∀ w ∈ ram L.1 i, V.ρ w = 1 := by
  refine ⟨fun h w m => ?_, fun h => ?_⟩
  · have := Submodule.eq_top_of_finrank_eq (S := ramFix V L.1 i) (by simpa using (sub_eq_zero.1 h).symm)
    exact ext_iff_mulVec.2 fun v => (mem_ramFix.1 (this.ge Submodule.mem_top) w m).trans (one_mulVec v).symm
  · rw [show ramFix V L.1 i = ⊤ from top_unique fun v _ => mem_ramFix.2 fun w m => by simp [h w m]]; simp [cd]

variable (V L j) in
def tail (b : ℕ) : ℚ := ∑ i ∈ Ico j b, wt L.1 (i + 1) * cd (ramFix V L.1 (i + 1))

theorem tail_zero (h : ∀ w ∈ ram L.1 (j + 1), V.ρ w = 1) (b) : tail j V L b = 0 :=
  sum_eq_zero fun i m => mul_eq_zero_of_right _ (codim_ramFix_eq_zero_iff.2 fun w k => h w (ram_anti (Nat.succ_le_succ (mem_Ico.1 m).1) k))

variable (c : IsCond V f) (t : Through V L.1)
include c t

variable (j) in
theorem cond_le : ∀ᶠ b in atTop, f ≤ n * (1 + ∑ i ∈ range j, wt L.1 (i + 1)) + tail j V L b := by
  filter_upwards [formula c t, eventually_ge_atTop j] with b e l
  rw [e, ← sum_range_add_sum_Ico _ l, ← add_assoc, mul_comm (n : ℚ), add_mul, one_mul, sum_mul]
  exact add_le_add (add_le_add (codim_le₂ _) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (codim_le₂ _) (wt_pos _ _).le)) le_rfl

theorem cond_le' (h : ∀ w ∈ ram L.1 (j + 1), V.ρ w = 1) : f ≤ n * (1 + ∑ i ∈ range j, wt L.1 (i + 1)) := by
  simpa only [tail_zero h, add_zero, eventually_const] using cond_le j c t

theorem cond_of (h : ∀ u, (∀ w ∈ ram L.1 j, V.ρ w *ᵥ u = u) → u = 0) : ∀ᶠ b in atTop, f = n * (1 + ∑ i ∈ range j, wt L.1 (i + 1)) + tail j V L b := by
  filter_upwards [formula c t, eventually_ge_atTop j] with b e l
  rw [e, ← sum_range_add_sum_Ico _ l, ← add_assoc, mul_comm (n : ℚ), add_mul, one_mul, sum_mul]
  have z (S : Submodule ℂ (Fin n → ℂ)) (h : ∀ u ∈ S, u = 0) : cd S = n := by rw [S.eq_bot_iff.2 h]; simp [cd]
  exact congrArg (· + _) (congrArg₂ _ (z _ fun u m => h u fun w k => (mem_inertiaInvariants_ker_monodromy.1 m).1 w k.1)
    (sum_congr rfl fun i l => congrArg _ (z _ fun u m => h u fun w k => mem_ramFix.1 m w (ram_anti (mem_range.1 l) k))))

theorem exists_break (ir : V.Irr) {k : ℕ} (k0 : 0 < k) (e : f = n * (1 + k)) : ∃ j, ∑ i ∈ range j, wt L.1 (i + 1) = k ∧ ∀ w ∈ ram L.1 (j + 1), V.ρ w = 1 := by
  obtain ⟨b, H⟩ := eventually_atTop.1 (formula c t)
  have h := (H (b + 1) b.le_succ).symm.trans (H b le_rfl)
  rw [add_right_inj, sum_range_succ, add_eq_left, mul_eq_zero_iff_left (wt_pos _ _).ne', codim_ramFix_eq_zero_iff] at h
  clear H
  induction b with
  | zero => simpa [e, ir.1, k0.ne'] using cond_le' c t h
  | succ b ih =>
    rcases ir.2 (ramFix V L.1 (b + 1)) (fun g u m => mem_ramFix.2 fun w k => by
      conv_rhs => rw [← mem_ramFix.1 m _ (ram_conj k g)]
      simp only [mulVec_mulVec, ← map_mul, mul_assoc, mul_inv_cancel_left]) with z | z
    · obtain ⟨_, E⟩ := (cond_of c t fun u m => z.le (mem_ramFix.2 m)).exists
      exact ⟨_, by simpa [tail_zero h, e, ir.1.ne'] using E.symm, h⟩
    · exact ih (codim_ramFix_eq_zero_iff.1 (by rw [z]; simp [cd]))

omit c t in
theorem exists_twist (V : WD x n) (ψ : x.W →* ℂˣ) (o : IsOpen {w | ψ w = 1}) :
    ∃ (χ : WD x 1) (T : WD x n), V.IsTensorProductWD χ T ∧ ∀ w, χ.ρ w = (ψ w).1 • 1 ∧ T.ρ w = (ψ w).1 • V.ρ w :=
  ⟨e_e22.tw ⟨1, 0, by simp, .zero, by simp, fun _ => by simp [Module.End.isSemisimple_id]⟩ ψ o, e_e22.tw V ψ o,
    ⟨by simp, (LinearMap.lsmul ℂ _ ∘ₗ LinearMap.proj 0).flip, top_unique fun v _ => Submodule.subset_span ⟨v, 1, by simp⟩,
      fun a b => by simp [e_e22.tw, mulVec_smul, smul_mulVec, smul_smul, mul_comm]⟩, fun _ => ⟨rfl, rfl⟩⟩
end Deep
open Deep

theorem CCliff_holds : ArtinGalois.BaseChangeLemmaOfInputs.CCliff := fun x n V Φ hn ir hΦ z => by
  obtain ⟨N, v, χ, h, m⟩ := ind_of hn ir hΦ z
  obtain ⟨b, hb⟩ := h.basis
  exact ⟨b, χ, fun i w z => by rw [hb, h.conj (m w (by simp [z]))], fun w z => h.inner (m w (by simp [z])) h.mem⟩

theorem CCondDeep_holds : ArtinGalois.BaseChangeLemmaOfInputs.CCondDeep := fun hLLC hA _ _ a ε r hL x n m e V V' U hn lt e2 ir z cV min ten => by
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨N, v, χ, h, mem⟩ := ind_of hn ir hΦ z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e by omega)
  have k0 : 0 < k := by omega
  have n0 : (0 : ℚ) < n := mod_cast ir.1
  have C {n} (V : WD x n) := (hA a ε r hL x n V).1
  have T : Deep.IsTensorProductRep V.ρ V'.ρ U.ρ := ⟨rfl, ten.2.imp fun _ h => ⟨h.1, fun a b => (h.2 a b).2⟩⟩
  obtain ⟨L, ⟨tV, tV'⟩, tU, ext⟩ := (((through V).and (through V')).and ((through U).and (exists_ext hLLC hA hL ir.1 (fun _ _ a b => h.mul (mem _ a) (mem _ b))
    V.smooth V.ρ.map_one (fun w (e : _ = _) d => smul_left_injective ℂ h.ne (by simpa [e] using (h.eig w (mem w d)).symm)) k0))).exists
  have le {L : IntermediateField x.K x.Kb} {j} : ram L j ⊆ N := fun w m => mem w (by simp [m.1])
  obtain ⟨j, sum, triv⟩ := exists_break (C V) tV ir k0 cV
  rcases h.scalar_or (H := ram L.1 j) hn (fun _ => ram_conj) le T lt with s | s
  · exfalso
    obtain ⟨ψ, o, H⟩ := ext j sum fun w m => h.invariant (le m) (s w m)
    obtain ⟨X, T, ten, E⟩ := exists_twist V ψ o
    obtain ⟨L, ⟨tV, tX⟩, tT, H⟩ := (((through V).and (through X)).and ((through T).and H)).exists
    obtain ⟨j, sum, triv⟩ := exists_break (C V) tV ir k0 cV
    obtain ⟨b, hb⟩ := h.basis
    have one (w) (m : w ∈ ram L.1 j) : T.ρ w = 1 := toLin'.injective (b.ext fun i => by
      have := H j sum _ (ram_conj m (Φ ^ i.val))
      rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
      rw [toLin'_apply, toLin'_apply, (E w).2, smul_mulVec, hb, h.conj (le m), smul_smul, this, one_smul, one_mulVec])
    have cX := cond_le' (j := j) (C X) tX fun w m => by
      have := congrFun₂ (one w (ram_anti j.le_succ m)) ⟨0, ir.1⟩ ⟨0, ir.1⟩
      simp [E, show ψ w = 1 by simpa [E, triv w m] using this]
    rw [sum, Nat.cast_one, one_mul] at cX
    rw [mul_one] at min
    rcases j with _ | j
    · exact k0.ne' (by simpa using sum.symm)
    have cT := cond_le' (C T) tT one
    rw [min X T (mod_cast cX) ten, Nat.cast_mul, mul_le_mul_iff_right₀ n0] at cT
    rw [sum_range_succ] at sum
    push_cast at cT; linarith only [cT, sum, wt_pos L.1 (j + 1)]
  obtain ⟨b, eU, lV⟩ := ((cond_of (C U) tU s).and (Deep.cond_le j (C V') tV')).exists
  rw [sum] at eU lV
  have t0 : 0 ≤ Deep.tail j U L b := sum_nonneg fun i _ => mul_nonneg (wt_pos _ _).le (codim_nonneg₂ _)
  have t1 : n * Deep.tail j V' L b ≤ Deep.tail j U L b := (mul_sum ..).trans_le (sum_le_sum fun i l => by
    have := T.finrank_le (H := ram L.1 (i + 1)) (fun w k => triv w (ram_anti (Nat.succ_le_succ (mem_Ico.1 l).1) k))
      (S := ramFix U L.1 (i + 1)) (S' := ramFix V' L.1 (i + 1)) (fun _ => mem_ramFix.1) fun _ => mem_ramFix.2
    rw [mul_left_comm, mul_le_mul_iff_right₀ (wt_pos _ _), cd, cd, mul_sub, Nat.cast_mul]
    exact sub_le_sub_left (mod_cast this) _)
  refine ⟨?_, ?_, eq_bot_iff.2 fun u m => s u fun w k => ?_⟩
  · qify at eU ⊢; linarith only [eU, t0]
  · qify at eU ⊢; nlinarith only [eU, t1, lV, n0]
  · simpa [sub_mulVec, sub_eq_zero] using (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m w) k.1

end ArtinSoluble.X.A12

import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.AdditiveCharacters
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
def LocalKernelSupport (V : P ka K) (π : Kˣ) (n : ℕ) (β : ℤ) (h : GL (Fin k) K) : Prop := MatrixEntriesDivisibleByPow V.1 π h⁻¹.val (-n) ∧ V.1.valuation h.val.det = V.1.valuation π ^ β
def LocalTraceKernel (V : P ka K) (π : Kˣ) (χ : K → Om) (n : ℕ) (β : ℤ) (h : GL (Fin k) K) : Om := if LocalKernelSupport V π n β h then χ h⁻¹.val.trace else 0
def NormalisedKernelSum (V : P ka K) (π : Kˣ) (χ : K → Om) (n : ℕ) (β : ℤ) (W : GL (Fin k) K → Om) : Om :=
  CosetSum₅ (LocalCongruenceSubgroup₂ V k n) (fun h => LocalTraceKernel V π χ n β h * W h) / (LocalCongruenceSubgroup₂ V k n).relIndex (Kx k V)
variable {V : P ka K} {χ : AddChar K Om} {n N : ℕ} {β : ℤ} {W : GL (Fin k) K → Om}
theorem matrixEntriesDivisibleByPow_mul_inv_iff {π : Kˣ} {n : ℤ} (h : GL (Fin k) K) {u} (a : u ∈ Kx k V) : MatrixEntriesDivisibleByPow V.1 π (h * u)⁻¹.val n ↔ MatrixEntriesDivisibleByPow V.1 π h⁻¹.val n := by
  simpa only [Units.val_one, mul_one, _root_.mul_inv_rev, Units.val_mul] using md_mul_Kg_iff (π := π) (x := h⁻¹.val) (n := n) (inv_mem a) (one_mem _)
theorem localKernelSupport_mul_iff {π : Kˣ} (h : GL (Fin k) K) {u} (a : u ∈ Kx k V) : LocalKernelSupport V π n β (h * u) ↔ LocalKernelSupport V π n β h := by
  rw [LocalKernelSupport, matrixEntriesDivisibleByPow_mul_inv_iff h a, Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_Kx a, mul_one, LocalKernelSupport]
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem relIndex_localCongruenceSubgroup_ne_zero (V : P ka K) (n : ℕ) : (LocalCongruenceSubgroup₂ V k n).relIndex (Kx k V) ≠ 0 := fun a => E.relIndex_JN_pi_Kx_ne_zero (k := k) (N := Finsupp.single V n) (by simp) (by
  rw [LocalCongruenceSubgroup₂, Subgroup.relIndex_comap] at a
  refine Subgroup.relIndex_eq_zero_of_le_right ?_ a
  rintro _ ⟨c, b, rfl⟩ X -
  exact single_K b X)
theorem localCongruenceSubgroup_antitone (h : n ≤ N) : LocalCongruenceSubgroup₂ V k N ≤ LocalCongruenceSubgroup₂ V k n := fun _ a => (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by omega) ((E.mem_cg (by omega)).1 a))
theorem md_sub_one_of_mem_cg {u} (a : u ∈ LocalCongruenceSubgroup₂ V k n) : MatrixEntriesDivisibleByPow V.1 (pi V) (u.val - 1) n := (E.cong_iff.1 ((E.mem_cg (by omega)).1 a)).2
theorem le_and_length_of_localKernelSupport {h : GL (Fin k) K} (a : LocalKernelSupport V (pi V) n β h) : β ≤ k * n ∧ Lo.Len V.1 (pi V) (((Lo.pw (pi V) fun _ => n)⁻¹ * h) ^ ((-1 : ℤˣ) : ℤ)) (k * n - β).toNat := by
  obtain ⟨m, b⟩ := E.int_len (md_neg_iff_int_scalar_mul.1 a.1)
  have p0 : V.1.valuation (pi V) ≠ 0 := by simp
  have : (m : ℤ) + β = k * n := valuation_zpow_injective₃ (E.hp V).1 (by
    rw [zpow_add₀ p0, ← a.2, zpow_natCast, ← b.2, ← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel_right, uniformizerDiagonal_val₃, det_diagonal]
    simp [← zpow_natCast, ← _root_.zpow_mul, mul_comm])
  refine ⟨by omega, ?_⟩
  rw [show (k * n - β).toNat = m by omega]
  simpa [pw_const_mul_eq_mul_pw_const] using b
theorem ri_localTraceKernel (f : Lo.Fr V.1 (pi V) χ) (h : n ≤ N) : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) (LocalTraceKernel V (pi V) χ n β) := fun g u hu => by
  refine if_ctx_congr (localKernelSupport_mul_iff g (E.cg_le (by omega) hu)) (fun a => ?_) fun _ => rfl
  have := ((E.md_sub_one_of_mem_cg (inv_mem (E.localCongruenceSubgroup_antitone h hu))).mul a.1).tr
  rw [add_neg_cancel, dv0] at this
  rw [← mul_one (χ g⁻¹.val.trace), ← f.2.2.2.2.1 _ this, ← χ.map_add_eq_mul, sub_mul, trace_sub, _root_.mul_inv_rev, Units.val_mul]; simp
theorem fi_localTraceKernel_mul (f : Lo.Fr V.1 (pi V) χ) (h : n ≤ N) (hW : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) W) : IsRightInvariantFiniteSupport (LocalCongruenceSubgroup₂ V k N) fun g => LocalTraceKernel V (pi V) χ n β g * W g := by
  have := E.fr.2.2.1
  have r : IsRightInvariantUnder₆ (Kx k V) fun c => if Lo.Len V.1 (pi V) (c ^ ((-1 : ℤˣ) : ℤ)) (k * n - β).toNat then (1 : Om) else 0 := fun g u hu => by simp only [len_K _ hu]
  refine (cosetSum_subgroup_eq_relIndex_mul E.kf.2.2.1 (E.cg_le (by omega)) (E.relIndex_localCongruenceSubgroup_ne_zero V N) ((Sm_comp_mul_left _ r (Lo.pw (pi V) fun _ => n)⁻¹).2 ⟨r, (E.len_fin (-1) V _).subset fun c a => by simpa using a⟩)).1.mono
    (fun g u hu => by simp only [E.ri_localTraceKernel f h g u hu, hW g u hu]) fun g a => ?_
  rw [if_pos (E.le_and_length_of_localKernelSupport (by_contra fun b => a (by rw [LocalTraceKernel, if_neg b, zero_mul]))).2]; exact one_ne_zero
theorem exists_localCongruenceSubgroup_char_trace_ne_one (f : Lo.Fr V.1 (pi V) χ) (hn : 1 ≤ n) {m : Matrix (Fin k) (Fin k) K} (h : ¬ MatrixEntriesDivisibleByPow V.1 (pi V) m (-n)) :
    ∃ u ∈ LocalCongruenceSubgroup₂ V k n, MatrixEntriesDivisibleByPow V.1 (pi V) ((u.val - 1) * m) (-1) ∧ χ ((u.val - 1) * m).trace ≠ 1 := by
  obtain ⟨x, a, b⟩ := f.2.2.2.2.2
  simp only [MatrixEntriesDivisibleByPow, not_forall] at h
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, -, mx⟩ := Finset.exists_max_image Finset.univ (fun a : Fin k × Fin k => V.1.valuation (m a.1 a.2)) ⟨(i, j), by simp⟩
  replace h : ¬ Lo.IsDivisibleByUniformizerPow V.1 (pi V) (m i j) (-n) := fun e => h (dv_iff_valuation_le_zpow₃.2 ((mx (_, _) (by simp)).trans (dv_iff_valuation_le_zpow₃.1 e)))
  have m0 : m i j ≠ 0 := fun e => h (e ▸ uniformizerPowDvd_zero _)
  have d : MatrixEntriesDivisibleByPow V.1 (pi V) (single j i (x / pi V / m i j)) n := fun s t => by
    rw [single_apply]; split_ifs
    swap
    · exact uniformizerPowDvd_zero _
    have := mul_mem a ((E.un V (m i j / pi V ^ (-n : ℤ))⁻¹).2 (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (V.1.valuation_le_one_iff _).1 h))))
    unfold Lo.IsDivisibleByUniformizerPow; convert this using 1; simp; field_simp
  have d1 := uniformizerPowDvd_add (uniformizerPowDvd_mono (E.un V) (det_tr (E.un V) d) (m := 1) (by omega)) (uniformizerPowDvd_mono (E.un V) d.tr (m := 1) (by omega))
  have d0 : (1 + single j i (x / pi V / m i j)).det ≠ 0 := fun e => by
    rw [e, sub_add_cancel, zero_sub, uniformizerPowDvd_neg, Lo.IsDivisibleByUniformizerPow, zpow_one, E.un V] at d1
    simp at d1
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ d0, (E.cg_d (by omega) _).1 (by simpa [MatrixEntriesDivisibleByPow] using d), ?_⟩
  rw [GeneralLinearGroup.val_mkOfDetNeZero, add_sub_cancel_left, trace_single_mul, smul_eq_mul, div_mul_cancel₀ _ m0]
  refine ⟨fun s t => ?_, b⟩
  by_cases e : s = j
  · subst e
    have := mul_mem a ((V.1.valuation_le_one_iff (m i t / m i s)).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (mx (i, t) (by simp)) zero_le))
    rw [single_mul_apply_same]
    unfold Lo.IsDivisibleByUniformizerPow; convert this using 1; simp; field_simp
  · rw [single_mul_apply_of_ne _ _ _ _ _ e]; exact uniformizerPowDvd_zero _
theorem cosetSum_char_trace_eq_relIndex_mul_normalisedKernelSum (f : Lo.Fr V.1 (pi V) χ) (hn : 1 ≤ n) (hW : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) W) {J} (le : J ≤ LocalCongruenceSubgroup₂ V k n) (ix : J.relIndex (LocalCongruenceSubgroup₂ V k n) ≠ 0) {U : GL (Fin k) K → Om} (hU : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) U)
    (fi : IsRightInvariantFiniteSupport J fun g => χ g⁻¹.val.trace * U g) (e : ∀ g, MatrixEntriesDivisibleByPow V.1 (pi V) g⁻¹.val (-n) → χ g⁻¹.val.trace * U g = LocalTraceKernel V (pi V) χ n β g * W g) :
    CosetSum₅ J (fun g => χ g⁻¹.val.trace * U g) = J.relIndex (Kx k V) * NormalisedKernelSum V (pi V) χ n β W := by
  have := E.fr.2.2.1
  obtain ⟨a, b⟩ := cosetSum_subgroup_eq_relIndex_mul E.kf.2.2.1 le ix (E.fi_localTraceKernel_mul (β := β) f le_rfl hW)
  have lk := E.cg_le (V := V) (k := k) (n := n) (by omega)
  have c : IsRightInvariantFiniteSupport J fun g => if MatrixEntriesDivisibleByPow V.1 (pi V) g⁻¹.val (-n) then 0 else χ g⁻¹.val.trace * U g := fi.mono
    (fun g u hu => if_congr (matrixEntriesDivisibleByPow_mul_inv_iff g (lk (le hu))) rfl (fi.1 g u hu)) fun g z y => z (by rw [y, ite_self])
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ le lk, NormalisedKernelSum, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (E.relIndex_localCongruenceSubgroup_ne_zero V n)), ← b, ← add_zero (CosetSum₅ J fun g => LocalTraceKernel _ _ _ _ _ _ * _),
    ← cosetSum_eq_zero_of_nontrivial_multiplier le c fun g => ?_, ← cosetSum_add a c]
  · refine congrArg _ (funext fun g => ?_)
    split_ifs with z
    · rw [e g z, add_zero]
    · rw [LocalTraceKernel, if_neg fun y => z y.1, zero_mul, zero_add]
  by_cases z : MatrixEntriesDivisibleByPow V.1 (pi V) g⁻¹.val (-n)
  · exact ⟨1, one_mem _, 0, zero_ne_one, fun y hy => by rw [one_mul, if_pos ((matrixEntriesDivisibleByPow_mul_inv_iff g (lk hy)).2 z), mul_zero]⟩
  obtain ⟨u, hu, u1, u2⟩ := E.exists_localCongruenceSubgroup_char_trace_ne_one f hn z
  refine ⟨u⁻¹, inv_mem hu, _, u2, fun y hy => ?_⟩
  have t := dv0.1 (uniformizerPowDvd_mono (E.un V) ((E.md_sub_one_of_mem_cg (inv_mem hy)).mul u1).tr (by omega))
  have s := mul_mem (inv_mem hu) hy
  rw [if_neg (mt (matrixEntriesDivisibleByPow_mul_inv_iff g (lk s)).1 z), if_neg (mt (matrixEntriesDivisibleByPow_mul_inv_iff g (lk hy)).1 z), hU g _ s, hU g _ hy, ← mul_assoc (χ _), ← mul_one (χ _ * χ _), ← f.2.2.2.2.1 _ t,
    ← χ.map_add_eq_mul, ← χ.map_add_eq_mul, ← trace_add, ← trace_add]
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  congr 3; noncomm_ring
theorem conj_mem_localCongruenceSubgroup (hn : 1 ≤ n) {u c : GL (Fin k) K} {s : ℕ} (a : MatrixEntriesDivisibleByPow V.1 (pi V) u.val (-s)) (b : MatrixEntriesDivisibleByPow V.1 (pi V) u⁻¹.val (-s)) (h : n + 2 * s ≤ N) (hc : c ∈ LocalCongruenceSubgroup₂ V k N) : u * c * u⁻¹ ∈ LocalCongruenceSubgroup₂ V k n := by
  refine (E.cg_d (by omega) _).1 ?_
  have := ((a.mul (E.md_sub_one_of_mem_cg hc)).mul b).mono (E.un V) (m := n) (by omega)
  rwa [mul_sub, sub_mul, mul_one, u.mul_inv] at this
theorem normalisedKernelSum_translate_comm (f : Lo.Fr V.1 (pi V) χ) (hW : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) W) {u : GL (Fin k) K} {s : ℕ} (a : MatrixEntriesDivisibleByPow V.1 (pi V) u.val (-s)) (b : MatrixEntriesDivisibleByPow V.1 (pi V) u⁻¹.val (-s)) (hn : 1 + 2 * s ≤ n) (h : n + 2 * s ≤ N) :
    IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) (fun g => W (g * u)) ∧ NormalisedKernelSum V (pi V) χ N β (fun g => W (g * u)) = NormalisedKernelSum V (pi V) χ n β fun g => W (u * g) := by
  have := E.fr.2.2.1
  have le : ConjugateSubgroup u (LocalCongruenceSubgroup₂ V k N) ≤ LocalCongruenceSubgroup₂ V k n := fun c hc => by simpa [mul_assoc] using E.conj_mem_localCongruenceSubgroup (by omega) b a h hc
  have lk := E.cg_le (V := V) (k := k) (n := n) (by omega)
  have r : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) fun g => W (g * u) := fun g c hc => by simpa [mul_assoc] using hW (g * u) _ (E.conj_mem_localCongruenceSubgroup (by omega) b a h hc)
  refine ⟨r, ?_⟩
  obtain ⟨fi, e⟩ := cosetSum_conjugate u (E.fi_localTraceKernel_mul (β := β) f le_rfl r)
  have un : (ConjugateSubgroup u (LocalCongruenceSubgroup₂ V k N)).relIndex (Kx k V) = (LocalCongruenceSubgroup₂ V k N).relIndex (Kx k V) := by
    obtain ⟨d, x, hx, y, hy, -, rfl⟩ := (E.kl.1 K V.1 (pi V) Om χ k f u).2
    exact relIndex_conjugateSubgroup_eq ti (fun _ => ti_mem_Kg_iff) hx hy (Units.ext (diagonal_transpose _)) (E.cg_le (by omega)) (le.trans lk)
  have i0 := E.relIndex_localCongruenceSubgroup_ne_zero (k := k) V N
  have iv : ∀ g : GL (Fin k) K, (u * g * u⁻¹)⁻¹.val = u.val * g⁻¹.val * u⁻¹.val := fun g => by rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  have z : (fun g => LocalTraceKernel V (pi V) χ N β (u * g * u⁻¹) * W (u * g * u⁻¹ * u)) = fun g => χ g⁻¹.val.trace * if LocalKernelSupport V (pi V) N β (u * g * u⁻¹) then W (u * g) else 0 := funext fun g => by
    rw [LocalTraceKernel, iv, trace_units_conj, inv_mul_cancel_right]; split_ifs <;> simp
  rw [z] at fi e
  have r' : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) fun g => W (u * g) := fun g c hc => by simpa [mul_assoc] using hW (u * g) c hc
  rw [NormalisedKernelSum, ← e, E.cosetSum_char_trace_eq_relIndex_mul_normalisedKernelSum f (by omega) r' le (fun y => i0 (un ▸ Subgroup.relIndex_eq_zero_of_le_right lk y)) (fun g c hc => if_congr ?_ (r' g c hc) rfl) fi fun g y => ?_,
    un, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 i0)]
  · rw [← localKernelSupport_mul_iff (u * g * u⁻¹) (E.cg_le (by omega) (E.conj_mem_localCongruenceSubgroup le_rfl a b hn hc))]; simp [mul_assoc]
  · rw [LocalTraceKernel, LocalKernelSupport, LocalKernelSupport, and_iff_right y, and_iff_right (iv g ▸ ((a.mul y).mul b).mono (E.un V) (by omega)), Units.val_mul, Units.val_mul, det_units_conj]
    split_ifs <;> simp
theorem normalisedKernelSum_eq_of_level_le (f : Lo.Fr V.1 (pi V) χ) (hW : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) W) (hn : 1 ≤ n) (h : n ≤ N) : NormalisedKernelSum V (pi V) χ N β W = NormalisedKernelSum V (pi V) χ n β W := by
  simpa using (E.normalisedKernelSum_translate_comm (β := β) (s := 0) f hW (mdK (one_mem _)) (mdK (inv_mem (one_mem _))) hn h).2
theorem normalisedKernelSum_right_translate_eq_left (f : Lo.Fr V.1 (pi V) χ) (hW : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k n) W) (hn : 1 ≤ n) (u : GL (Fin k) K) : (∃ M, ∀ N : ℕ, M ≤ N → IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) fun g => W (g * u)) ∧
    ∀ N : ℕ, 1 ≤ N → IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ V k N) (fun g => W (g * u)) → NormalisedKernelSum V (pi V) χ N β (fun g => W (g * u)) = NormalisedKernelSum V (pi V) χ n β fun g => W (u * g) := by
  obtain ⟨s, a⟩ := E.bound {V} fun _ => u.val
  obtain ⟨t, b⟩ := E.bound {V} fun _ => u⁻¹.val
  have := fun N => E.normalisedKernelSum_translate_comm (β := β) (N := N) (n := n + 2 * (s + t)) (s := s + t) f (fun g c hc => hW g c (E.localCongruenceSubgroup_antitone (by omega) hc)) ((a V (by simp)).mono (E.un V) (by omega))
    ((b V (by simp)).mono (E.un V) (by omega)) (by omega)
  refine ⟨⟨_, fun N h => (this N h).1⟩, fun N h r => ?_⟩
  rw [← E.normalisedKernelSum_eq_of_level_le f r h (Nat.le_add_left _ _), (this _ (Nat.le_add_right _ _)).2, E.normalisedKernelSum_eq_of_level_le f (fun g c hc => by simpa [mul_assoc] using hW (u * g) c hc) hn (by omega)]
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient

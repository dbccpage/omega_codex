import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamDensity.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BdRPlusDensity
open Ideal PadicHodge PadicHodge.G ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem core {M : IntermediateField ℚ_[p] (Qp p)} (hE : ExInt M) {u U V : BdRPlus p} (hUV : U * V = 1) (hu : xiBdRPlus p = u * U)
    (hσu : ∀ s ∈ M.fixingSubgroup, σDp s u = u)
    (hcl : ∀ K N : ℕ, ∃ a ∈ M, IsNearZeroDeRham K N (u - fD p a)) :
    ∀ κ N K : ℕ, κ ≤ K → ∃ N0 c : ℕ, ∀ z : BdRPlus p, Bd κ 0 z →
      (∀ s ∈ M.fixingSubgroup, IsNearZeroDeRham κ N0 (σDp s z - z)) →
      ∃ b ∈ M, IsNearZeroDeRham κ N (z - fD p b) ∧ Bd K c (fD p b) := by
  have huV : u = xiBdRPlus p * V := by rw [hu, mul_assoc, hUV, mul_one]
  intro κ
  induction κ with
  | zero =>
    intro N K _
    exact ⟨0, 0, fun z _ _ => ⟨0, zero_mem _, ⟨0, z, by simp⟩, by rw [map_zero]; exact Bd.zero⟩⟩
  | succ κ ih =>
    intro N K hK
    obtain ⟨cU, hcU⟩ := Bd.ex κ U
    obtain ⟨cu, hcu⟩ := Bd.ex (κ + 1) u
    obtain ⟨cu', hcu'⟩ := Bd.ex K u
    obtain ⟨N0', c1, hIH⟩ := ih (N + cu + cU) K (by omega)
    refine ⟨N + N0' + cU + p, cu' + (c1 + cU), fun z hz hinv => ?_⟩
    set N2 := N + N0' + cU with hN2
    obtain ⟨r, d, ez⟩ := hz
    rw [pow_zero, one_mul] at ez
    have hθ : ∀ s ∈ M.fixingSubgroup, ‖σC s (thD p z) - thD p z‖ ≤ ‖(p : ℂ_[p])‖ ^ (N2 + p) := by
      intro s hs
      obtain ⟨r1, d1, e1⟩ := hinv s hs
      have h1 := congrArg (thD p) e1
      rw [map_sub, thetaBdR_galois, map_add, map_mul, map_mul, map_pow, map_pow, thetaBdR_xi,
        zero_pow (Nat.add_one_ne_zero κ), zero_mul, add_zero, map_natCast, thetaBdR_ainfToBdRPlus] at h1
      rw [h1, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (nOC _)
    obtain ⟨b0, hyp364, hb0⟩ := axC M.fixingSubgroup (thD p z) _ (pow_pos norm_p_padicComplex_pos _) hθ
    rw [prime_pow_mul_norm_pow] at hb0
    have hb0M : b0 ∈ M := mem_of_fix hyp364
    have hθz : thD p z = θ p r := by
      rw [ez, map_add, map_mul, map_pow, thetaBdR_xi, zero_pow (Nat.add_one_ne_zero κ), zero_mul, add_zero, thetaBdR_ainfToBdRPlus]
    have hb01 : ‖b0‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends, ← sub_sub_cancel (thD p z) (b0 : ℂ_[p]), sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [hθz]; exact nOC _) ?_)
      rw [norm_neg]
      exact hb0.trans (pow_le_one₀ (norm_nonneg _) norm_p_lt.le)
    obtain ⟨β, hβM, rs, ds, hβ, eβ⟩ := exInt_iter hE K N2 hb0M hb01
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
    have hθβ : thD p (fD p β) = θ p rs := by
      rw [eβ, map_add, map_mul, map_pow, thetaBdR_xi, zero_pow (by omega : κ + 1 + k ≠ 0), zero_mul, add_zero, thetaBdR_ainfToBdRPlus]
    have h3 : θ p (r - rs) ∈ span {(p : PadicComplexIntegers₃ p)} ^ N2 := by
      rw [mem_span_p_pow_iff_norm_le, map_sub]
      push_cast
      rw [← hθz, ← hθβ, thetaBdR_algClosureToBdRPlus, ← sub_add_sub_cancel _ (b0 : ℂ_[p])]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb0 ?_)
      rw [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, ← npQ]
      exact hβ
    obtain ⟨o, ho⟩ := mem_span_singleton_pow_iff_pow_dvd.1 h3
    obtain ⟨s0, rfl⟩ := θ_surj o
    obtain ⟨q, hq⟩ : xi p ∣ r - rs - p ^ N2 * s0 := by
      rw [xi_dvd, map_sub, ho, map_mul, map_pow, map_natCast, sub_self]
    set w' := U * (aD p q + xiBdRPlus p ^ κ * (d - xiBdRPlus p ^ k * ds)) with hw'
    have eE : z - fD p β = (p : BdRPlus p) ^ N2 * aD p s0 + u * w' := by
      have := congrArg (aD p) hq
      simp only [map_sub, map_mul, map_pow, map_natCast] at this
      rw [ez, eβ, hw', ← mul_assoc u U, ← hu]
      linear_combination this
    have hbdw : Bd κ cU w' := by
      have := hcU.mul ((Bd.bounded_of_ainf (κ := κ) q).add
        (⟨0, d - xiBdRPlus p ^ k * ds, by simp⟩ : Bd κ 0 (xiBdRPlus p ^ κ * (d - xiBdRPlus p ^ k * ds))))
      rw [add_zero] at this
      exact this
    have hinvw : ∀ s ∈ M.fixingSubgroup, IsNearZeroDeRham κ N0' (σDp s ((p : BdRPlus p) ^ cU * w') - (p : BdRPlus p) ^ cU * w') := by
      intro s hs
      have e2 := congrArg (σDp s) eE
      rw [map_sub, deRhamGalois_fixes_of_mem hs hβM, map_add, map_mul, map_mul, map_pow, map_natCast, galois_ainfToBdRPlus, hσu s hs] at e2
      have h4 : IsNearZeroDeRham (κ + 1) N2 (u * (σDp s w' - w')) := by
        have h5 : u * (σDp s w' - w') = (σDp s z - z) - (p : BdRPlus p) ^ N2 * aD p (σA s s0 - s0) := by
          rw [map_sub]; linear_combination eE - e2
        rw [h5]
        exact ((hinv s hs).mono (N' := N2) le_rfl (by omega)).sub (IsNearZeroDeRham.near_p_pow_mul_of_ainf _)
      rw [huV, mul_assoc] at h4
      have h6 : IsNearZeroDeRham κ (N + N0') (σDp s w' - w') := by
        have := IsNearZeroDeRham.mul_bd (N := N + N0') (c := cU) h4.near_of_near_succ_xi_mul hcU
        convert this using 1
        linear_combination -(σDp s w' - w') * hUV
      have := h6.pmul cU
      rw [map_mul, map_pow, map_natCast]
      convert this.mono (N' := N0') le_rfl (by omega) using 1
      ring
    obtain ⟨b1, hb1M, hb1, hyp365⟩ := hIH _ hbdw.shift hinvw
    have hpQ : ((p : Qp p) ^ cU) ≠ 0 := pow_ne_zero _ natCast_p_ne_zero_algClosure
    have hb1' : (p : BdRPlus p) ^ cU * fD p (b1 / (p : Qp p) ^ cU) = fD p b1 := by
      rw [← map_natCast (fD p), ← map_pow, ← map_mul, mul_div_cancel₀ _ hpQ]
    have hw1 : IsNearZeroDeRham κ (N + cu) (w' - fD p (b1 / (p : Qp p) ^ cU)) := by
      refine IsNearZeroDeRham.div_p (c := cU) ?_
      rw [mul_sub, hb1']
      exact hb1
    have hbd1 : Bd (κ + 1 + k) (c1 + cU) (fD p (b1 / (p : Qp p) ^ cU)) := by
      obtain ⟨r2, d2, e2⟩ := hyp365
      exact ⟨r2, d2, by rw [pow_add, mul_assoc, hb1', e2]⟩
    obtain ⟨au, hauM, hau⟩ := hcl (κ + 1 + k) (N + (c1 + cU))
    refine ⟨β + au * (b1 / (p : Qp p) ^ cU), add_mem hβM (mul_mem hauM (div_mem hb1M
      (pow_mem (natCast_mem M p) cU))), ?_, ?_⟩
    · have e3 : z - fD p (β + au * (b1 / (p : Qp p) ^ cU)) = (p : BdRPlus p) ^ N2 * aD p s0 +
          u * (w' - fD p (b1 / (p : Qp p) ^ cU)) + (u - fD p au) * fD p (b1 / (p : Qp p) ^ cU) := by
        rw [map_add, map_mul]; linear_combination eE
      rw [e3]
      refine ((IsNearZeroDeRham.near_p_pow_mul_of_ainf s0).mono (N' := N) le_rfl (by omega)).add ?_ |>.add ?_
      · exact IsNearZeroDeRham.mul_u hw1 hcu huV
      · exact (IsNearZeroDeRham.mul_bd hau hbd1).mono (by omega) le_rfl
    · rw [map_add, map_mul]
      have hβbd : Bd (κ + 1 + k) 0 (fD p β) := ⟨rs, ds, by rw [pow_zero, one_mul, eβ]⟩
      have hau' : Bd (κ + 1 + k) cu' (fD p au) := by
        have := hcu'.sub ((Bd.of_Nr hau).mono le_rfl (Nat.zero_le cu'))
        simpa using this
      exact (hβbd.mono le_rfl (Nat.zero_le _)).add (hau'.mul hbd1)

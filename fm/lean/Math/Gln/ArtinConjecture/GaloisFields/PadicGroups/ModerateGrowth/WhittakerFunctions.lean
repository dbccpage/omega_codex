import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.CocharacterBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
noncomputable section
namespace ArtinGaloisProofs.WhittakerGrowthBound
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

theorem unitriangular_conj_cocharacter {u : GL (Fin n) (Fv F v)} (hu : UniT u) (w : Fin n → ℤ) :
    UniT (tμ n v w * u * (tμ n v w)⁻¹) := fun i j h => by
  rw [t_conj, Cj, of_apply, hu i j h]
  by_cases e : i = j
  · subst e; simp
  · simp [one_apply_ne e]

theorem psi_conj (ψ : AddChar (Fv F v) Circle) {j0 : ℤ}
    (hj : ∀ b ∈ RankTwoModularityLifting.LocalBallsConductor.B v j0, RankTwoModularityLifting.LocalBallsConductor.c ψ b = 1) (c : ℕ) {M : ℕ} (hM : (c : ℤ) - M ≤ j0)
    {u : GL (Fin n) (Fv F v)} (hu : u ∈ PrincipalCongruenceSubgroupGL v (Fin n) M) :
    (ψ (supA (tμ n v (fun x => (c : ℤ) * (x.val : ℤ)) * u *
      (tμ n v (fun x => (c : ℤ) * (x.val : ℤ)))⁻¹).val) : ℂ) = 1 := by
  apply hj
  unfold supA
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
  split_ifs with h
  · have hij : (i : ℕ) + 1 = j := Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 h)
    have ne : i ≠ j := fun e => by rw [e] at hij; omega
    have hu1 : ‖u.val i j‖ ≤ qv v ^ (-(M : ℤ)) := by
      have := hu.1 i j
      rw [Matrix.sub_apply, one_apply_ne ne, sub_zero] at this
      rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    rw [RankTwoModularityLifting.LocalBallsConductor.mem_B, norm_tμ_conj]
    show qv v ^ ((c : ℤ) * ((j : ℕ) : ℤ) - (c : ℤ) * ((i : ℕ) : ℤ)) * ‖u.val i j‖ ≤ _
    have e : (c : ℤ) * ((j : ℕ) : ℤ) - (c : ℤ) * ((i : ℕ) : ℤ) = c := by rw [← hij]; push_cast; ring
    rw [e]
    calc qv v ^ (c : ℤ) * ‖u.val i j‖ ≤ qv v ^ (c : ℤ) * qv v ^ (-(M : ℤ)) :=
          mul_le_mul_of_nonneg_left hu1 (zpow_pos (residueCard_pos₃ v) _).le
      _ = qv v ^ ((c : ℤ) - M) := by rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← sub_eq_add_neg]
      _ ≤ qv v ^ j0 := zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le hM
  · exact zero_mem _

theorem almost_anti {μ : Fin n → ℤ} {c : ℤ} (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) :
    Antitone (fun x : Fin n => μ x - c * (x.val : ℤ)) := by
  suffices H : ∀ d : ℕ, ∀ x y : Fin n, y.val = x.val + d → μ y - c * (y.val : ℤ) ≤ μ x - c * (x.val : ℤ) from
    fun x y hxy => H (y.val - x.val) x y (by have := Fin.le_def.1 hxy; omega)
  intro d
  induction d with
  | zero => intro x y e; have : x = y := Fin.ext (by omega); subst this; exact le_rfl
  | succ d ih =>
    intro x y e
    have hy1 : y.val - 1 < n := by omega
    have h3 := ih x ⟨y.val - 1, hy1⟩ (by simp only; omega)
    have h2 := h ⟨y.val - 1, hy1⟩ y (by simp only; omega)
    have ey : ((y.val - 1 : ℕ) : ℤ) = (y.val : ℤ) - 1 := by omega
    simp only at h3
    rw [ey] at h3
    linarith

theorem norm_diag_unitriangular_mul {u : GL (Fin n) (Fv F v)} (hu : UniT u) (μ : Fin n → ℤ) (i : Fin n) :
    ‖(u * tμ n v μ).val i i‖ = ‖(tμ n v μ).val i i‖ := by
  have e : (tμ n v μ).val = diagonal fun i => (unif v ^ μ i).val := rfl
  rw [Units.val_mul, e, mul_diagonal, hu i i le_rfl, one_apply_eq, one_mul, diagonal_apply_eq]

theorem norm_diag_unitriangular_mul_inv {u : GL (Fin n) (Fv F v)} (hu : UniT u) (μ : Fin n → ℤ) (i : Fin n) :
    ‖((u * tμ n v μ)⁻¹).val i i‖ = ‖((tμ n v μ)⁻¹).val i i‖ := by
  rw [_root_.mul_inv_rev, tμ_inv', Units.val_mul]
  have e : (tμ n v (-μ)).val = diagonal fun i => (unif v ^ (-μ) i).val := rfl
  rw [e, diagonal_mul, hu.inv i i le_rfl, one_apply_eq, mul_one, diagonal_apply_eq]

theorem whittaker_moderate_growth_GL {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin n) (Fv F v)) V) (hs : Smooth σ) (ha : Admis σ) (hn : 0 < n)
    (ψ : AddChar (Fv F v) Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (Λ : V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u, UniT u → ∀ ξ, Λ (σ u ξ) = (ψ (supA u.val) : ℂ) * Λ ξ) (a : V) :
    ∃ (C : ℝ) (N : ℕ), ∀ (g : GL (Fin n) (Fv F v)) (R : ℝ), (∀ i j, ‖g.val i j‖ ≤ R) →
      (∀ i j, ‖(g⁻¹).val i j‖ ≤ R) → ‖Λ (σ g a)‖ ≤ C * R ^ N := by
  obtain ⟨m0, hm0, ha0⟩ := (glD v (Fin n)).exists_mem_fixedVectors_congruence hs a
  obtain ⟨x₀, hx₀⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra h; push Not at h; exact h1 (AddChar.ext ψ 1 fun x => by rw [h x, AddChar.one_apply])
  have hx₀' : (ψ x₀ : ℂ) ≠ 1 := fun h => hx₀ (Circle.ext (by simpa using h))
  obtain ⟨c, hcs⟩ := suppGL (n := n) x₀ hm0
  obtain ⟨j0, hj0⟩ := RankTwoModularityLifting.LocalBallsConductor.triv_ball hc
  have hM : 0 < m0 + c + j0.natAbs := by omega
  have hMc : (c : ℤ) - ((m0 + c + j0.natAbs : ℕ) : ℤ) ≤ j0 := by omega
  set M := m0 + c + j0.natAbs with hMd
  set s : Fin n → ℤ := fun x => (c : ℤ) * (x.val : ℤ) with hsd
  set L := Λ ∘ₗ σ (tμ n v s) with hLd
  have hL : ∀ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) M, UniT u → ∀ ξ, L (σ u ξ) = L ξ := fun u hu hU ξ => by
    simp only [hLd, LinearMap.comp_apply]
    have e : σ (tμ n v s) (σ u ξ) = σ (tμ n v s * u * (tμ n v s)⁻¹) (σ (tμ n v s) ξ) := by
      simp only [map_mul, Module.End.mul_apply, pi_inv]
    rw [e, hΛ _ (unitriangular_conj_cocharacter hU s), psi_conj ψ hj0 c hMc hu, one_mul]
  have haM : a ∈ fx σ (PrincipalCongruenceSubgroupGL v (Fin n) M) := (glD v (Fin n)).fixedVectors_congruence_mono (by omega) ha0
  set FA := (fun k => σ k a) '' (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) with hFA
  have fA : FA.Finite := orb_fin hs (glD v (Fin n)).K_cpt a
  have hcb : ∀ p : FA, ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ ν, Antitone ν →
      ‖L (σ (tμ n v ν) p.1)‖ ≤ C * M ^ hh hn ν := fun p => by
    obtain ⟨k, hk, ek⟩ := p.2
    have hx : p.1 ∈ fx σ (PrincipalCongruenceSubgroupGL v (Fin n) M) := by
      rw [← ek]; exact (glD v (Fin n)).compact_apply_mem_fixed (show k ∈ (glD v (Fin n)).K from hk) haM
    exact core σ hs ha hn hM L hL p.1 hx
  have := fA.to_subtype
  have : Fintype FA := Fintype.ofFinite _
  choose C Mb C0 M1 hCM using hcb
  set C' := ∑ p, C p with hC'd
  set M' := 1 + ∑ p, Mb p with hM'd
  have C'0 : 0 ≤ C' := Finset.sum_nonneg fun p _ => C0 p
  have hC' : ∀ p, C p ≤ C' := fun p => Finset.single_le_sum (fun q _ => C0 q) (Finset.mem_univ p)
  have hMs : 0 ≤ ∑ p, Mb p := Finset.sum_nonneg fun p _ => zero_le_one.trans (M1 p)
  have hM' : ∀ p, Mb p ≤ M' := fun p => by
    have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => zero_le_one.trans (M1 q)) (Finset.mem_univ p)
    linarith
  have M'1 : 1 ≤ M' := by linarith
  set Q : ℝ := qv v ^ (c * (n - 1)) with hQd
  have Q1 : 1 ≤ Q := one_le_pow₀ (one_lt_residueCard₇ v).le
  set N := ⌈Real.logb (qv v) M'⌉₊ + ⌈Real.logb (qv v) (M' ^ 3)⌉₊ with hNd
  refine ⟨C' * Q ^ N, N, fun g R hg hg' => ?_⟩
  have R0 : 0 ≤ R := le_trans (norm_nonneg _) (hg ⟨0, hn⟩ ⟨0, hn⟩)
  obtain ⟨u, μ, k, hk, hu, eg⟩ := iwasawa_GL g
  have hbF : σ k a ∈ FA := ⟨k, hk, rfl⟩
  have hb0 : σ k a ∈ fx σ (PrincipalCongruenceSubgroupGL v (Fin n) m0) :=
    (glD v (Fin n)).compact_apply_mem_fixed (show k ∈ (glD v (Fin n)).K from hk) ha0
  have e1 : Λ (σ g a) = (ψ (supA u.val) : ℂ) * Λ (σ (tμ n v μ) (σ k a)) := by
    rw [eg, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hΛ u hu]
  have e2 : ‖Λ (σ g a)‖ = ‖Λ (σ (tμ n v μ) (σ k a))‖ := by rw [e1, norm_mul, Circle.norm_coe, one_mul]
  rw [e2]
  have hrhsNonneg : 0 ≤ C' * Q ^ N * R ^ N :=
    mul_nonneg (mul_nonneg C'0 (pow_nonneg (zero_le_one.trans Q1) _)) (pow_nonneg R0 _)
  by_cases hW : Λ (σ (tμ n v μ) (σ k a)) = 0
  · rw [hW, norm_zero]; exact hrhsNonneg
  have hsupp := hcs (fun x => (ψ x : ℂ)) (fun h => Λ (σ h (σ k a))) hx₀'
    (fun u' h hu' => by simp only [map_mul, Module.End.mul_apply]; exact hΛ u' hu' _)
    (fun h j hj => by simp only [map_mul, Module.End.mul_apply]; rw [hb0 j hj]) μ hW
  have hanti : Antitone (fun x : Fin n => μ x - (c : ℤ) * (x.val : ℤ)) := almost_anti hsupp
  set ν : Fin n → ℤ := fun x => μ x - (c : ℤ) * (x.val : ℤ) with hνd
  have eμ : μ = s + ν := funext fun x => by simp only [Pi.add_apply, hsd, hνd]; ring
  have e3 : Λ (σ (tμ n v μ) (σ k a)) = L (σ (tμ n v ν) (σ k a)) := by
    rw [eμ, tμ_add, map_mul, Module.End.mul_apply]; rfl
  have hp := hCM ⟨σ k a, hbF⟩ ν hanti
  have hd1 : ∀ i, ‖(tμ n v μ).val i i‖ ≤ R := fun i => by
    rw [← norm_diag_unitriangular_mul hu μ i]
    have : u * tμ n v μ = 1 * g * k⁻¹ := by rw [eg]; group
    rw [this]; exact ent_le (one_mem _) (inv_mem hk) R0 hg i i
  have hd2 : ∀ i, ‖((tμ n v μ)⁻¹).val i i‖ ≤ R := fun i => by
    rw [← norm_diag_unitriangular_mul_inv hu μ i]
    have : (u * tμ n v μ)⁻¹ = k * g⁻¹ * 1 := by rw [eg]; group
    rw [this]; exact ent_le hk (one_mem _) R0 hg' i i
  have hq1 := nu_le hd1 hd2
  have hν1 : qv v ^ (ν (fst hn)).natAbs ≤ R * Q := by
    have : ν (fst hn) = μ (fst hn) := by simp [hνd, fst]
    rw [this]
    exact (hq1 _).trans (le_mul_of_one_le_right R0 Q1)
  have hν2 : qv v ^ (ν (lastIndexOfPos hn)).natAbs ≤ R * Q := by
    have ec : ((c * (n - 1) : ℕ) : ℤ) = (c : ℤ) * (((lastIndexOfPos hn).val : ℕ) : ℤ) := by simp [lastIndexOfPos]
    have e : (ν (lastIndexOfPos hn)).natAbs ≤ (μ (lastIndexOfPos hn)).natAbs + c * (n - 1) := by
      show (μ (lastIndexOfPos hn) - (c : ℤ) * (((lastIndexOfPos hn).val : ℕ) : ℤ)).natAbs ≤ _
      rw [← ec]; omega
    calc qv v ^ (ν (lastIndexOfPos hn)).natAbs ≤ qv v ^ ((μ (lastIndexOfPos hn)).natAbs + c * (n - 1)) :=
          pow_le_pow_right₀ (one_lt_residueCard₇ v).le e
      _ = qv v ^ (μ (lastIndexOfPos hn)).natAbs * Q := pow_add _ _ _
      _ ≤ R * Q := mul_le_mul_of_nonneg_right (hq1 _) (zero_le_one.trans Q1)
  rw [e3]
  calc ‖L (σ (tμ n v ν) (σ k a))‖ ≤ C ⟨σ k a, hbF⟩ * Mb ⟨σ k a, hbF⟩ ^ hh hn ν := hp
    _ ≤ C' * M' ^ hh hn ν :=
      mul_le_mul (hC' _) (pow_le_pow_left₀ (by linarith [M1 ⟨σ k a, hbF⟩]) (hM' _) _)
        (pow_nonneg (by linarith [M1 ⟨σ k a, hbF⟩]) _) C'0
    _ ≤ C' * (R * Q) ^ N := mul_pow_hh_le hn (one_lt_residueCard₇ v) M'1 C'0 ν hν1 hν2
    _ = C' * Q ^ N * R ^ N := by rw [mul_pow]; ring

end ArtinGaloisProofs.WhittakerGrowthBound

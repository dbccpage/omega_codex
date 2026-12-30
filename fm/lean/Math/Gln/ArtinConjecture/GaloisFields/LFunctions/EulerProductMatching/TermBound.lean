import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.MajorantSeries
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entMatch
open ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section fam
variable {F : Type} [Field F] [NumberField F]

theorem fam_of {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (f : RamanujanSelberg.Form F)
    (hf : ArtinGalois.Aut.Sph f.φ) : ∃ θ : Fam F, OfForm r f θ := by
  obtain ⟨φ, θ, hθ, -⟩ := (hComp a ε r hL F (single f) fun _ => hf).1
  exact ⟨θ (⟨0, Nat.one_pos⟩ : Fin 1), hθ (⟨0, Nat.one_pos⟩ : Fin 1)⟩

theorem gd_fin_of_expLe {φ : Fam F} {θ : ℝ} (h : ArtinGalois.AutomorphicAnalyticInputs.ExpLe θ φ) (v : RamanujanSelberg.Pl F) {Φ : (lf v).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ArtinGaloisProofs.a12_ht.Gd Φ θ (φ.fin v) := by
  obtain ⟨k, d, V, t, hV, hs⟩ := h.1 v
  exact ArtinGaloisProofs.a12_ht.weightBound_sum₂ hs hΦ (fun i => ArtinGaloisProofs.a12_ht.weightBound_zero_of_ess (hV i).1 hΦ) fun i => (hV i).2

theorem q_cpow_neg_pow_succ_div_eq (v : RamanujanSelberg.Pl F) (s : ℂ) (m : ℕ) :
    (((lf v).q : ℂ) ^ (-s)) ^ (m + 1) / ((m : ℂ) + 1) =
      1 / (((m : ℂ) + 1) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m : ℂ) + 1) * s)) := by
  rw [← Complex.cpow_nat_mul]
  have e : ((m + 1 : ℕ) : ℂ) * (-s) = -(((m : ℂ) + 1) * s) := by push_cast; ring
  rw [e, Complex.cpow_neg]
  have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) = (((lf v).q : ℕ) : ℂ) := by
    simp [RamanujanSelberg.q, LocalCorrespondence.LF.q]
  rw [hq, inv_div_left, div_eq_mul_inv, one_mul, mul_comm]

end fam

theorem local_match {x : LocalCorrespondence.LF} {n n' l : ℕ} {V : WD x n} {V' : WD x n'} {U : WD x l} (h : V.IsTensorProductWD V' U)
    {Φ : x.W} {θ1 θ2 : ℝ} (g1 : ArtinGaloisProofs.a12_ht.Gd Φ θ1 V) (g2 : ArtinGaloisProofs.a12_ht.Gd Φ θ2 V') (u1 : V.Unr) (u2 : V'.Unr) (s : ℂ)
    (hy : (x.q : ℝ) ^ ((θ1 + θ2) - s.re) < 1) : ∃ L : ℂ,
    HasSum (fun m : ℕ => ps (V'.ρ Φ).charpoly.roots (m + 1) * ps (V.ρ Φ).charpoly.roots (m + 1) *
      (((x.q : ℂ) ^ (-s)) ^ (m + 1) / ((m : ℂ) + 1))) L ∧ (U.WeilDeligneLFactorInv Φ s)⁻¹ = Complex.exp L := by
  obtain ⟨L, hs, he⟩ := unramified_lFactor_eq_exp (ArtinGaloisProofs.a12_ht.gd_add_of_isTen h g1 g2) (unramified_tensor₃ h u1 u2) s hy
  refine ⟨L, ?_, he⟩
  convert hs using 1
  funext m
  have e1 : ((U.ρ Φ) ^ (m + 1)).trace = U.tr (Φ ^ (m + 1)) := by rw [WD.tr, map_pow]
  have e2 : U.tr (Φ ^ (m + 1)) = V.tr (Φ ^ (m + 1)) * V'.tr (Φ ^ (m + 1)) := by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor h]; rfl
  rw [e1, e2, WD.tr, WD.tr, map_pow, map_pow, trace_pow_eq_powerSum_charpoly_roots g1, trace_pow_eq_powerSum_charpoly_roots g2]
  ring

theorem lf_q_eq_q {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : ((lf v).q : ℝ) = RamanujanSelberg.q v := rfl

theorem term_bound {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (m : ℕ) (A1 A2 : ℂ) {C1 C2 θ : ℝ} (s : ℂ)
    (h1 : ‖A1‖ ≤ C1 * (RamanujanSelberg.q v ^ θ) ^ (m + 1)) (h2 : ‖A2‖ ≤ C2) (hC1 : 0 ≤ C1) :
    ‖A1 * A2 / (((m : ℂ) + 1) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m : ℂ) + 1) * s))‖ ≤
      C1 * C2 * RamanujanSelberg.q v ^ (-((s.re - θ) * ((m : ℝ) + 1))) := by
  have hq : 0 < RamanujanSelberg.q v := ArtinGaloisProofs.e_adj.qpos v
  have hn : ‖((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m : ℂ) + 1) * s)‖ = RamanujanSelberg.q v ^ (((m : ℝ) + 1) * s.re) := by
    rw [norm_cpow_eq_rpow_re_of_pos hq]
    congr 1
    simp [Complex.mul_re]
  have hm : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  have hpos : 0 < RamanujanSelberg.q v ^ (((m : ℝ) + 1) * s.re) := Real.rpow_pos_of_pos hq _
  rw [norm_div, norm_mul, norm_mul, hn, div_le_iff₀ (mul_pos (by linarith) hpos)]
  have e : RamanujanSelberg.q v ^ (-((s.re - θ) * ((m : ℝ) + 1))) * RamanujanSelberg.q v ^ (((m : ℝ) + 1) * s.re) = (RamanujanSelberg.q v ^ θ) ^ (m + 1) := by
    rw [← Real.rpow_add hq, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    push_cast; ring_nf
  have hA2 : 0 ≤ C2 := (norm_nonneg _).trans h2
  calc ‖A1‖ * ‖A2‖ ≤ C1 * (RamanujanSelberg.q v ^ θ) ^ (m + 1) * C2 :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC1 (pow_nonneg (Real.rpow_nonneg hq.le _) _))
    _ = C1 * C2 * (RamanujanSelberg.q v ^ (-((s.re - θ) * ((m : ℝ) + 1))) * RamanujanSelberg.q v ^ (((m : ℝ) + 1) * s.re)) := by rw [e]; ring
    _ ≤ C1 * C2 * RamanujanSelberg.q v ^ (-((s.re - θ) * ((m : ℝ) + 1))) * (‖((m : ℂ) + 1)‖ * RamanujanSelberg.q v ^ (((m : ℝ) + 1) * s.re)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos.le hm) ?_
        exact mul_nonneg (mul_nonneg hC1 hA2) (Real.rpow_nonneg hq.le _)

end ArtinGaloisProofs.entMatch

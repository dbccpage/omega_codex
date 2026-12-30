import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.KummerElements

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.GaussFieldAbelConverse
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def sz_l (p : ℕ) {h : ℕ} (l : Fin h → ℕ) (n1 : ℕ) (i : Fin h) (n : ℕ) (i' : Fin h) : ℕ :=
  p ^ (n - n1) * l i' + if i' = i then 1 else 0

theorem sz_fin {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    (hε : isCompatibleRootsOfUnity p ε) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) {h : ℕ} (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (hP : ∀ i, Hom S.FF (P i)) (μ : ℕ) (hμ : 0 < μ)
    (k : Fin S.g) (i : Fin h) (l : Fin h → ℕ) (n1 : ℕ) (γ : CC)
    (H : ∀ᶠ n : ℕ in atTop, ∃ a : CC, a ≠ 0 ∧ a ^ p ^ n ∈ S.FF ∧
      (∀ σ : isometricAutFixing S.FF, σ.1 a = ε n ^ (PadicInt.toZModPow n
        (∑ i', ((μ * sz_l p l n1 i n i' : ℕ) : ℤ_[p]) * P i' σ)).val * a) ∧
      D k (a ^ p ^ n) = (p : CC) ^ n * γ * a ^ p ^ n) : eta S ε D (P i) k = 0 := by
  set A : ℝ := (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) + ‖γ‖ with hA
  set y : CC := (μ : CC) * ∑ i', (l i' : CC) * eta S ε D (P i') k with hy
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hb : ∀ᶠ n : ℕ in atTop, ‖(μ : CC) * eta S ε D (P i) k‖ ≤ (A + ‖y‖ * (p : ℝ) ^ n1) * ((p : ℝ)⁻¹) ^ n := by
    filter_upwards [H, eventually_ge_atTop n1] with n hn hn1
    obtain ⟨a, ha, haF, hσ, hd⟩ := hn
    obtain ⟨hQ, hη⟩ := sz_eta_sum hEta S hε hD P hP (fun i' => ((μ * sz_l p l n1 i n i' : ℕ) : ℤ_[p])) Finset.univ
    have h1 := norm_eta_le_of_kummer_element hEta S hε hD _ hQ n a γ k ha haF hσ hd
    rw [hη k] at h1
    have e : ∑ i', S.zp ((μ * sz_l p l n1 i n i' : ℕ) : ℤ_[p]) * eta S ε D (P i') k =
        (p : CC) ^ (n - n1) * y + (μ : CC) * eta S ε D (P i) k := by
      simp only [map_natCast, sz_l, hy, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, ite_mul, mul_one,
        mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul, map_add, map_pow, apply_ite S.zp,
        map_one, map_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h1
    have e2 : ‖(p : CC) ^ (n - n1) * y‖ = ‖y‖ * (p : ℝ) ^ n1 * ((p : ℝ)⁻¹) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
      rw [norm_mul, norm_pow, S.norm_p, Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]
      field_simp
    have e3 : (μ : CC) * eta S ε D (P i) k =
        ((p : CC) ^ (n - n1) * y + (μ : CC) * eta S ε D (P i) k) - (p : CC) ^ (n - n1) * y := by ring
    rw [e3, add_mul, ← e2]
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  have ht : Tendsto (fun n : ℕ => (A + ‖y‖ * (p : ℝ) ^ n1) * ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hp0.le) (inv_lt_one_of_one_lt₀ hp1)).const_mul
      (A + ‖y‖ * (p : ℝ) ^ n1)
    rwa [mul_zero] at this
  have h0 := norm_le_zero_iff.1 (ge_of_tendsto ht hb)
  exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hμ.ne')

def sz_chr {CC : Type} [Field CC] {h : ℕ} (n : ℕ) (e : CC) (he : e ^ p ^ n = 1) (l : Fin h → ℕ) :
    AddChar (Fin h → ℤ_[p]) CC where
  toFun a := e ^ (PadicInt.toZModPow n (∑ i, (l i : ℤ_[p]) * a i)).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    haveI : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
    exact KummerKrasner.pow_zmod_val_add he _ _

theorem sz_chr_apply {CC : Type} [Field CC] {h : ℕ} (n : ℕ) (e : CC) (he : e ^ p ^ n = 1) (l : Fin h → ℕ)
    (a : Fin h → ℤ_[p]) : sz_chr n e he l a = e ^ (PadicInt.toZModPow n (∑ i, (l i : ℤ_[p]) * a i)).val := rfl

theorem sz_chr_single {CC : Type} [Field CC] {h : ℕ} (n : ℕ) (e : CC) (he : e ^ p ^ n = 1) (l : Fin h → ℕ)
    (i : Fin h) : sz_chr n e he l (Pi.single i 1) = e ^ l i := by
  rw [sz_chr_apply, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, map_natCast, ZMod.val_natCast]
  exact (pow_eq_pow_mod _ he).symm

theorem sz_chr_pow {CC : Type} [Field CC] {h : ℕ} (n : ℕ) (e : CC) (he : e ^ p ^ n = 1) (l : Fin h → ℕ) (μ : ℕ)
    (a : Fin h → ℤ_[p]) : sz_chr n e he l a ^ μ =
      e ^ (PadicInt.toZModPow n (∑ i, ((μ * l i : ℕ) : ℤ_[p]) * a i)).val := by
  have h1 := AddChar.map_nsmul_eq_pow (sz_chr n e he l) μ a
  rw [← h1, sz_chr_apply]
  congr 4
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  ring

end
end AbsoluteGrothendieck.TransportRankOne.S0

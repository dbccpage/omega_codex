import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning

set_option autoImplicit false

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P Filter Topology

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem small_dvd {k : ℕ} {x : BdRPlus p}
    (h : ∃ m, ∀ N, ∃ r d, (p : BdRPlus p) ^ m * x = (p : BdRPlus p) ^ N * aD p r + xiBdRPlus p ^ k * d) :
    ∀ i, i ≤ k → xiBdRPlus p ^ i ∣ x := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨z, rfl⟩ := ih (Nat.le_of_succ_le hi)
    rw [pow_succ]
    refine mul_dvd_mul_left _ ((thetaBdR_eq_zero_iff_xi_dvd z).1 ?_)
    obtain ⟨m, hm⟩ := h
    have key : ∀ N, ‖(p : ℂ_[p])‖ ^ m * ‖thD p z‖ ≤ ‖(p : ℂ_[p])‖ ^ N := fun N => by
      obtain ⟨r, d, e⟩ := hm N
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      have h1 : xiBdRPlus p ^ i ∣ aD p r := ((isUnit_p_bdRPlus (p := p)).pow N).dvd_mul_left.1
        ⟨(p : BdRPlus p) ^ m * z - xiBdRPlus p * xiBdRPlus p ^ j * d, by linear_combination -e⟩
      obtain ⟨r', rfl⟩ := PeriodModulesAndTowers.PeriodRingRegularity.xi_pow_dvd_of_dvd_image i r h1
      have e' : (p : BdRPlus p) ^ m * z = (p : BdRPlus p) ^ N * aD p r' + xiBdRPlus p * (xiBdRPlus p ^ j * d) := by
        refine mul_left_cancel₀ (pow_ne_zero i xB_ne_zero) ?_
        rw [map_mul, map_pow] at e
        linear_combination e
      have e2 := congrArg (fun y => ‖thD p y‖) e'
      simp only [map_add, map_mul, map_pow, map_natCast, thetaBdR_ainfToBdRPlus, θ_xi, ZeroMemClass.coe_zero, zero_mul, add_zero, norm_mul, norm_pow] at e2
      refine le_of_eq_of_le e2 ?_
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg (p : ℂ_[p])) N) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r').2)
    have h0 : ‖(p : ℂ_[p])‖ ^ m * ‖thD p z‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p)))
        (Eventually.of_forall key)
    have hp : (0 : ℝ) < ‖(p : ℂ_[p])‖ ^ m := pow_pos (norm_pos_iff.2 p_ne_zero) m
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h0 hp) (norm_nonneg _))

theorem incl_eq {j : Acris p →+* BdRPlus p} (h : IsCrisIncl j) (z : Acris p) : j z = PeriodModulesAndTowers.PeriodRingRegularity.lam p z := by
  refine sub_eq_zero.1 (haus_dvd (xiBdRPlus p) fun k => ?_)
  refine small_dvd ?_ k le_rfl
  obtain ⟨m, hm⟩ := h.2 k
  refine ⟨m + k, fun N => ?_⟩
  obtain ⟨y, w, rfl⟩ := PeriodModulesAndTowers.PeriodRingRegularity.C_dense z N
  obtain ⟨r, hr⟩ := hm w
  obtain ⟨r', d', hr'⟩ := PeriodModulesAndTowers.PeriodRingRegularity.lam_bdd k w
  have hk : (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) ^ k = Ideal.span {xiBdRPlus p ^ k} := by
    rw [kerP_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]; rfl
  rw [hk, Ideal.mem_span_singleton] at hr
  obtain ⟨d, hd⟩ := hr
  have hy : j (cc p y) = PeriodModulesAndTowers.PeriodRingRegularity.lam p (cc p y) := (h.1 y).trans (PeriodModulesAndTowers.PeriodRingRegularity.lam_cc y).symm
  refine ⟨(p : Ainf p) ^ k * r - (p : Ainf p) ^ m * r',
    (p : BdRPlus p) ^ N * ((p : BdRPlus p) ^ k * d - (p : BdRPlus p) ^ m * d'), ?_⟩
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, hy] at hd hr' ⊢
  change _ - aD p r = _ at hd
  linear_combination (p : BdRPlus p) ^ (N + k) * hd - (p : BdRPlus p) ^ (N + m) * hr'

theorem exists_injective_Bcris_to_BdR : ∃ J : Bcris p →ₐ[ℤ_[p]] BdR p, Function.Injective J ∧
    (∀ g x, J (σB g x) = σD g (J x)) ∧ ∀ a, J (algebraMap (Acris p) (Bcris p) a) = dD p (PeriodModulesAndTowers.PeriodRingRegularity.lam p a) := by
  obtain ⟨κ, hi, hs, hb⟩ := PeriodModulesAndTowers.PeriodRingRegularity.ex_κM (p := p)
  refine ⟨κ.comp (βT ℤ_[p]), hi.comp PeriodModulesAndTowers.PeriodRingRegularity.βT_inj, fun g x => ?_, fun a => ?_⟩
  · change κ (βT ℤ_[p] (σB g x)) = σD g (κ (βT ℤ_[p] x))
    rw [βT_σ]; exact hs g _
  · change κ (βT ℤ_[p] (cB a)) = _
    rw [βT_c]; exact hb _

def BcrisToBdR : Bcris p →ₐ[ℤ_[p]] BdR p := (exists_injective_Bcris_to_BdR (p := p)).choose

theorem JB_injective₂ : Function.Injective (BcrisToBdR (p := p)) := (exists_injective_Bcris_to_BdR (p := p)).choose_spec.1
theorem JB_equivariant (g : Γ p) (x : Bcris p) : BcrisToBdR (σB g x) = σD g (BcrisToBdR x) := (exists_injective_Bcris_to_BdR (p := p)).choose_spec.2.1 g x
theorem JB_algebraMap₂ (a : Acris p) : BcrisToBdR (algebraMap (Acris p) (Bcris p) a) = dD p (PeriodModulesAndTowers.PeriodRingRegularity.lam p a) :=
  (exists_injective_Bcris_to_BdR (p := p)).choose_spec.2.2 a

def BeM (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] (Bcris p) :=
  LinearMap.ker ((φB (p := p)).toLinearMap - LinearMap.id)

theorem mem_BeM_iff_frobenius_fixed {b : Bcris p} : b ∈ BeM p ↔ φB b = b := by
  simp [BeM, LinearMap.mem_ker, sub_eq_zero]

theorem exists_BcrisToBdR_eq_of_mem_Be {x : BdR p} (h : x ∈ BcrisFrobeniusInvariants p) : ∃ b ∈ BeM p, BcrisToBdR b = x := by
  obtain ⟨j, J, b, hj, hJ, hb, rfl⟩ := h
  refine ⟨b, mem_BeM_iff_frobenius_fixed.2 hb, ?_⟩
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (BcrisToBdR (p := p)).toRingHom) (k := J)
    (RingHom.ext fun a => ?_)) b
  change BcrisToBdR (algebraMap (Acris p) (Bcris p) a) = J (algebraMap (Acris p) (Bcris p) a)
  rw [JB_algebraMap₂, hJ, incl_eq hj]

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion

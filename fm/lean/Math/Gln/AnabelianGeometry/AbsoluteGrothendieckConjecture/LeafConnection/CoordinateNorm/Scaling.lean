import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.GroupRingDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.SubstitutionDerivative

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} (Q : DiscCoordinates β)

omit [IsUltrametricDist CC] in
theorem nu_rho_pos (hG : Gen β r) (i : Fin (m + 1)) : 0 < Q.ρ i (r i) := (Q.ρ_pos i (r i) (hG i)).1

theorem nu_nonneg (f : PS m CC) : 0 ≤ Q.nu r f := polyradiusGaussNorm_nonneg _ _

theorem nu_up (hG : Gen β r) {f : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe β r f K) : Q.nu r f ≤ K :=
  nu_gauss_le (fun i => (nu_rho_pos Q hG i).le) (Q.up r hG f K hK hf)

omit [IsUltrametricDist CC] in
theorem nu_restr (hG : Gen β r) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    IsRestricted (fun i => Q.ρ i (r i)) (sb Q.l f) := by
  obtain ⟨K, hK⟩ := hf
  exact (Q.up r hG f _ (le_max_right K 0) (HLe_mono hK (le_max_left K 0))).1

theorem nu_down (hG : Gen β r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ HolomorphicFunctions β r, HLe β r f (C * Q.nu r f) := by
  obtain ⟨C, hC⟩ := Q.down r hG
  refine ⟨|C|, abs_nonneg C, fun f hf => ?_⟩
  obtain ⟨f', e, hf'⟩ := hC _ _ (nu_Le_gauss (nu_restr Q hG hf))
  rw [coordSubst_injective Q.l_zero Q.l_one e] at hf'
  exact HLe_mono hf' (mul_le_mul_of_nonneg_right (le_abs_self C) (nu_nonneg Q f))

theorem nu_mul (hG : Gen β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) :
    Q.nu r (f * g) = Q.nu r f * Q.nu r g := by
  rw [DiscCoordinates.nu, coordSubst_mul Q.l_zero]
  exact polyradiusGaussNorm_mul (nu_rho_pos Q hG) (nu_restr Q hG hf) (nu_restr Q hG hg)

theorem nu_add (hG : Gen β r) {f g : PS m CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) :
    Q.nu r (f + g) ≤ max (Q.nu r f) (Q.nu r g) := by
  rw [DiscCoordinates.nu, coordSubst_add Q.l_zero]
  have hρ := fun i => (nu_rho_pos Q hG i).le
  exact nu_gauss_le hρ (gaussLe_add hρ (nu_Le_gauss (nu_restr Q hG hf)) (nu_Le_gauss (nu_restr Q hG hg)))

theorem mul_mem_Hl (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) :
    ∀ f ∈ HolomorphicFunctions β r, ∀ g ∈ HolomorphicFunctions β r, f * g ∈ HolomorphicFunctions β r :=
  fun _ ⟨_, hf⟩ _ ⟨_, hg⟩ => ⟨_, HLe_mul hr hβ hf hg⟩

theorem isMultiplicativeSpectralNorm_nu_sublattice (hL : Lin io β) (hG : Gen β r) {h' : ℕ} {β' : Fin (m + 1) → (Fin h' → ℤ_[p]) → CC}
    (hb : ∀ i x, ∃ a, β' i x = β i a) : IsMultiplicativeSpectralNorm β' r (Q.nu r) := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hm : ∀ f ∈ CharacterSumFunctions β' Set.univ r, f ∈ HolomorphicFunctions β r := fun f ⟨K, hK⟩ => ⟨K, HLe_of_DLe_sublattice hr hb hK⟩
  obtain ⟨C, hC0, hC⟩ := nu_down Q hG
  exact ⟨fun f hf => ⟨nu_nonneg Q f, fun g hg => ⟨nu_mul Q hG (hm f hf) (hm g hg), nu_add Q hG (hm f hf) (hm g hg)⟩⟩,
    fun f K hK hf => nu_up Q hG hK (HLe_of_DLe_sublattice hr hb hf),
    C, fun f hf => DLe_of_HLe_sublattice hL.1 (fun i => (hL.2 i).2) hG hb hf (mul_nonneg hC0 (nu_nonneg Q f)) (hC f (hm f hf))⟩

theorem nu_eq_gauss (hL : Lin io β) (hG : Gen β r) (f : PS m CC) (hf : IsRestricted r f) :
    Q.nu r f = polyradiusGaussNorm r f :=
  multiplicativeSpectralNorm_eq_gaussNorm hL.1 (fun i => (hL.2 i).2) hG (isMultiplicativeSpectralNorm_nu_sublattice Q hL hG fun _ x => ⟨x, rfl⟩) f hf

omit [IsUltrametricDist CC] in
theorem coordSubst_scale_one (f : PS m CC) : sb Q.l (sc p 1 f) = sb Q.pp (sb Q.l f) := by
  have e : sc p 1 f = rescale (fun _ => (p : CC)) f := by
    ext I
    rw [coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _), sc, pow_one]
    rfl
  rw [coordSubst_comp Q.l_zero fun i => (Q.discMulBySeriesIntegral i).1, e, rescale_eq_subst, coordSubst_eq_subst, coordSubst_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (nu_hasSubst Q.l_zero)]
  congr 1
  funext i
  rw [nuZ, Q.discMulBySeriesLog, inVariable_mul₂, inVariable_C, Pi.smul_apply', smul_eq_C_mul, ← coordSubst_eq_subst, coordSubst_mul Q.l_zero, coordSubst_C,
    coordSubst_X Q.l_zero]

theorem nu_sc (hL : Lin io β) (hG : Gen β r) (k : ℕ) (hG' : Gen β (pr p k r)) :
    ∀ f ∈ HolomorphicFunctions β r, sc p k f ∈ HolomorphicFunctions β (pr p k r) ∧ Q.nu (pr p k r) (sc p k f) = Q.nu r f := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hr' : ∀ i, 0 ≤ pr p k r i := fun i => (hG' i).1.le
  have lin := fun i => (hL.2 i).2
  have hm : ∀ f ∈ HolomorphicFunctions β r, sc p k f ∈ HolomorphicFunctions β (pr p k r) := fun f ⟨K, hK⟩ => ⟨K, HLe_scale hL.1 lin k hr' hK⟩
  have hS := mul_mem_Hl hr (beta_add_of_lin io lin)
  have m1 : ∀ f ∈ HolomorphicFunctions β r, ∀ g ∈ HolomorphicFunctions β r, Q.nu r (f * g) = Q.nu r f * Q.nu r g := fun f hf g hg => nu_mul Q hG hf hg
  have m2 : ∀ f ∈ HolomorphicFunctions β r, ∀ g ∈ HolomorphicFunctions β r, Q.nu (pr p k r) (sc p k (f * g)) =
      Q.nu (pr p k r) (sc p k f) * Q.nu (pr p k r) (sc p k g) := fun f hf g hg => by
    rw [← nu_mul Q hG' (hm f hf) (hm g hg), sc, seriesTwist_mul]
    rfl
  obtain ⟨C, hC0, hC⟩ := nu_down Q hG
  obtain ⟨C', hC0', hC'⟩ := nu_down Q hG'
  refine fun f hf => ⟨hm f hf, le_antisymm ?_ ?_⟩
  · exact nu_cmp _ hS (μ' := fun f => Q.nu (pr p k r) (sc p k f)) (fun f _ => nu_nonneg Q f) m1 m2 (C := C)
      (fun f hf => nu_up Q hG' (mul_nonneg hC0 (nu_nonneg Q f)) (HLe_scale hL.1 lin k hr' (hC f hf))) f hf
  · exact nu_cmp _ hS (μ := fun f => Q.nu (pr p k r) (sc p k f)) (fun f _ => nu_nonneg Q _) m2 m1 (C := C')
      (fun f hf => nu_up Q hG (mul_nonneg hC0' (nu_nonneg Q _))
        (HLe_of_HLe_scale hL.1 lin k hr hG' hf (hC' _ (hm f hf)))) f hf

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm

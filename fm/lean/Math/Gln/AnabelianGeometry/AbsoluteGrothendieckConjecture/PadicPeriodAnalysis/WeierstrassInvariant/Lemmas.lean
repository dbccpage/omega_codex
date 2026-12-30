import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.InvariantStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Assembly

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

include S in
theorem continuous_smul_group_element (σ : G) : Continuous fun y : Cp => σ • y := by
  refine Isometry.continuous (Isometry.of_dist_eq fun y z => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, S.isom]

theorem iota_memC (x : ℤ_[p]) : S.ι x ∈ S.C := by
  refine PadicInt.denseRange_natCast.induction_on x (S.C_closed.preimage S.ι_cont) fun n => ?_
  show S.ι (n : ℤ_[p]) ∈ S.C
  rw [map_natCast]; exact natCast_mem _ n

theorem iota_unit (u : ℤ_[p]ˣ) : ‖S.ι (u : ℤ_[p])‖ = 1 := by
  have h1 := iota_int S (u : ℤ_[p])
  have h2 := iota_int S ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have h3 : ‖S.ι (u : ℤ_[p])‖ * ‖S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (S.ι (u : ℤ_[p])), norm_nonneg (S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))]

theorem smul_iota_padicInt (σ : G) (x : ℤ_[p]) : σ • S.ι x = S.ι x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_smul_group_element S σ).comp S.ι_cont) S.ι_cont) fun n => ?_
  show σ • S.ι (n : ℤ_[p]) = S.ι (n : ℤ_[p])
  rw [map_natCast]
  exact map_natCast (MulSemiringAction.toRingHom G Cp σ) n

theorem zero_lt_rad (i : Fin S.g) : 0 < S.rad i := by
  cases i using Fin.cases with
  | zero => simp only [W4Base.rad, Fin.cons_zero]; exact norm_pos_iff.mpr S.baseElementNeZero
  | succ l => simp only [W4Base.rad, Fin.cons_succ]; exact norm_pos_iff.mpr (S.vr'_ne l)

theorem OP_restr {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) :
    MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1

theorem OP_coeff {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) (I : Fin S.g →₀ ℕ) :
    coeff I f ∈ F := (Subring.mem_inf.1 hf).2 I

theorem mem_OP_of_subfield_le {F₁ F₂ : Subfield Cp} (h : F₁ ≤ F₂) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F₁) :
    f ∈ S.PolydiscTateAlgebra F₂ :=
  Subring.mem_inf.2 ⟨OP_restr S hf, fun I => h (OP_coeff S hf I)⟩

theorem gauss_pos_of_mem_OP₂ {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) (hf0 : f ≠ 0) :
    0 < S.gauss f :=
  polyradiusGaussNorm_pos (zero_lt_rad S) (OP_restr S hf) hf0

theorem gauss_mul_of_mem_OP₂ {F : Subfield Cp} {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) (hg : g ∈ S.PolydiscTateAlgebra F) :
    S.gauss (f * g) = S.gauss f * S.gauss g :=
  polyradiusGaussNorm_mul (zero_lt_rad S) (OP_restr S hf) (OP_restr S hg)

theorem norm_coeff_semilinearActPowerSeries₂ (σ : G) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (S.semilinearActPowerSeries σ f)‖ = ‖coeff I f‖ := by
  show ‖S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f‖ = _
  rw [norm_mul, norm_pow, iota_unit, one_pow, one_mul, S.isom]

theorem gauss_semilinearActPowerSeries₂ (σ : G) (f : S.PS) : S.gauss (S.semilinearActPowerSeries σ f) = S.gauss f := by
  simp only [W4Base.gauss, MvPowerSeries.gaussNorm, norm_coeff_semilinearActPowerSeries₂]

theorem semilinearActPowerSeries_one₂ (f : S.PS) : S.semilinearActPowerSeries 1 f = f := by
  ext I
  show S.ι (S.chi 1 : ℤ_[p]) ^ (I 0) * (1 : G) • coeff I f = coeff I f
  rw [map_one, Units.val_one, map_one, one_pow, one_mul, one_smul]

theorem smul_mem_fix₂ {H : Subgroup G} {σ : G} (hσ : σ ∈ H) {x : Cp} (hx : x ∈ S.fix H) :
    σ • x ∈ S.fix H := by
  intro τ hτ
  have hc : σ⁻¹ * τ * σ ∈ H ⊓ S.De := by
    refine ⟨H.mul_mem (H.mul_mem (H.inv_mem hσ) hτ.1) hσ, fun y hy => ?_⟩
    show (σ⁻¹ * τ * σ) • y = y
    rw [mul_smul, mul_smul, hτ.2 _ (S.F'_stable σ y hy), inv_smul_smul]
  have := hx _ hc
  rw [mul_smul, mul_smul] at this
  calc τ • σ • x = σ • σ⁻¹ • τ • σ • x := by rw [smul_inv_smul]
    _ = σ • x := by rw [this]

theorem iota_mem_fix (H : Subgroup G) (x : ℤ_[p]) : S.ι x ∈ S.fix H :=
  fun σ _ => smul_iota_padicInt S σ x

theorem semilinearActPowerSeries_mem_OP_fix {H : Subgroup G} {σ : G} (hσ : σ ∈ H) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra (S.fix H)) :
    S.semilinearActPowerSeries σ f ∈ S.PolydiscTateAlgebra (S.fix H) := by
  refine Subring.mem_inf.2 ⟨?_, fun I => ?_⟩
  · have h := OP_restr S hf
    show MvPowerSeries.IsRestricted S.rad (S.semilinearActPowerSeries σ f)
    unfold MvPowerSeries.IsRestricted at h ⊢
    simp_rw [norm_coeff_semilinearActPowerSeries₂]
    exact h
  · show S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f ∈ S.fix H
    exact mul_mem (pow_mem (iota_mem_fix S H _) _) (smul_mem_fix₂ S hσ (OP_coeff S hf I))

theorem be_sub_eq_sub (x y : padicRationalSpace p S.h) : S.be (x - y) = S.be x - S.be y := by
  simp only [W4Base.be, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem be_act_eq (σ : G) (a : padicRationalSpace p S.h) :
    S.be (S.act σ a) = S.ι (S.chi σ : ℤ_[p]) * σ • S.be a := by
  simp only [W4Base.be, S.c_equiv, Finset.smul_sum, smul_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.H'_fix σ _ (S.pointCoordMem j), mul_assoc]

theorem be_mem_subfield (a : padicRationalSpace p S.h) : S.be a ∈ S.F' :=
  sum_mem fun j _ => mul_mem (S.C_le_F' (S.c_mem j a)) (S.H'_le_F' (S.pointCoordMem j))

theorem norm_vr_mul_be_lt_expConvergenceRadius {t : padicRationalSpace p S.h} (ht : t ∈ S.T) : ‖S.vr * S.be t‖ < expConvergenceRadius p := by
  refine lt_of_le_of_lt ?_ ht
  have h1 : S.rad 0 * ‖S.lin t 0‖ ≤ S.gnorm t :=
    le_ciSup (f := fun i : Fin S.g => S.rad i * ‖S.lin t i‖) (Set.finite_range _).bddAbove (0 : Fin S.g)
  have h2 : S.rad 0 * ‖S.lin t 0‖ = ‖S.vr * S.be t‖ := by
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero, norm_mul]
  rw [← h2]; exact h1

theorem weierstrassUnitRatio_fix (H : Subgroup G) {φ : MvPowerSeries (Fin 1) Cp}
    (hφ : φ ∈ unitTateOneVar Cp) (hφ0 : φ ≠ 0) (hc : ∀ t, coeff t φ ∈ S.fix H) :
    weierstrassUnitRatio φ ∈ S.fix H := by
  intro τ hτ
  have hχ : S.chi τ = 1 := S.chi_eq_one_of_fixes τ hτ.2
  have htw : twistedSeries (S.ι (S.chi τ : ℤ_[p])) (MulSemiringAction.toRingHom G Cp τ) φ = φ := by
    refine MvPowerSeries.ext fun t => ?_
    rw [coeff_twF, hχ, Units.val_one, map_one, one_pow, one_mul]
    exact hc t τ hτ
  have h := lam_twF (iota_unit S (S.chi τ)) (MulSemiringAction.toRingHom G Cp τ)
    (fun x => S.isom τ x) hφ hφ0
  rw [htw, hχ, Units.val_one, map_one, one_mul] at h
  exact h.symm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R

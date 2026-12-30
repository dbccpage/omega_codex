import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
open scoped Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv opR trR finiteRankTrace₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalRepresentationTraces
section gen
variable {G : Type} [Group G]
theorem isReps_doubleCoset_out (K : Subgroup G) (t : G) (hf : (UnitaryTraceComparison.dc K t).Finite) :
    DefiniteUnitaryGroup.IsReps K t (hf.toFinset.image fun c : G ⧸ K => c.out) := by
  constructor
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u, hu, rfl⟩ := hf.mem_toFinset.1 hc
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (u * t)
    exact ⟨u, hu, k, k.2, e⟩
  · intro u hu v hv
    have hc : ((u * t * v : G) : G ⧸ K) ∈ UnitaryTraceComparison.dc K t :=
      ⟨u, hu, QuotientGroup.eq.2 (by simpa [mul_assoc] using inv_mem hv)⟩
    refine ⟨((u * t * v : G) : G ⧸ K).out, ⟨Finset.mem_image.2 ⟨_, hf.mem_toFinset.2 hc, rfl⟩, ?_⟩, ?_⟩
    · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    · rintro y ⟨h1, h2⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h1
      have : ((c.out : G) : G ⧸ K) = ((u * t * v : G) : G ⧸ K) := QuotientGroup.eq.2 h2
      rw [QuotientGroup.out_eq'] at this
      rw [this]
theorem heckeOperator_eq_sum_reps (ρ : Rp G) (K : Subgroup G) (t : G) (hf : (UnitaryTraceComparison.dc K t).Finite) {J : Finset G} (hJ : DefiniteUnitaryGroup.IsReps K t J)
    {y : ρ.Y} (hy : ∀ k ∈ K, ρ.π k y = y) : UnitaryBaseChange.hk ρ K t y = ∑ x ∈ J, ρ.π x y := by
  rw [UnitaryBaseChange.hk, finsum_mem_eq_finite_toFinset_sum _ hf, ← TameTaylorWilesSystems.HeckeCosetRepresentatives₃.reps_sum ρ.π (isReps_doubleCoset_out K t hf) hJ hy,
    Finset.sum_image fun a _ b _ e => by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]; exact congrArg _ e]
theorem reps_mul {K : Subgroup G} {t a b : G} {J : Finset G} (h : DefiniteUnitaryGroup.IsReps K t J) (ha : a ∈ K) (hb : b ∈ K) :
    DefiniteUnitaryGroup.IsReps K (a * t * b) J := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj
    exact ⟨u * a⁻¹, mul_mem hu (inv_mem ha), b⁻¹ * v, mul_mem (inv_mem hb) hv, by group⟩
  · have := h.2 (u * a) (mul_mem hu ha) (b * v) (mul_mem hb hv)
    have e : u * a * t * (b * v) = u * (a * t * b) * v := by group
    rwa [e] at this
theorem reps_z {K : Subgroup G} {t z : G} {J : Finset G} (h : DefiniteUnitaryGroup.IsReps K t J) (hz : ∀ g, z * g = g * z) :
    DefiniteUnitaryGroup.IsReps K (z * t) (J.map (mulLeftEmbedding z)) := by
  have cz : ∀ u v : G, u * (z * t) * v = z * (u * t * v) := fun u v => by
    rw [← mul_assoc u, ← hz u]; simp [mul_assoc]
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := h.1 x hx
    exact ⟨u, hu, v, hv, (cz u v).symm⟩
  · obtain ⟨y, ⟨h1, h2⟩, h3⟩ := h.2 u hu v hv
    refine ⟨z * y, ⟨Finset.mem_map.2 ⟨y, h1, rfl⟩, ?_⟩, ?_⟩
    · rw [cz]; simpa [mul_assoc] using h2
    · rintro y' ⟨a1, a2⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 a1
      rw [cz] at a2
      rw [mulLeftEmbedding_apply, h3 x ⟨hx, by simpa [mul_assoc] using a2⟩]
theorem reps_one {K : Subgroup G} {z : G} (hz : ∀ g, z * g = g * z) : DefiniteUnitaryGroup.IsReps K z {z} := by
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by simpa using hj⟩, fun u hu v hv => ?_⟩
  refine ⟨z, ⟨by simp, ?_⟩, fun y hy => by simpa using hy.1⟩
  have : z⁻¹ * (u * z * v) = u * v := by rw [← hz u]; simp [mul_assoc]
  rw [this]; exact mul_mem hu hv
end gen
section esym
theorem esymm_inv {N k : ℕ} (hk : k ≤ N) (α : Fin N → ℂ) (h0 : ∀ i, α i ≠ 0) :
    ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)).esymm k = (AutomorphicRepresentationsGL.ms α).esymm (N - k) * ((AutomorphicRepresentationsGL.ms α).esymm N)⁻¹ := by
  have e : (AutomorphicRepresentationsGL.ms α).map (·⁻¹) = AutomorphicRepresentationsGL.ms fun i => (α i)⁻¹ := by simp [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp_def]
  rw [e, AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, Finset.esymm_map_val, Finset.esymm_map_val]
  have c : (Finset.univ : Finset (Fin N)).card = N := by simp
  have p := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [c] at p
  rw [p]
  rw [Finset.sum_singleton, Finset.sum_mul]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) (fun S hS => ?_) (fun S hS => ?_) (fun S _ => by simp)
    (fun S _ => by simp) (fun S hS => ?_)
  · have := (Finset.mem_powersetCard.1 hS).2
    refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl]; simp [this]
  · have := (Finset.mem_powersetCard.1 hS).2
    refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl]; simp [this]; omega
  · rw [← Finset.prod_mul_prod_compl S α, Finset.prod_inv_distrib]
    have a0 : ∏ i ∈ S, α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
    have a1 : ∏ i ∈ Sᶜ, α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
    field_simp
end esym
section hecke
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {w : Pl E}
theorem heckeElement_eq_diagonalPowerOnSet (k : ℕ) : tk w N k = TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N k) := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  simp [TameTaylorWilesSystems.firstS]
theorem delta {k : ℕ} (hk : k ≤ N) : ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N k)) : ℝ) : ℂ) =
    (SymplecticTransfer.qv w : ℂ) ^ (((k * (N - k) : ℕ) : ℂ) / 2) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ w
  have e1 : SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N k)) = SymplecticTransfer.qv w ^ (((k * (N - k) : ℕ) : ℝ) / 2) := by
    rw [SymplecticTransfer.δnh, ← Real.rpow_sum_of_pos q0]
    congr 1
    have s := UnitarySimilitudeShimura.HeckePolynomialTransfer.sum_lastIndices_mul_two (N := N) hk
    have : ∑ i : Fin N, -(((N : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) * ((LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N k) i : ℤ) : ℝ) =
        ∑ i ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N k, (((i : ℕ) : ℝ) - ((N : ℝ) - 1) / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N k), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := Finset.filter _ _) fun i hi => by
        simp [LocalHarmonicAnalysis.Sph.ind, (Finset.mem_filter.1 hi).2], add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [LocalHarmonicAnalysis.Sph.ind, hi]
    rw [this, Finset.sum_sub_distrib, Finset.sum_const, UnitarySimilitudeShimura.HeckePolynomialTransfer.card_Lj hk, nsmul_eq_mul]
    rw [Nat.cast_mul, Nat.cast_sub hk]
    linarith
  rw [e1, Complex.ofReal_cpow q0.le]
  push_cast
  rfl
theorem unif_isUniformiser : TameTaylorWilesSystems.Unif (SymplecticTransfer.unif w) := HilbertGaloisRepresentation.IsRamificationPair.valuation_uniformizer_eq_exp_neg_one
theorem finite_doubleCoset_maximalCompact (t : GLv (Fin N) w) : (UnitaryTraceComparison.dc (Kw w N) t).Finite := UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact t
theorem hk_tk_eq_ev_sat_smul {ρ : Rp (GLv (Fin N) w)} (hg : ρ.Good) (hs : ρ.Sph) {k : ℕ} (hk : k ≤ N) {y : ρ.Y}
    (hy : ∀ u ∈ Kw w N, ρ.π u y = y) : UnitaryBaseChange.hk ρ (Kw w N) (tk w N k) y = ev w N k (AutomorphicTensorProduct.sat ρ) • y := by
  have hfin : Finite (TameTaylorWilesSystems.Kx w N ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w N) (TameTaylorWilesSystems.Kx w N) (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N k))) :=
    (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx E w N _ _ _).1
  obtain ⟨J, h0, e0⟩ := TameTaylorWilesSystems.ParahoricBlocks.heckeOperator_eq_sum_representatives₃ (g := TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N k))
    (t := TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N k)) hfin (TameTaylorWilesSystems.Kx w N).one_mem (TameTaylorWilesSystems.Kx w N).one_mem (by simp)
  rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at h0
  have hI : y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.Kx w N) 1 := by
    simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hu
    simp [hy u hu]
  rw [heckeElement_eq_diagonalPowerOnSet, heckeOperator_eq_sum_reps ρ _ _ (finite_doubleCoset_maximalCompact _) h0 hy, ← e0, TameTaylorWilesSystems.spherical_hecke_eq_esymm_satake hg hs unif_isUniformiser hk hI, ev, delta hk]
theorem z_cen (g : GLv (Fin N) w) : tk w N N * g = g * tk w N N := by
  have e : (tk w N N).val = (SymplecticTransfer.unif w).val • (1 : Matrix (Fin N) (Fin N) (Fv E w)) := by
    rw [Matrix.smul_one_eq_diagonal]
    show Matrix.diagonal _ = _
    congr 1
    funext i
    simp
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e]
  simp
theorem t_dec {k : ℕ} (hk : k ≤ N) : ∃ a ∈ Kw w N, ∃ b ∈ Kw w N,
    (tk w N k)⁻¹ = (tk w N N)⁻¹ * (a * tk w N (N - k) * b) := by
  obtain ⟨a, ha, b, hb, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) (N := N) (j := N - k) (Nat.sub_le _ _)
  have e1 : tk w N (N - k) = SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂ N (N - k))) := by
    rw [tk]
    congr 1
    funext i
    simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂]
  set L := SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N (N - k))) with hL'
  have e2 : tk w N N = tk w N k * L := by
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : (i : ℕ) < k
    · have h2 : ¬ (N ≤ (i : ℕ) + (N - k)) := by omega
      simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h, h2]
    · have h2 : N ≤ (i : ℕ) + (N - k) := by omega
      simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h, h2]
  refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, ?_⟩
  rw [e1, e]
  have e3 : a⁻¹ * (a * L * b) * b⁻¹ = L := by group
  rw [e3]
  have c : Commute (tk w N N)⁻¹ L := (show Commute (tk w N N) L from z_cen L).inv_left
  rw [c.eq, e2, mul_inv_rev, ← mul_assoc]
  simp
theorem hecke_nz {ρ : Rp (GLv (Fin N) w)} {α : Fin N → ℂ} (h : AutomorphicRepresentationsGL.HeckeM ρ α) (i) : α i ≠ 0 := by
  obtain ⟨-, z, -, hz⟩ := h
  rw [hz]
  exact SimpleTraceFormula.Iw.al0 (z := z) i
theorem heckeOperator_inv_eq_smul_of_spherical {ρ : Rp (GLv (Fin N) w)} (hg : ρ.Good) (hs : ρ.Sph) {k : ℕ} (hk : k ≤ N) {y : ρ.Y}
    (hy : ∀ u ∈ Kw w N, ρ.π u y = y) :
    UnitaryBaseChange.hk ρ (Kw w N) (tk w N k)⁻¹ y = ev w N k ((AutomorphicTensorProduct.sat ρ).map (·⁻¹)) • y := by
  obtain ⟨α, hα, es⟩ := TameTaylorWilesSystems.sat_spec hg hs
  have hcz : ∀ g : GLv (Fin N) w, (tk w N N)⁻¹ * g = g * (tk w N N)⁻¹ := fun g =>
    (show Commute (tk w N N) g from z_cen g).inv_left
  obtain ⟨a, ha, b, hb, e⟩ := t_dec (w := w) hk
  have J := isReps_doubleCoset_out (Kw w N) (tk w N (N - k)) (finite_doubleCoset_maximalCompact _)
  have R := reps_z (reps_mul J ha hb) hcz
  have hz : ρ.π (tk w N N) y = ev w N N (AutomorphicTensorProduct.sat ρ) • y := by
    have := heckeOperator_eq_sum_reps ρ _ _ (finite_doubleCoset_maximalCompact _) (reps_one (K := Kw w N) z_cen) hy
    rw [hk_tk_eq_ev_sat_smul hg hs le_rfl hy, Finset.sum_singleton] at this
    exact this.symm
  have eN : ev w N N (AutomorphicTensorProduct.sat ρ) = (AutomorphicTensorProduct.sat ρ).esymm N := by simp [ev]
  have n0 : (AutomorphicTensorProduct.sat ρ).esymm N ≠ 0 := by
    rw [es, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val]
    have p := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    rw [Finset.card_univ, Fintype.card_fin] at p
    rw [p, Finset.sum_singleton]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hecke_nz hα i
  have hz' : ρ.π (tk w N N)⁻¹ y = ((AutomorphicTensorProduct.sat ρ).esymm N)⁻¹ • y := by
    have h1 : ρ.π (tk w N N)⁻¹ (ρ.π (tk w N N) y) = y := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [hz, eN, map_smul] at h1
    exact (eq_inv_smul_iff₀ n0).2 h1
  rw [e, heckeOperator_eq_sum_reps ρ _ _ (finite_doubleCoset_maximalCompact _) R hy, Finset.sum_map]
  simp only [mulLeftEmbedding_apply, map_mul, Module.End.mul_apply]
  rw [← map_sum, ← heckeOperator_eq_sum_reps ρ _ _ (finite_doubleCoset_maximalCompact _) J hy, hk_tk_eq_ev_sat_smul hg hs (Nat.sub_le _ _) hy, map_smul, hz', smul_smul]
  congr 1
  rw [ev, ev, es, esymm_inv hk α (hecke_nz hα), ← es, show (N - k) * (N - (N - k)) = k * (N - k) by
    rw [show N - (N - k) = k by omega, mul_comm], mul_assoc]
end hecke
end UnitaryTraceFormula.LocalRepresentationTraces

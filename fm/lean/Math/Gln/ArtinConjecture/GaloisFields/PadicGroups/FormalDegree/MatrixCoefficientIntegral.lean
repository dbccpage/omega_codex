import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.DualWhittakerPiece
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b
open ArtinGaloisProofs.SupercuspidalFixedPlace (InCentralPeriodShell)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_maximalCompact_of_mem_centreCompact (hn : 0 < n) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (hs : InCentralPeriodShell k) : k ∈ Kg x n := by
  obtain ⟨z, k₀, hk₀, rfl⟩ := hk
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.DualInductionDeterminantParts.exists_norm_eq_q_zpow z.ne_zero
  have hd : ‖(RamanujanSelberg.blockScalarDiagonal n z * k₀ : x.G n).val.det‖ = (x.q : ℝ) ^ (j * n) := by
    rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
      hk₀.1.2, mul_one, hj, ← zpow_natCast, ← _root_.zpow_mul]
  obtain ⟨h1, h2⟩ := hs
  rw [hd] at h1 h2
  have a1 := (zpow_lt_zpow_iff_right₀ (ArtinGaloisProofs.DualInductionDeterminantParts.q_one x)).1 h1
  have a2 : j * (n : ℤ) ≤ 0 := by
    rwa [← zpow_le_zpow_iff_right₀ (ArtinGaloisProofs.DualInductionDeterminantParts.q_one x), zpow_zero]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hj0 : j = 0 := by
    rcases lt_trichotomy j 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hj0, zpow_zero] at hj
  have hI : ∀ w : x.Kˣ, ‖(w : x.K)‖ = 1 → IsIntegralUnitDet (RamanujanSelberg.blockScalarDiagonal n w : x.G n).val := fun w hw => by
    refine ⟨fun a b => ?_, ?_⟩
    · rw [scalarMatrix_val_eq_smul, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hw]
    · rw [scalarMatrix_val_eq_smul, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, hw, one_pow]
  refine mul_mem ?_ (mem_Kg_iff_mem_KO.2 hk₀)
  refine mem_Kg_iff_mem_KO.2 ⟨hI z hj, ?_⟩
  rw [inv_eq_of_mul_eq_one_right (show (RamanujanSelberg.blockScalarDiagonal n z : x.G n) * RamanujanSelberg.blockScalarDiagonal n z⁻¹ = 1 by
    rw [← scalarMatrix_map_mul, mul_inv_cancel, scalarMatrix_map_one])]
  exact hI _ (by rw [Units.val_inv_eq_inv_val, norm_inv, hj, inv_one])

theorem maximalCompact_sd (hn : 0 < n) {k : x.G n} (hk : k ∈ Kg x n) : InCentralPeriodShell k := by
  have h := (mem_Kg_iff_mem_KO.1 hk).1.2
  refine ⟨?_, h.le⟩
  rw [h, _root_.zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (ArtinGaloisProofs.DualInductionDeterminantParts.q_one x) hn.ne')

theorem uni_norm {u : x.G n} (h : IsUpperUnitriangularLocal u) : ‖u.val.det‖ = 1 := by
  rw [Matrix.det_of_isUpperTriangular h.1, Finset.prod_eq_one fun i _ => h.2 i, norm_one]

theorem norm_inv_det (g : x.G n) : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
  rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]

variable {σ σ₂ : LocalCorrespondence.Irr x n} {L : Lam x n} {ψ : AddChar x.K Circle}

def CoefficientIntegrand (B : σ.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (a1 : σ.V) (b1 : σ₂.V) (c1 : σ.V) (c2 : σ₂.V) (g : x.G n) : ℂ :=
  if InCentralPeriodShell g then B a1 (σ₂.π g b1) * conj (B c1 (σ₂.π g c2)) else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem core (hn : 0 < n) (hU : WhittakerFunctionalUnique) (hψc : Continuous ψ) (hψ : ψ ≠ 1) (M : CompactInductionModel σ L) (N : DualInducedModel σ₂ L)
    {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) (h0 : Λ ≠ 0) {t : x.G n} {a : L.V}
    (hPa : M.P Λ t a = 1) (hca : ∀ k ∈ Kg x n, conj (M.P Λ t (L.ρ k a)) = M.P Λ t (L.ρ k⁻¹ a))
    (B : σ.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (hinv : ∀ g v b, B (σ.π g v) (σ₂.π g b) = B v b)
    (hB1 : ∀ a b, B (σ.π t (M.iota a)) b = N.T b t⁻¹ a) (hB2 : ∀ v, B v (N.vec t (M.P Λ t)) = M.P Λ t (M.T v t⁻¹))
    (μ : Measure (x.G n)) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (a1 : σ.V) (b1 : σ₂.V) {u u' : x.G n} (hu : IsUpperUnitriangularLocal u) (hu' : IsUpperUnitriangularLocal u') :
    ∫ g, CoefficientIntegrand B a1 b1 (σ.π u (σ.π t (M.iota a))) (σ₂.π u' (N.vec t (M.P Λ t))) g ∂μ =
      ((μ.real (Kg x n : Set (x.G n)) : ℝ) : ℂ) / (Module.finrank ℂ L.V : ℂ) *
        (M.P Λ t (M.T a1 (t⁻¹ * u⁻¹)) * N.T b1 (t⁻¹ * u'⁻¹) a) := by
  set P := M.P Λ t with hP
  set F := CoefficientIntegrand B a1 b1 (σ.π u (σ.π t (M.iota a))) (σ₂.π u' (N.vec t P)) with hF
  set x0 := σ.π (t⁻¹ * u⁻¹) a1 with hx0
  set y := σ₂.π u'⁻¹ b1 with hy
  let f : x.G n → ℂ := fun k =>
    if k ∈ Kg x n then P (L.ρ k a) * B (σ.π t (σ.π k⁻¹ x0)) y else 0
  have key : ∀ k, F (u * (t * k * t⁻¹) * u'⁻¹) = f k := by
    intro k
    set g := u * (t * k * t⁻¹) * u'⁻¹ with hg
    have hsd : InCentralPeriodShell g ↔ InCentralPeriodShell k := by
      have : ‖g.val.det‖ = ‖k.val.det‖ := by
        rw [hg]
        simp only [Units.val_mul, Matrix.det_mul, norm_mul]
        rw [uni_norm hu, uni_norm (inv_mem (s := Uni x n) hu' : IsUpperUnitriangularLocal u'⁻¹), one_mul, mul_one, mul_comm ‖t.val.det‖,
          mul_assoc, norm_inv_det, mul_one]
      simp only [InCentralPeriodShell, this]
    have e1 : B (σ.π u (σ.π t (M.iota a))) (σ₂.π g (σ₂.π u' (N.vec t P))) = P (CosetSupportedFunction L a k⁻¹) := by
      rw [← hinv (g * u')⁻¹, ← Module.End.mul_apply (σ₂.π g), ← map_mul, ← Module.End.mul_apply (σ₂.π (g * u')⁻¹),
        ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hB2, M.tr, M.tr, M.tr, M.T_iota]
      congr 2
      rw [hg]; group
    simp only [hF, CoefficientIntegrand, f, e1]
    by_cases hk : k ∈ Kg x n
    · rw [if_pos (hsd.2 (maximalCompact_sd hn hk)), if_pos hk, CosetSupportedFunction, if_pos (mem_centerMulCompact_of_mem_integralMaximalCompact (inv_mem hk)), hca _ (inv_mem hk), inv_inv,
        mul_comm]
      congr 1
      rw [← hinv g⁻¹, ← Module.End.mul_apply (σ₂.π g⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        hx0, hy, ← hinv u'⁻¹]
      simp only [← Module.End.mul_apply, ← map_mul]
      congr 3
      rw [hg]; group
    · rw [if_neg hk]
      split_ifs with hs
      · have : k⁻¹ ∉ CenterMulIntegralPoints x n := fun h2 => hk (mem_maximalCompact_of_mem_centreCompact hn (by simpa using centreCompact_inv_mem h2) (hsd.1 hs))
        rw [CosetSupportedFunction, if_neg this, map_zero, map_zero, mul_zero]
      · rfl
  have hint : ∫ g, F g ∂μ = ∫ k, f k ∂μ := by
    rw [← integral_mul_right_eq_self (μ := μ) F (t⁻¹ * u'⁻¹), ← integral_mul_left_eq_self (μ := μ) _ (u * t)]
    refine integral_congr_ae (.of_forall fun k => ?_)
    show F _ = f k
    rw [← key k]
    congr 1; group
  obtain ⟨l, hl⟩ := M.lvl x0
  have hnor : ∀ s ∈ Kg x n, ∀ k ∈ PrincipalCongruenceLevel₅ x n l, L.ρ (s * k) = L.ρ s ∧ σ.π (s * k)⁻¹ x0 = σ.π s⁻¹ x0 := by
    intro s hs k hk
    refine ⟨by rw [L.mul _ (mem_centerMulCompact_of_mem_integralMaximalCompact hs) _ (mem_centerMulCompact_of_mem_integralMaximalCompact (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l hk)), (hl k hk).2, LinearMap.comp_id], ?_⟩
    have h3 : s * k⁻¹ * s⁻¹ ∈ PrincipalCongruenceLevel₅ x n l := SymplecticTransfer.principalCongruenceSubgroupGL_conj hs (inv_mem hk)
    rw [show (s * k)⁻¹ = s⁻¹ * (s * k⁻¹ * s⁻¹) by group, map_mul, Module.End.mul_apply, (hl _ h3).1]
  have hkl : IsOpen (PrincipalCongruenceLevel₅ x n l : Set (x.G n)) := SymplecticTransfer.principalCongruenceSubgroupGL_open l
  have hvol := coset_int μ hkl SymplecticTransfer.integralGLSubgroup_compact (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l) ((Kg x n : Set (x.G n)).indicator fun _ => (1 : ℂ))
    (fun g hg => Set.indicator_of_notMem hg _) (fun s hs k hk => by
      rw [Set.indicator_of_mem (show s * k ∈ (Kg x n : Set (x.G n)) from mul_mem hs (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l hk)),
        Set.indicator_of_mem (show s ∈ (Kg x n : Set (x.G n)) from hs)])
  rw [integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet, Complex.real_smul, mul_one,
    Finset.sum_congr rfl fun q _ => Set.indicator_of_mem (q.out : Kg x n).2 _, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hvol
  let φ : L.V →ₗ[ℂ] σ.V := ∑ q : ↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n),
    (P ∘ₗ L.ρ ((q.out : Kg x n) : x.G n)).smulRight (σ.π ((q.out : Kg x n) : x.G n)⁻¹ x0)
  have hφv : ∀ w, φ w = ∑ q : ↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n),
      P (L.ρ ((q.out : Kg x n) : x.G n) w) • σ.π ((q.out : Kg x n) : x.G n)⁻¹ x0 := fun w => by
    simp [φ, LinearMap.sum_apply]
  have hout : ∀ (k : Kg x n), L.ρ (((QuotientGroup.mk (s := (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) k).out : Kg x n) : x.G n) =
      L.ρ k.1 ∧ σ.π (((QuotientGroup.mk (s := (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) k).out : Kg x n) : x.G n)⁻¹ x0 =
        σ.π (k.1)⁻¹ x0 := fun k => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) k
    rw [hj, Subgroup.coe_mul]
    exact hnor _ k.2 _ j.2
  have hφe : ∀ k ∈ Kg x n, ∀ w, φ (L.ρ k w) = σ.π k (φ w) := by
    intro k hk w
    simp only [hφv, map_sum, map_smul]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk (⟨k, hk⟩ : Kg x n))) _ _ fun q => ?_
    simp only [Equiv.coe_mulRight]
    obtain ⟨e1, e2⟩ := hout (q.out * ⟨k, hk⟩)
    rw [show q * QuotientGroup.mk (⟨k, hk⟩ : Kg x n) = QuotientGroup.mk (q.out * ⟨k, hk⟩) by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'], e1, e2, Subgroup.coe_mul,
      L.mul _ (mem_centerMulCompact_of_mem_integralMaximalCompact q.out.2) _ (mem_centerMulCompact_of_mem_integralMaximalCompact hk), LinearMap.comp_apply, ← Module.End.mul_apply (σ.π k), ← map_mul]
    congr 3
    group
  obtain ⟨κ, hκ⟩ := M.hom_scalar hU hψc hψ hW h0 φ hφe
  haveI := L.nontriv
  have hsch := schur_fin (finiteQuotientRepresentation L l fun g hg => (hl g hg).2) (fun S hS => irreducible_integralMaximalCompact L S fun k hk v hv =>
    hS (QuotientGroup.mk ⟨k, hk⟩) v hv) P (M.T x0 1) a
  have hκ2 : κ = (Fintype.card (↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) : ℂ) * P (M.T x0 1) /
      (Module.finrank ℂ L.V : ℂ) := by
    have h1 := congrArg P ((congrFun (congrArg M.T (hκ a)) 1).symm.trans ?_ |>.trans hsch)
    · simpa [M.T_iota, cosetVector_apply_one, hPa] using h1
    rw [hφv, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, Pi.smul_apply, rH_eq_rho_out]
    congr 1
    have e : finiteQuotientRepresentation L l (fun g hg => (hl g hg).2) q⁻¹ = L.ρ ((q.out : Kg x n) : x.G n)⁻¹ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [e, M.tr, one_mul, ← (M.mem x0).1 _ (centreCompact_inv_mem (mem_centerMulCompact_of_mem_integralMaximalCompact q.out.2)), mul_one]
  have hs : ∑ q : ↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n), f (q.out : Kg x n) = B (σ.π t (φ a)) y := by
    rw [hφv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => if_pos q.out.2
  rw [hint, coset_int μ hkl SymplecticTransfer.integralGLSubgroup_compact (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l) f (fun g hg => if_neg hg) (fun s hs k hk => by
    simp only [f]
    rw [if_pos hs, if_pos (mul_mem hs (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l hk)), (hnor s hs k hk).1, (hnor s hs k hk).2]), hs, hκ, map_smul,
    map_smul, LinearMap.smul_apply, hB1, hvol, hκ2, hx0, hy, M.tr, N.tr, one_mul, smul_eq_mul]
  ring

end ArtinGaloisProofs.SchurOrthogonalityConstant

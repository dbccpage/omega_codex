import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Local
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalPieces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.SphericalSeries
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.BialternantJacobiTrudi
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.TwistedCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.IwasawaIntegration
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.TruncatedCauchy
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.DiagonalTranslate
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.SphericalKirillovNorm
open ComplexConjugate ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis
variable {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {v : σ.V} {α α' : Multiset ℂ}

theorem one_lt_q (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm x.v)

theorem isOpen_compactSpace_integralPoints (x : LocalCorrespondence.LF) (n : ℕ) : IsOpen (RamanujanSelberg.KO x.v n : Set (x.G n)) ∧ CompactSpace (RamanujanSelberg.KO x.v n) := by
  rw [(RamanujanSelberg.hkL x.F n x.v).1]; exact ⟨SymplecticTransfer.integralGLSubgroup_open .., inferInstanceAs (CompactSpace (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)))⟩

theorem orbit_finite {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K : Subgroup H)
    (h : IsOpen (K : Set H) ∧ CompactSpace K) (d : H) : (MulAction.orbit K (d : H ⧸ K)).Finite := by
  have := h.2
  have := QuotientGroup.discreteTopology h.1
  exact (isCompact_range (f := fun k : K => ((k.1 * d : H) : H ⧸ K)) (by fun_prop)).finite_of_discrete

def cst (m : ℕ) : ℂ := ((D.dk m Set.univ).toReal : ℂ) * (1 - (x.q : ℂ)⁻¹ ^ (m + 1))

theorem cst_ne (m : ℕ) : cst D m ≠ 0 := by
  have := D.haarK m
  have := (isOpen_compactSpace_integralPoints x m).2
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨isOpen_univ.measure_ne_zero _ ⟨1, trivial⟩, isCompact_univ.measure_ne_top⟩)) ?_
  rw [sub_ne_zero, inv_pow, ne_comm, inv_ne_one]
  exact_mod_cast (one_lt_pow₀ (one_lt_q x) m.succ_ne_zero).ne'

theorem centre (s : UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α) : σ.π (RamanujanSelberg.blockScalarDiagonal (m + 1) D.ϖ) v = α.prod • v := by
  have h := s.2.2 D.ϖ D.unif (m + 1) le_rfl
  rw [ArtinGaloisProofs.CasselmanShalikaKirillovPairing.orbit_diagonalElement_eq_singleton, finsum_mem_singleton] at h
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v (m + 1)) (RamanujanSelberg.blockScalarDiagonal (m + 1) D.ϖ)
  have hp : Multiset.powersetCard (m + 1) α = {α} := by rw [← s.1]; exact Multiset.powersetCard_self α
  rwa [hk, map_mul, Module.End.mul_apply, s.2.1 k k.2, Nat.sub_self, Nat.mul_zero, pow_zero, Multiset.esymm, hp,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.ofReal_one, one_mul] at h

theorem kirillovProduct_smul (l : ℂ) (W : x.G (m + 1) → ℂ) : kirD D (l • W) (l • W) = l * conj l * kirD D W W := by
  obtain ⟨κ, -, hκ⟩ := Kir.kirillovProduct_eq_mul_innerProduct D m
  rw [hκ, hκ, mul_left_comm]
  refine congrArg _ (.trans (congrArg AutomorphicRepresentationsGL.intN (funext fun g => ?_)) (ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul ..))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

section
variable {β : Fin (m + 1) → ℂ} (one : (∏ i, β i) * conj (∏ i, β i) = 1) (bd : ∀ i, ‖β i‖ < √(x.q : ℝ))
  (W : x.G (m + 1) → ℂ) (hK : ∀ g, ∀ k ∈ RamanujanSelberg.KO x.v (m + 1), W (g * k) = W g)
include one bd hK

theorem kirillovNorm_mul_eq_const (val : ∀ l : Fin (m + 1) → ℤ, LocalCorrespondence.ev W (Matrix.diagonal fun i => ((D.ϖ ^ l i : x.Kˣ) : x.K)) =
    if Antitone l then UnramifiedAsaiPeriodPieces.borelModulusSqrt x l * UnramifiedAsaiPeriodPieces.schur l β else 0) : kirD D W W * SplitDistributionPieces.rhoP x.q (Finset.univ.val.map β) = cst D m := by
  have q0 := one_pos.trans (one_lt_q x)
  have sm (i j) : ‖β i * ((x.q : ℂ)⁻¹ * conj (β j))‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_conj, Complex.norm_natCast, mul_left_comm, inv_mul_lt_one₀ q0]
    exact (mul_lt_mul'' (bd i) (bd j) (norm_nonneg _) (norm_nonneg _)).trans_eq (Real.mul_self_sqrt q0.le)
  have hR : SplitDistributionPieces.rhoP x.q (Finset.univ.val.map β) = ∏ i, ∏ j, (1 - β i * ((x.q : ℂ)⁻¹ * conj (β j))) := by
    rw [SplitDistributionPieces.rhoP, Multiset.prod_map_product_eq_prod_prod, Multiset.map_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, Multiset.map_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Complex.ofReal_natCast]
    ring
  have hP : (∏ i, β i) * ∏ i, ((x.q : ℂ)⁻¹ * conj (β i)) = (x.q : ℂ)⁻¹ ^ (m + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_prod, mul_left_comm, one, mul_one]
  unfold kirD
  rw [UnramifiedAsaiPeriodPieces.iwasawaIntegrationFormula_holds₂ x D m _ (ArtinGaloisProofs.CasselmanShalikaKirillovPairing.glIntegers_invariant_whittaker_mul_conj W hK), ArtinGaloisProofs.CasselmanShalikaKirillovPairing.tsum_main D W β val,
    (CasselmanShalikaIntegralInputs.cauchyTr_holds m β _ sm).tsum_eq, hR, hP, ← mul_assoc]
  simp only [Finset.prod_inv_distrib]
  exact inv_mul_cancel_right₀ (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
    (isUnit_one_sub_of_norm_lt_one (sm i j)).ne_zero) _

theorem kirillovNorm_mul_eq_normSq_mul_const (z : ℂ) (val : ∀ l : Fin (m + 1) → ℤ, LocalCorrespondence.ev W (Matrix.diagonal fun i => ((D.ϖ ^ l i : x.Kˣ) : x.K)) =
    (if Antitone l then UnramifiedAsaiPeriodPieces.borelModulusSqrt x l * UnramifiedAsaiPeriodPieces.schur l β else 0) * z) :
    kirD D W W * SplitDistributionPieces.rhoP x.q (Finset.univ.val.map β) = z * conj z * cst D m := by
  rcases eq_or_ne z 0 with rfl | z0
  · unfold kirD
    rw [UnramifiedAsaiPeriodPieces.iwasawaIntegrationFormula_holds₂ x D m _ (ArtinGaloisProofs.CasselmanShalikaKirillovPairing.glIntegers_invariant_whittaker_mul_conj W hK)]
    simp only [ArtinGaloisProofs.CasselmanShalikaKirillovPairing.ev_f_diag, val, mul_zero, zero_mul, tsum_zero]
  have ev (M) : LocalCorrespondence.ev (z⁻¹ • W) M = LocalCorrespondence.ev W M * z⁻¹ := by unfold LocalCorrespondence.ev; split_ifs <;> simp [mul_comm]
  rw [← kirillovNorm_mul_eq_const D one bd (z⁻¹ • W) (fun g k h => congrArg (z⁻¹ * ·) (hK g k h)) fun l => by rw [ev, val, mul_inv_cancel_right₀ z0],
    ← mul_assoc, ← kirillovProduct_smul, smul_inv_smul₀ z0]
end

theorem kirillovNorm_spherical_translate (sat : UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α) (one : α.prod * conj α.prod = 1) (bd : ∀ a ∈ α, ‖a‖ < √(x.q : ℝ)) (Λ : σ.V →ₗ[ℂ] ℂ)
    (mem : (fun g => Λ (σ.π g v)) ∈ σ.Wh D.ψ) (t : x.G (m + 1)) (ht : t.val.IsDiag)
    (cond : ∀ a b : Fin (m + 1), b.val = a.val + 1 → (∀ y : x.K, ‖y‖ ≤ 1 → D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
      ∃ y : x.K, ‖y‖ ≤ x.q ∧ D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) :
    kirD D (fun g => Λ (σ.π (t * g) v)) (fun g => Λ (σ.π (t * g) v)) * SplitDistributionPieces.rhoP x.q α =
      Λ (σ.π t v) * conj (Λ (σ.π t v)) * cst D m := by
  obtain ⟨β, rfl⟩ := ArtinGaloisProofs.CasselmanShalikaKirillovPairing.list_exists α sat.1
  have hK : ∀ g, ∀ k ∈ RamanujanSelberg.KO x.v (m + 1), Λ (σ.π (t * (g * k)) v) = Λ (σ.π (t * g) v) := fun g k h => by
    simp only [map_mul, Module.End.mul_apply, sat.2.1 k h]
  refine kirillovNorm_mul_eq_normSq_mul_const D one (fun i => bd _ (Multiset.mem_map_of_mem β (Finset.mem_univ_val i))) _ hK _ fun l => ?_
  refine (ArtinGaloisProofs.CasselmanShalikaKirillovPairing.ev_val _ (UnramifiedKirillovNorm.uniformizerPowerDiagonal x D.ϖ l)).trans ((UnramifiedKirillovNorm.cSIn_holds x m D.ψ (ArtinGaloisProofs.HeckeTranslateConjugate.cT t) β D.ϖ
    (fun g => Λ (σ.π (t * g) v)) D.unif (fun a h => ?_) (ArtinGaloisProofs.HeckeTranslateConjugate.left_tr σ D.ψ _ mem t ht)
    (fun a u h h' => hK a u (ArtinGaloisProofs.CasselmanShalikaKirillovPairing.mem_glIntegers_of_norm_le_one u h h')) (fun ϖ u i le g => ?_) l).trans ?_)
  · rw [ArtinGaloisProofs.HeckeTranslateConjugate.cT, dif_pos (Nat.succ_lt_succ h)]
    exact cond a _ rfl
  · have := congrArg (Λ ∘ₗ σ.π (t * g)).toAddMonoidHom (sat.2.2 ϖ u i le)
    rw [AddMonoidHom.map_finsum_mem _ _ (orbit_finite _ (isOpen_compactSpace_integralPoints x _) _)] at this
    simpa only [UnramifiedKirillovNorm.localHeckeOperator, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, map_mul, Module.End.mul_apply, map_smul,
      smul_eq_mul, Complex.ofReal_pow] using this
  simp only [mul_one]
  congr 1
  split_ifs with h
  swap; rfl
  congr 1
  · rw [UnramifiedAsaiPeriodPieces.borelModulusSqrt, ← Complex.ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    simp
  · rw [ArtinGaloisProofs.CasselmanShalikaJacobiTrudi.schur_eq l h, ArtinGaloisProofs.CasselmanShalikaHeckeSums.schur_eq]

end ArtinSoluble.X.SphericalKirillovNorm

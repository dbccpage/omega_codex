import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SmoothVectors
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.MeasureTransport
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter NumberField
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m : ℕ}
local instance : BorelSpace Q.x.K := ⟨rfl⟩
local instance : BorelSpace Q.y.K := ⟨rfl⟩
theorem phi_bij : Function.Bijective Q.e.f := by
  letI := Q.e.f.toAlgebra
  have h : Module.finrank Q.y.K Q.x.K = 1 := Q.deg1
  refine ⟨Q.e.f.injective, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Q.x.K) one_ne_zero).1 h a
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
theorem phi_norm (a : Q.y.K) : ‖Q.e.f a‖ = ‖a‖ := by
  have := Q.Dy.haar
  obtain ⟨e, he⟩ := toHom Q.e.f Q.e.cont (phi_bij Q)
  exact iso_norm Q.e.f e he Q.Dy.dx a
theorem up_cont : Continuous (Q.up (m := m)) :=
  Continuous.units_map _ (continuous_id.matrix_map Q.e.cont)
theorem up_mul (g h : Q.y.G m) : Q.up (g * h) = Q.up g * Q.up h := map_mul _ g h
theorem up_inv (g : Q.y.G m) : Q.up g⁻¹ = (Q.up g)⁻¹ := map_inv _ g
theorem up_surj (g : Q.x.G m) : ∃ h, Q.up h = g := by
  obtain ⟨e, he⟩ : ∃ e : Q.y.K ≃+* Q.x.K, ∀ a, e a = Q.e.f a := ⟨RingEquiv.ofBijective _ (phi_bij Q), fun a => rfl⟩
  refine ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom g, Units.ext (Matrix.ext fun i j => ?_)⟩
  show Q.e.f (e.symm (g.val i j)) = g.val i j
  rw [← he, e.apply_symm_apply]

def D1 (h : Q.x.G m) : Q.x.G (m + 1) :=
  ⟨QL.d1 h.val, QL.d1 (h⁻¹).val, by rw [d1_eq, d1_eq, d1_mul, Units.mul_inv, mulVec_zero, borderedMatrix_one],
    by rw [d1_eq, d1_eq, d1_mul, Units.inv_mul, mulVec_zero, borderedMatrix_one]⟩
theorem D1_cont : Continuous (D1 Q (m := m)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
    simp only [Function.comp_def, D1, d1_eq, Units.inv_mk] <;>
    exact continuous_borderedMatrix (by fun_prop) continuous_const continuous_const continuous_const
theorem ev_D1 (W : Q.x.G (m + 1) → ℂ) (h : Q.x.G m) : LocalCorrespondence.ev W (QL.d1 h.val) = W (D1 Q h) :=
  LocalCorrespondence.LocalFunctionalEquation.ev_val W (D1 Q h)
theorem continuous_of_mem_whittakerModel {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {W : Q.x.G (m + 1) → ℂ} (h : W ∈ σ.Wh ψ) :
    Continuous W := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  exact ((lc_act σ a).comp Λ).continuous

theorem nice (hSC : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (h : σ₁.SC) {ψ : AddChar Q.x.K Circle} {W₁ W₂ : Q.x.G (m + 1) → ℂ}
    (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh ψ) :
    Nice Q.Dy fun g : Q.y.G m => LocalCorrespondence.ev W₁ (QL.d1 (Q.up g).val) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up g).val) := by
  refine ⟨?_, ?_⟩
  · simp only [ev_D1]
    exact ((continuous_of_mem_whittakerModel Q h1).comp ((D1_cont Q).comp (up_cont Q))).mul ((continuous_of_mem_whittakerModel Q h2).comp ((D1_cont Q).comp (up_cont Q)))
  obtain ⟨C, hC, hs⟩ := hSC Q.x Q.D.ψ Q.D.cont Q.D.ne m σ₁ h W₁ h1
  have : CompactSpace (RamanujanSelberg.KO Q.y.v m) := by
    rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]; exact inferInstanceAs (CompactSpace (SymplecticTransfer.IntegralGLSubgroup Q.y.v (Fin m)))
  have hC' : IsCompact ((fun p : Q.x.G m × RamanujanSelberg.KO Q.y.v m => p.1 * (Q.up p.2.1)⁻¹) '' (C ×ˢ Set.univ)) :=
    (hC.prod isCompact_univ).image (continuous_fst.mul ((up_cont Q).comp (continuous_subtype_val.comp continuous_snd)).inv)
  set C' := (fun p : Q.x.G m × RamanujanSelberg.KO Q.y.v m => p.1 * (Q.up p.2.1)⁻¹) '' (C ×ˢ Set.univ)
  obtain ⟨M, hM⟩ := hC'.exists_bound_of_continuousOn (f := fun g : Q.x.G m => fun i : Fin m => ((g⁻¹).val i i))
    (Continuous.continuousOn (by fun_prop))
  obtain ⟨M2, hM2⟩ := hC'.exists_bound_of_continuousOn (f := fun g : Q.x.G m => g.val.det) (Continuous.continuousOn (by fun_prop))
  have hq : 1 < SymplecticTransfer.qv Q.y.v := SymplecticTransfer.one_lt_residueCard₇ _
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max M (M2 * max M 1 ^ m)) hq
  refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin m => Set.finite_Icc (-(N : ℤ)) N) fun a ⟨kk, hk⟩ => ?_
  rw [LocalCorrespondence.ev] at hk
  split_ifs at hk with hdet
  rotate_left
  · exact absurd rfl hk
  obtain ⟨u, c, ⟨hu, hu1⟩, hc, e⟩ := hs _ (left_ne_zero_of_mul hk)
  set c' := c * (Q.up kk.1)⁻¹
  have hc' : c' ∈ C' := ⟨(c, kk), ⟨hc, Set.mem_univ _⟩, rfl⟩
  have e1 : diagonal (fun i => Q.e.f (Q.Dy.ϖ ^ a i).val) = u.val * c'.val := by
    have e' := congrArg Units.val (show Q.up _ * (Q.up kk.1)⁻¹ = u * c' from by rw [e, mul_assoc])
    simp only [Units.val_mul] at e'
    rw [← e', ← Matrix.diagonal_map (map_zero Q.e.f)]
    show _ = (((diagonal fun i => (Q.Dy.ϖ ^ a i).val) * kk.1.val).map Q.e.f) * _
    rw [Matrix.map_mul, Matrix.mul_assoc]
    conv_lhs => rw [← Matrix.mul_one (Matrix.map _ _)]
    congr 1
    exact (Q.up kk.1).mul_inv.symm
  have hdiag : ∀ i, ‖(Q.Dy.ϖ ^ a i).val‖ = ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i := fun i => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, LocalCorrespondence.LocalFunctionalEquation.norm_pi]
  have hlow : ∀ i, ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ (-a i) ≤ M := fun i => by
    have e2 := congrArg (fun T => T * (c'⁻¹).val) e1
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at e2
    have e3 := congrFun (congrFun e2 i) i
    rw [diagonal_mul, hu1 i] at e3
    have e4 := congrArg norm e3
    rw [norm_mul, phi_norm, norm_one, hdiag] at e4
    rw [_root_.zpow_neg, ← eq_inv_of_mul_eq_one_right e4]
    exact (norm_le_pi_norm (fun i => (c'⁻¹).val i i) i).trans (hM c' hc')
  have hprod : ∏ i, ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i ≤ M2 := by
    refine le_of_eq_of_le ?_ (hM2 c' hc')
    have e2 := congrArg (fun T => ‖T.det‖) e1
    simp only [det_mul, det_diagonal, norm_mul, norm_prod, phi_norm, hdiag] at e2
    rw [e2, det_of_isUpperTriangular hu, Finset.prod_eq_one fun i _ => hu1 i, norm_one, one_mul]
  have hpos : ∀ i, 0 < ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i := fun i => zpow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) _
  intro i
  show a i ∈ Set.Icc (-(N : ℤ)) N
  have hi1 : ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i ≤ M2 * max M 1 ^ m := by
    have : ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i = (∏ j, ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a j) * ∏ j ∈ Finset.univ.erase i, ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ (-a j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun j _ => ?_, mul_one]
      rw [← zpow_add₀ (inv_ne_zero (SymplecticTransfer.residueCard_pos₃ _).ne'), add_neg_cancel, zpow_zero]
    rw [this]
    refine mul_le_mul hprod ?_ (Finset.prod_nonneg fun j _ => (zpow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) _).le)
      ((Finset.prod_nonneg fun j _ => (hpos j).le).trans hprod)
    refine (Finset.prod_le_prod₀ (g := fun _ => max M 1) (fun j _ => (zpow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) _).le) fun j _ => (hlow j).trans (le_max_left _ _)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (le_max_right _ _) ((Finset.card_le_univ _).trans (by simp))
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : SymplecticTransfer.qv Q.y.v ^ N < ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ a i := by
      rw [_root_.inv_zpow', ← zpow_natCast]; exact zpow_lt_zpow_right₀ hq (by omega)
    linarith [le_max_right M (M2 * max M 1 ^ m)]
  · by_contra h
    push Not at h
    have : SymplecticTransfer.qv Q.y.v ^ N < ((SymplecticTransfer.qv Q.y.v)⁻¹) ^ (-a i) := by
      rw [_root_.inv_zpow', neg_neg, ← zpow_natCast]; exact zpow_lt_zpow_right₀ hq (by omega)
    linarith [hlow i, le_max_left M (M2 * max M 1 ^ m)]

theorem perLin (hSC : SupercuspidalWhittakerMirabolicSupport) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (h : σ₁.SC) (Λ : σ₁.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ a, (fun g => Λ (σ₁.π g a)) ∈ σ₁.Wh Q.D.ψ) {ψ : AddChar Q.x.K Circle} {W₂ : Q.x.G (m + 1) → ℂ}
    (h2 : W₂ ∈ σ₂.Wh ψ) : ∃ ℓ : σ₁.V →ₗ[ℂ] ℂ, ∀ a, ℓ a = Q.per (fun g => Λ (σ₁.π g a)) W₂ := by
  refine ⟨{ toFun := fun a => Q.per (fun g => Λ (σ₁.π g a)) W₂, map_add' := fun a b => ?_, map_smul' := fun c a => ?_ },
    fun a => rfl⟩
  · simp only [QS.per]
    rw [← unipotentQuotientIntegral_add₂ (nice Q hSC h (hΛ a) h2) (nice Q hSC h (hΛ b) h2)]
    congr 1; funext g
    simp only [ev_D1, map_add, add_mul]
  · simp only [QS.per, RingHom.id_apply, smul_eq_mul, ← unipotentQuotientIntegral_const_mul₅]
    congr 1; funext g
    simp only [ev_D1, map_smul, smul_eq_mul, mul_assoc]
end ArtinGaloisProofs.SplitInversionFormula

import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.LatticeLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingJoin
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
open ArtinGaloisProofs.TestFunctionAverage (columnUnipotent_inv₂ box_cpt box_meas test_weightedAverage_split)
open ArtinGaloisProofs.a5y_x1j (q_gt lev_ex)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G)

theorem nUp_bd {n r c : ℕ} {R : ℝ} (hR : 1 ≤ R) {z : Fin r → Q.x.K} (hz : ∀ i, ‖z i‖ ≤ R) (i j : Fin n) :
    ‖Q.nUp n r c z i j‖ ≤ R := by
  have h0 : (0 : ℝ) ≤ R := le_trans zero_le_one hR
  simp only [QS.nUp, Matrix.of_apply]
  split_ifs
  · simpa using hR
  · exact hz _
  · simpa using h0

theorem pairBox_eq_prod (r : ℕ) (l : ℕ) : {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} =
      {z | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ l} ×ˢ {z | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ l} := by
  ext z
  simp [forall_and]

theorem measurableSet_pairBox (r : ℕ) (l : ℕ) : MeasurableSet {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} := by
  rw [pairBox_eq_prod]
  exact (box_meas (x := Q.x) _ _).prod (box_meas (x := Q.x) _ _)

theorem isCompact_pairBox (r : ℕ) (l : ℕ) : IsCompact {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) |
      ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} := by
  rw [pairBox_eq_prod]
  exact (box_cpt (x := Q.x) _ _).prod (box_cpt (x := Q.x) _ _)

theorem conj_bd {n r c L lev : ℕ} {z : Fin r → Q.x.K} (hz : ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L)
    (hi : Q.nUp n r c (-z) * Q.nUp n r c z = 1)
    {g : Matrix (Fin n) (Fin n) Q.x.K}
    (hg : ∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ))) :
    ∀ i j, ‖(Q.nUp n r c (-z) * g * Q.nUp n r c z) i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤
      (Q.x.q : ℝ) ^ (-(lev : ℤ)) := by
  intro i j
  set N := Q.nUp n r c
  have e : N (-z) * g * N z - 1 = N (-z) * (g - 1) * N z := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hi]
  rw [← Matrix.sub_apply, e, Matrix.mul_apply]
  have hq0 : (0 : ℝ) < Q.x.q := zero_lt_one.trans (q_gt Q.x)
  have hR : 1 ≤ (Q.x.q : ℝ) ^ L := one_le_pow₀ (q_gt Q.x).le
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg hq0.le _) fun l _ => ?_
  rw [norm_mul]
  have h2 : ‖(N (-z) * (g - 1)) i l‖ ≤ (Q.x.q : ℝ) ^ L * (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ)) := by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    rw [norm_mul]
    exact mul_le_mul (nUp_bd Q hR (fun q => by simpa using hz q) i t) (by simpa using hg t l) (norm_nonneg _)
      (by positivity)
  refine (mul_le_mul h2 (nUp_bd Q hR hz l j) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
  congr 1
  push_cast
  ring

theorem latAvg_level {n r' lev : ℕ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hinv : ∀ (s g₁ g₂ : Matrix (Fin n) (Fin n) Q.x.K),
      (∀ i j, ‖g₁ i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) →
      (∀ i j, ‖g₂ i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) →
      Φ (g₁⁻¹ * s * g₂) = Φ s) (L : ℕ) :
    ∀ (s g₁ g₂ : Matrix (Fin n) (Fin n) Q.x.K),
      (∀ i j, ‖g₁ i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ))) →
      (∀ i j, ‖g₂ i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ))) →
      Q.latAvg n r' L Φ (g₁⁻¹ * s * g₂) = Q.latAvg n r' L Φ s := by
  intro s g₁ g₂ h₁ h₂
  have hN : ∀ z i j, Q.nUp n (r' + 1) (r' + 1) z i j =
      if i = j then 1 else if h : j.val = r' + 1 ∧ i.val < r' + 1 then z ⟨i.val, h.2⟩ else 0 :=
    fun _ _ _ => rfl
  have hi := columnUnipotent_inv₂ le_rfl _ hN
  refine setIntegral_congr_fun (measurableSet_pairBox Q (r' + 1) L) fun z hz => ?_
  congr 1
  have key : (Q.nUp n (r' + 1) (r' + 1) z.1)⁻¹ * (g₁⁻¹ * s * g₂) * Q.nUp n (r' + 1) (r' + 1) z.2 =
      (Q.nUp n (r' + 1) (r' + 1) (-z.1) * g₁ * Q.nUp n (r' + 1) (r' + 1) z.1)⁻¹ *
        ((Q.nUp n (r' + 1) (r' + 1) z.1)⁻¹ * s * Q.nUp n (r' + 1) (r' + 1) z.2) *
        (Q.nUp n (r' + 1) (r' + 1) (-z.2) * g₂ * Q.nUp n (r' + 1) (r' + 1) z.2) := by
    simp only [Matrix.mul_inv_rev, (hi z.1).1, (hi (-z.1)).1, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.nUp n (r' + 1) (r' + 1) z.1) (Q.nUp n (r' + 1) (r' + 1) (-z.1)), (hi z.1).2.1, one_mul,
      ← Matrix.mul_assoc (Q.nUp n (r' + 1) (r' + 1) z.2) (Q.nUp n (r' + 1) (r' + 1) (-z.2)), (hi z.2).2.1, one_mul]
  rw [key]
  exact hinv _ _ _ (conj_bd Q (fun i => (hz i).1) (hi z.1).2.2 h₁) (conj_bd Q (fun i => (hz i).2) (hi z.2).2.2 h₂)

theorem blockTriangular_unitriangular {r : ℕ} (b : QL.Tri r → Q.x.K) : (Q.uT b).BlockTriangular id := fun i j h => by
  have h' : j < i := h
  simp [QS.uT, h'.ne', h'.asymm]

theorem uT_apply_diag_eq_one {r : ℕ} (b : QL.Tri r → Q.x.K) (i : Fin r) : Q.uT b i i = 1 := by simp [QS.uT]

theorem det_unitriangular {r : ℕ} (b : QL.Tri r → Q.x.K) : (Q.uT b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_unitriangular Q b)]
  simp [uT_apply_diag_eq_one]

theorem sum_superdiagonal_uT {r : ℕ} (b : QL.Tri r → Q.x.K) :
    (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then Q.uT b i j else 0) =
      ∑ p : QL.Tri r, if p.1.1.val + 1 = p.1.2.val then b p else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j : Fin r => if i.val + 1 = j.val then Q.uT b i j else 0),
    ← Finset.sum_filter_of_ne (p := fun q : Fin r × Fin r => q.1 < q.2) (fun q _ hq => ?_),
    Finset.sum_subtype _ (p := fun q : Fin r × Fin r => q.1 < q.2) (fun q => by simp)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1.1.val + 1 = p.1.2.val
    · simp [h, QS.uT, p.2, p.2.ne]
    · simp [h]
  · by_contra h
    apply hq
    rw [if_neg fun e => h (Fin.lt_def.2 (by omega))]

def unitriangularUnit {r : ℕ} (b : QL.Tri r → Q.x.K) : Q.x.G r :=
  GeneralLinearGroup.mkOfDetNeZero (Q.uT b) (by rw [det_unitriangular]; exact one_ne_zero)

theorem val_unitriangularUnit {r : ℕ} (b : QL.Tri r → Q.x.K) : (unitriangularUnit Q b).val = Q.uT b := rfl

theorem whittaker_unitriangular_mul {r : ℕ} {σ : LocalCorrespondence.Irr Q.x r} {W : Q.x.G r → ℂ} (hW : W ∈ σ.Wh Q.D.ψ⁻¹) (b : QL.Tri r → Q.x.K)
    (g : Q.x.G r) : W (unitriangularUnit Q b * g) = conj (Q.splitUnipotentCharacter b) * W g := by
  rw [ArtinGaloisProofs.FlickerIntegralFold.whittaker_unipotent_mul₆ hW (unitriangularUnit Q b) g (blockTriangular_unitriangular Q b) (uT_apply_diag_eq_one Q b)]
  simp only [val_unitriangularUnit, sum_superdiagonal_uT, AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, QS.splitUnipotentCharacter]

theorem splitOrbitalZetaIntegral_eq₂ {n r : ℕ} {Φ Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} {σ₁ : LocalCorrespondence.Irr Q.x r} {W₁ W₂ : Q.x.G r → ℂ}
    (hW : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (κ s : ℂ)
    (h : ∀ g₁ g₂ : Q.x.G r, Q.OrS n r Φ g₁.val g₂.val =
      κ * ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
        ∫ b : QL.Tri r → Q.x.K, Q.SplitPartialOrbitalIntegral n r Ψ (Q.uT b * g₁.val) g₂.val (Q.eLastS r) * conj (Q.splitUnipotentCharacter b)
          ∂Measure.pi fun _ => Q.splitQuotientMeasure) :
    Q.SplitOrbitalZetaIntegral n r Φ W₁ W₂ s = κ * Q.SplitUnfoldedZetaIntegral n r Ψ W₁ W₂ s := by
  unfold QS.SplitOrbitalZetaIntegral QS.SplitUnfoldedZetaIntegral
  rw [← ArtinGaloisProofs.FlickerIntegralFold.iwasawaIntegral_const_mul₂]
  congr 1
  funext g₁
  rw [← ArtinGaloisProofs.FlickerIntegralFold.iwasawaIntegral_const_mul₂]
  congr 1
  funext g₂
  have hd : (((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ)) ≠ 0 := by
    have h1 := Matrix.GeneralLinearGroup.det_ne_zero g₁
    have h2 := Matrix.GeneralLinearGroup.det_ne_zero g₂
    simp [h1, h2]
  have e : ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ s =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - r - 1) / 2) := by
    rw [← Complex.cpow_add _ _ hd]
    congr 1
    ring
  have eb : ∀ b : QL.Tri r → Q.x.K,
      LocalCorrespondence.ev (fun c₁ : Q.x.G r => Q.SplitPartialOrbitalIntegral n r Ψ c₁.val g₂.val (fun i => if i.val + 1 = r then 1 else 0) * W₁ c₁ * W₂ g₂ *
        ((‖c₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ s) (Q.uT b * g₁.val) =
      Q.SplitPartialOrbitalIntegral n r Ψ (Q.uT b * g₁.val) g₂.val (Q.eLastS r) * conj (Q.splitUnipotentCharacter b) *
        (W₁ g₁ * W₂ g₂ * ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ s) := by
    intro b
    rw [← val_unitriangularUnit, ← Units.val_mul, ArtinGaloisProofs.FlickerIntegralFold.ev_val, whittaker_unitriangular_mul Q hW]
    simp only [Units.val_mul, val_unitriangularUnit, Matrix.det_mul, det_unitriangular, one_mul]
    rw [show Q.eLastS r = (fun i => if i.val + 1 = r then 1 else 0) from rfl]
    ring
  simp only [eb, integral_mul_const]
  rw [h, e]
  ring

end ArtinGaloisProofs.SplitUnfoldingJoin

import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_x3cont2
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF}

theorem residueCard_eq_q : SymplecticTransfer.qv x.v = (x.q : ℝ) := rfl

theorem q_pos : (0 : ℝ) < (x.q : ℝ) := SymplecticTransfer.residueCard_pos₃ x.v

theorem q_gt_one : (1 : ℝ) < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem norm_uniformizer_zpow₄ (D : LocalCorrespondence.Ms x) (a : ℤ) : ‖((D.ϖ ^ a : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-a) := by
  have h : ‖(D.ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
    rw [SymplecticTransfer.norm_of_val (v := x.v) D.unif]
    simp [residueCard_eq_q]
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, h, _root_.inv_zpow, _root_.zpow_neg]

theorem det_ne {m : ℕ} (g : x.G m) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem norm_det_maximalCompact₂ {m : ℕ} (k : RamanujanSelberg.KO x.v m) : ‖k.1.val.det‖ = 1 := by
  exact SymplecticTransfer.norm_det_integralGLSubgroup ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).1 k.2)

theorem norm_entry_le_one_of_maximalCompact {m : ℕ} (k : RamanujanSelberg.KO x.v m) (i j : Fin m) :
    ‖k.1.val i j‖ ≤ 1 ∧ ‖(k.1⁻¹).val i j‖ ≤ 1 := by
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).1 k.2)
  exact ⟨h.1 i j, h.2 i j⟩

theorem row_big {r' : ℕ} (k : RamanujanSelberg.KO x.v (r' + 1)) :
    ∃ j, 1 ≤ ((r' : ℝ) + 1) * ‖k.1.val (Fin.last r') j‖ := by
  by_contra h
  push Not at h
  have h1 : (1 : x.K) = ∑ j, k.1.val (Fin.last r') j * (k.1⁻¹).val j (Fin.last r') := by
    rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_eq]
  have h2 : (1 : ℝ) ≤ ∑ j, ‖k.1.val (Fin.last r') j‖ := by
    calc (1 : ℝ) = ‖(1 : x.K)‖ := norm_one.symm
      _ = ‖∑ j, k.1.val (Fin.last r') j * (k.1⁻¹).val j (Fin.last r')‖ := by rw [← h1]
      _ ≤ ∑ j, ‖k.1.val (Fin.last r') j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_entry_le_one_of_maximalCompact k _ _).2)
  have h3 : ((r' : ℝ) + 1) * ∑ j, ‖k.1.val (Fin.last r') j‖ < ∑ _j : Fin (r' + 1), (1 : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  simp at h3
  nlinarith

theorem chain {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c : ℕ)
    (h : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i) (i : Fin (r' + 1)) :
    μ (Fin.last r') - (c : ℤ) * r' ≤ μ i := by
  have key : ∀ t : ℕ, ∀ i : Fin (r' + 1), i.val + t = r' → μ (Fin.last r') - (c : ℤ) * t ≤ μ i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      have : i = Fin.last r' := Fin.ext (by simpa using hi)
      simp [this]
    | succ t ih =>
      intro i hi
      have h1 := ih ⟨i.val + 1, by omega⟩ (by simp only; omega)
      have h2 := h i ⟨i.val + 1, by omega⟩ rfl
      push_cast
      linarith
  have h0 := key (r' - i.val) i (by omega)
  have h1 : (c : ℤ) * ((r' - i.val : ℕ) : ℤ) ≤ (c : ℤ) * r' :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le r' i.val) (by positivity)
  linarith

theorem cpow_norm (t : ℝ) (M : ℤ) (s : ℂ) (ht : t = (x.q : ℝ) ^ (-M)) :
    ((t : ℝ) : ℂ) ^ s = ((x.q : ℂ) ^ (-s)) ^ M := by
  have hq : (0 : ℝ) < x.q := q_pos
  have hq' : (x.q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have htp : 0 < t := by rw [ht]; exact zpow_pos hq _
  have hl : Complex.log (x.q : ℂ) = ((Real.log (x.q : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hq.le, Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast htp.ne'), Complex.cpow_def_of_ne_zero hq',
    ← Complex.exp_int_mul, ← Complex.ofReal_log htp.le, ht, Real.log_zpow, hl]
  push_cast
  ring_nf

theorem norm_exp {a : x.K} (ha : a ≠ 0) : ∃ j : ℤ, ‖a‖ = (x.q : ℝ) ^ (-j) := by
  obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow (v := x.v) ha
  exact ⟨-j, by rw [neg_neg]; exact hj⟩

theorem unit_det_nhds (m : ℕ) :
    {M : Matrix (Fin m) (Fin m) x.K | ‖M.det‖ = 1} ∈ 𝓝 (1 : Matrix (Fin m) (Fin m) x.K) := by
  have hq : (1 : ℝ) < x.q := q_gt_one
  have hc : Continuous fun M : Matrix (Fin m) (Fin m) x.K => ‖M.det‖ := continuous_id.matrix_det.norm
  have ho : IsOpen {M : Matrix (Fin m) (Fin m) x.K | ‖M.det‖ ∈ Set.Ioo (x.q : ℝ)⁻¹ (x.q : ℝ)} :=
    isOpen_Ioo.preimage hc
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · show ‖(1 : Matrix (Fin m) (Fin m) x.K).det‖ ∈ Set.Ioo (x.q : ℝ)⁻¹ (x.q : ℝ)
    rw [det_one, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hq, hq⟩
  · intro M hM
    obtain ⟨h1, h2⟩ := hM
    have hne : M.det ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      exact absurd h1 (not_lt.2 (inv_nonneg.2 (zero_le_one.trans hq.le)))
    obtain ⟨j, hj⟩ := norm_exp hne
    rw [hj] at h1 h2
    rw [← _root_.zpow_neg_one] at h1
    have a1 := (zpow_lt_zpow_iff_right₀ hq).1 h1
    have a2 : -j < 1 := (zpow_lt_zpow_iff_right₀ hq).1 (by rw [zpow_one]; exact h2)
    show ‖M.det‖ = 1
    rw [hj, show -j = 0 by omega, zpow_zero]

def cfA {ι : Type} (S : ι → ℤ) (w : ι → ℂ) (d n : ℕ) : ℂ :=
  ∑' i : (fun i => (S i + d).toNat) ⁻¹' {n}, w i

theorem assemble {ι : Type} (S : ι → ℤ) (w : ι → ℂ) (X : ℂ) (hX : X ≠ 0) (d : ℕ)
    (hsupp : ∀ i, w i ≠ 0 → -(d : ℤ) ≤ S i) (hs : Summable fun i => w i * X ^ S i) :
    HasSum (fun n : ℕ => cfA S w d n * X ^ n) ((∑' i, w i * X ^ S i) * X ^ d) := by
  have h1 : HasSum (fun i => w i * X ^ S i * X ^ d) ((∑' i, w i * X ^ S i) * X ^ d) :=
    hs.hasSum.mul_right _
  have h2 := h1.tsum_fiberwise (fun i => (S i + d).toNat)
  have key : (fun n : ℕ => cfA S w d n * X ^ n) = fun c =>
      ∑' (b : ((fun i => (S i + d).toNat) ⁻¹' {c})), w b * X ^ S b * X ^ d := by
    funext n
    rw [cfA, ← tsum_mul_right]
    congr 1; funext j
    obtain ⟨i, hi⟩ := j
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi
    by_cases hw : w i = 0
    · simp [hw]
    have h3 := hsupp i hw
    have hS : S i + d = n := by omega
    rw [mul_assoc]; congr 1
    rw [← zpow_natCast X d, ← zpow_add₀ hX, hS, zpow_natCast]
  rw [key]; exact h2

def dg (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) : Matrix (Fin r) (Fin r) x.K :=
  diagonal (fun i => ((D.ϖ ^ μ i : x.Kˣ) : x.K))

theorem det_pt_ne (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : (dg D μ * k.1.val).det ≠ 0 := by
  rw [det_mul, dg, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _) (det_ne _)

def pt (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : x.G r :=
  GeneralLinearGroup.mkOfDetNeZero _ (det_pt_ne D μ k)

theorem pt_val (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    (pt D μ k).val = dg D μ * k.1.val := rfl

theorem ev_pt (D : LocalCorrespondence.Ms x) {r : ℕ} (f : x.G r → ℂ) (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) = f (pt D μ k) := by
  show LocalCorrespondence.ev f (dg D μ * k.1.val) = _
  rw [LocalCorrespondence.ev, dif_pos (det_pt_ne D μ k)]
  rfl

theorem norm_det_pt (D : LocalCorrespondence.Ms x) {r : ℕ} (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    ‖(pt D μ k).val.det‖ = (x.q : ℝ) ^ (-(∑ i, μ i)) := by
  rw [pt_val, det_mul, norm_mul, norm_det_maximalCompact₂, mul_one, dg, det_diagonal, norm_prod]
  simp only [norm_uniformizer_zpow₄]
  rw [← Finset.sum_neg_distrib]
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ q_pos.ne']

section place
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem residueCard_eq_sq₂ (Q : QL G) : (Q.x.q : ℝ) = (Q.y.q : ℝ) ^ 2 := ArtinGaloisProofs.InertUnramifiedVector.residueCard_eq_sq Q

theorem norm_e_exp (Q : QL G) (b : Q.y.K) (j : ℤ) (hb : ‖b‖ = (Q.y.q : ℝ) ^ (-j)) :
    ‖Q.e.f b‖ = (Q.x.q : ℝ) ^ (-j) := by
  rw [ArtinGaloisProofs.InertUnramifiedVector.norm_e, hb, residueCard_eq_sq₂, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    mul_comm]

theorem split (Q : QL G) {r : ℕ} (μ : Fin r → ℤ) (kk : RamanujanSelberg.KO Q.y.v r) :
    ∃ k' : RamanujanSelberg.KO Q.x.v r, upG Q (pt Q.Dy μ kk) = pt Q.Dx μ k' := by
  set ε : Fin r → Q.x.K := fun i => ((Q.Dx.ϖ ^ μ i : Q.x.Kˣ) : Q.x.K)⁻¹ *
    Q.e.f ((Q.Dy.ϖ ^ μ i : Q.y.Kˣ) : Q.y.K) with hε
  have hn : ∀ i, ‖ε i‖ = 1 := fun i => by
    rw [hε, norm_mul, norm_inv, norm_uniformizer_zpow₄, norm_e_exp Q _ _ (norm_uniformizer_zpow₄ _ _), inv_mul_cancel₀]
    exact (zpow_pos q_pos _).ne'
  have hu : ∀ i j, ‖(Q.up kk.1.val) i j‖ ≤ 1 := fun i j => by
    rw [QL.up, map_apply, ArtinGaloisProofs.InertUnramifiedVector.norm_e]
    exact pow_le_one₀ (norm_nonneg _) (norm_entry_le_one_of_maximalCompact kk i j).1
  have hdu : ‖(Q.up kk.1.val).det‖ = 1 := by
    rw [QL.up, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ArtinGaloisProofs.InertUnramifiedVector.norm_e, norm_det_maximalCompact₂, one_pow]
  have hd : ‖(diagonal ε * Q.up kk.1.val).det‖ = 1 := by
    rw [det_mul, norm_mul, hdu, mul_one, det_diagonal, norm_prod]
    exact Finset.prod_eq_one fun i _ => hn i
  let g : Q.x.G r := GeneralLinearGroup.mkOfDetNeZero (diagonal ε * Q.up kk.1.val)
    (fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd)
  have hg : g ∈ RamanujanSelberg.KO Q.x.v r := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGL_iff_norm_det]
    refine ⟨fun i j => ?_, hd⟩
    show ‖(diagonal ε * Q.up kk.1.val) i j‖ ≤ 1
    rw [diagonal_mul, norm_mul, hn, one_mul]
    exact hu i j
  refine ⟨⟨g, hg⟩, Units.ext ?_⟩
  show (dg Q.Dy μ * kk.1.val).map Q.e.f = dg Q.Dx μ * (diagonal ε * Q.up kk.1.val)
  rw [Matrix.map_mul, ← Matrix.mul_assoc]
  congr 1
  rw [dg, dg, diagonal_map (map_zero _), diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [hε, Function.comp_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

end place

end ArtinGaloisProofs.a5y_x3cont2

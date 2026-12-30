import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.PeriodFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralMatrices
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerVectorSizeBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.SplitInversionFormula

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem qpos : (0 : ℝ) < x.q := zero_lt_one.trans ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q

theorem diag_ratio {d : Fin n → x.Kˣ} {e : ℕ}
    (hq : ∀ (i : Fin n) (hi : i.val + 1 < n), ‖((d i : x.K) / (d ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e)
    (i j : Fin n) : ‖((d i : x.K) / (d j : x.K))‖ ≤ (x.q : ℝ) ^ (e * n) := by
  have h : ∀ (l : ℕ) (hl : l < n), ‖((d ⟨0, by omega⟩ : x.K))‖ = (x.q : ℝ) ^ (e * l) * ‖((d ⟨l, hl⟩ : x.K))‖ := by
    intro l
    induction l with
    | zero => intro hl; simp
    | succ l ih =>
      intro hl
      have h1 := hq ⟨l, by omega⟩ hl
      rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 (Units.ne_zero _))] at h1
      rw [ih (by omega), h1, mul_add, mul_one, pow_add]; ring
  have hi := h i.val i.isLt
  have hj := h j.val j.isLt
  simp only [Fin.eta] at hi hj
  have h0 : (1 : ℝ) ≤ x.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q.le
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (Units.ne_zero _))]
  calc ‖(d i : x.K)‖ ≤ (x.q : ℝ) ^ (e * i.val) * ‖(d i : x.K)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h0)
    _ = (x.q : ℝ) ^ (e * j.val) * ‖(d j : x.K)‖ := hi.symm.trans hj
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h0 (Nat.mul_le_mul_left e j.isLt.le)) (norm_nonneg _)

theorem norm_entry_le_one_of_mem_maximalCompact {g : x.G n} (hg : g ∈ RamanujanSelberg.KO x.v n) : ∀ i j, ‖g.val i j‖ ≤ 1 := (mem_maximalCompact_iff_mem_integralGL.2 hg).1.1

theorem norm_det_eq_one_of_mem_maximalCompact₂ {g : x.G n} (hg : g ∈ RamanujanSelberg.KO x.v n) : ‖g.val.det‖ = 1 := (mem_maximalCompact_iff_mem_integralGL.2 hg).1.2

theorem conj_entries {t : x.G n} {d : Fin n → x.Kˣ} (ht : t.val = diagonal fun i => (d i : x.K)) (g : x.G n)
    (i j : Fin n) : (t * g * t⁻¹).val i j = (d i : x.K) / (d j : x.K) * g.val i j := by
  have hi : (t⁻¹).val = diagonal fun i => ((d i)⁻¹ : x.Kˣ).val := by
    have h : t.val * diagonal (fun i => ((d i)⁻¹ : x.Kˣ).val) = 1 := by
      rw [ht, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext l; simp
    calc (t⁻¹).val = (t⁻¹).val * (t.val * diagonal (fun i => ((d i)⁻¹ : x.Kˣ).val)) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [Units.val_mul, Units.val_mul, hi, ht, mul_diagonal, diagonal_mul, Units.val_inv_eq_inv_val]
  field_simp

theorem scalarMatrix_inv₂ (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n)⁻¹ = RamanujanSelberg.blockScalarDiagonal n z⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← scalarMatrix_map_mul, mul_inv_cancel, scalarMatrix_map_one])

theorem det_d1 {m : ℕ} (h : Matrix (Fin m) (Fin m) x.K) : (B4 h 0 0 1).det = h.det := by
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  simp only [borderedMatrix_last_last, borderedMatrix_last_castSucc, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, mul_one]
  rw [show (B4 h 0 0 1).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = h from by
    ext i j; simp [Fin.succAbove_last]]
  simp

theorem scalar_mul_mem_maximalCompact {z : x.Kˣ} (hz : ‖(z : x.K)‖ = 1) {k : x.G n} (hk : k ∈ IntegralPointsGL x n) :
    RamanujanSelberg.blockScalarDiagonal n z * k ∈ RamanujanSelberg.KO x.v n := by
  refine mem_maximalCompact_iff_mem_integralGL.1 ⟨⟨fun i j => ?_, ?_⟩, ⟨fun i j => ?_, ?_⟩⟩
  · rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
    exact hk.1.1 i j
  · rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, det_smul, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact hk.1.2
  · rw [_root_.mul_inv_rev, scalarMatrix_inv₂, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      norm_mul, Units.val_inv_eq_inv_val, norm_inv, hz, inv_one, one_mul]
    exact hk.2.1 i j
  · rw [_root_.mul_inv_rev, scalarMatrix_inv₂, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.mul_smul, Matrix.mul_one, det_smul,
      norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv, hz, inv_one, one_pow, one_mul]
    exact hk.2.2

theorem mem_maximalCompact_of_norm_det_bounds {κ : x.G n} (hκ : κ ∈ CenterMulIntegralPoints x n) (hn : 1 ≤ n) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ)
    (h1 : (x.q : ℝ) ^ (-(n : ℝ)) < ‖κ.val.det‖) (h2 : ‖κ.val.det‖ ≤ 1) : κ ∈ RamanujanSelberg.KO x.v n := by
  obtain ⟨z, k, hk, rfl⟩ := hκ
  have hd : ‖(RamanujanSelberg.blockScalarDiagonal n z * k : x.G n).val.det‖ = ‖(z : x.K)‖ ^ n := by
    rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, det_smul, norm_mul, norm_pow, hk.1.2, mul_one,
      Fintype.card_fin]
  rw [hd] at h1 h2
  refine scalar_mul_mem_maximalCompact ?_ hk
  have hz1 : ‖(z : x.K)‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2
  refine le_antisymm hz1 (not_lt.1 fun hlt => ?_)
  have h3 := (SymplecticTransfer.norm_lt_one_iff _).1 hlt
  have h4 : ‖(z : x.K)‖ ^ n ≤ ((x.q : ℝ)⁻¹) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) h3 n
  rw [Real.rpow_neg qpos.le, Real.rpow_natCast, ← inv_pow] at h1
  exact absurd h1 (not_lt.2 h4)

variable {m : ℕ}

theorem mem_maximalCompact_of_mirabolic {κ : x.G (m + 1)} (hκ : κ ∈ CenterMulIntegralPoints x (m + 1)) (h1 : κ.val (Fin.last m) (Fin.last m) = 1)
    (h2 : ∀ j, j ≠ Fin.last m → κ.val (Fin.last m) j = 0) : κ ∈ RamanujanSelberg.KO x.v (m + 1) := by
  obtain ⟨z, k, hk, rfl⟩ := hκ
  refine scalar_mul_mem_maximalCompact ?_ hk
  have h3 : ∑ j, (RamanujanSelberg.blockScalarDiagonal (m + 1) z * k).val (Fin.last m) j * ((RamanujanSelberg.blockScalarDiagonal (m + 1) z * k)⁻¹).val j (Fin.last m) = 1 := by
    rw [← Matrix.mul_apply, Units.mul_inv, one_apply_eq]
  rw [Finset.sum_eq_single (Fin.last m) (fun j _ hj => by rw [h2 j hj, zero_mul]) (by simp), h1, one_mul,
    _root_.mul_inv_rev, scalarMatrix_inv₂, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul] at h3
  rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at h1
  have a1 := congrArg norm h1
  have a2 := congrArg norm h3
  rw [norm_mul, norm_one] at a1 a2
  rw [Units.val_inv_eq_inv_val, norm_inv] at a2
  have hz := norm_pos_iff.2 (Units.ne_zero z)
  refine le_antisymm ?_ ?_
  · have := mul_le_of_le_one_right (inv_nonneg.2 hz.le) (hk.2.1 (Fin.last m) (Fin.last m))
    rw [a2] at this
    exact (one_le_inv₀ hz).1 this
  · have := mul_le_of_le_one_right hz.le (hk.1.1 (Fin.last m) (Fin.last m))
    rwa [a1] at this

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem D1_mul (h h' : Q.x.G m) : D1 Q (h * h') = D1 Q h * D1 Q h' := by
  refine Units.ext ?_
  show QL.d1 (h * h').val = QL.d1 h.val * QL.d1 h'.val
  rw [d1_eq, d1_eq, d1_eq, d1_mul, mulVec_zero, Units.val_mul]

theorem D1_one : D1 Q (1 : Q.x.G m) = 1 := by
  refine Units.ext ?_
  show QL.d1 (1 : Q.x.G m).val = 1
  rw [d1_eq, Units.val_one, borderedMatrix_one]

theorem D1_inv (h : Q.x.G m) : D1 Q h⁻¹ = (D1 Q h)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D1_mul, inv_mul_cancel, D1_one])

theorem D1_val (h : Q.x.G m) : (D1 Q h).val = B4 h.val 0 0 1 := by
  show QL.d1 h.val = _
  rw [d1_eq]

def dA (a : Fin m → ℤ) : Q.y.G m :=
  ⟨diagonal fun i => (Q.Dy.ϖ ^ a i).val, diagonal fun i => (Q.Dy.ϖ ^ (-a i)).val,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← Units.val_mul, ← _root_.zpow_add]; simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← Units.val_mul, ← _root_.zpow_add]; simp⟩

theorem norm_baseChange_entry_le_one {g : Q.y.G m} (hg : g ∈ RamanujanSelberg.KO Q.y.v m) (i j : Fin m) : ‖(Q.up g).val i j‖ ≤ 1 := by
  show ‖Q.e.f (g.val i j)‖ ≤ 1
  rw [phi_norm]; exact norm_entry_le_one_of_mem_maximalCompact hg i j

theorem supp_torus {d : Fin (m + 1) → Q.x.Kˣ} {t : Q.x.G (m + 1)} {e : ℕ}
    (ht : t.val = diagonal fun i => (d i : Q.x.K))
    (hq : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      ‖((d i : Q.x.K) / (d ⟨i.val + 1, hi⟩ : Q.x.K))‖ = (Q.x.q : ℝ) ^ e)
    {h : Q.y.G m} {u : Q.x.G (m + 1)} (hu : IsUpperUnitriangularLocal u) (hz : t⁻¹ * u * D1 Q (Q.up h) * t ∈ CenterMulIntegralPoints Q.x (m + 1)) :
    t⁻¹ * u * D1 Q (Q.up h) * t ∈ RamanujanSelberg.KO Q.x.v (m + 1) ∧
    ∀ (a : Fin m → ℤ) (k : Q.y.G m), k ∈ RamanujanSelberg.KO Q.y.v m → h = dA Q a * k →
      (∏ i, ((Q.y.q : ℝ)⁻¹) ^ a i) = 1 ∧ ∀ i, (Q.y.q : ℝ) ^ a i ≤ (Q.x.q : ℝ) ^ (e * (m + 1)) := by
  set g := D1 Q (Q.up h) with hg
  set κ := t⁻¹ * u * g * t with hκ
  have hc : u * g = t * κ * t⁻¹ := by rw [hκ]; group
  have hulast : ∀ j, j ≠ Fin.last m → u.val (Fin.last m) j = 0 := fun j hj =>
    hu.1 (show id j < id (Fin.last m) from lt_of_le_of_ne (Fin.le_last _) hj)
  have hrow : ∀ j, (u * g).val (Fin.last m) j = g.val (Fin.last m) j := fun j => by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m) (fun l _ hl => by rw [hulast l hl, zero_mul]) (by simp),
      hu.2 (Fin.last m), one_mul]
  have hd0 : ∀ i, (d i : Q.x.K) ≠ 0 := fun i => Units.ne_zero _
  have hκ1 : κ.val (Fin.last m) (Fin.last m) = 1 := by
    have h1 := hrow (Fin.last m)
    rw [hc, conj_entries ht, div_self (hd0 _), one_mul, hg, D1_val, borderedMatrix_last_last] at h1
    exact h1
  have hκ2 : ∀ j, j ≠ Fin.last m → κ.val (Fin.last m) j = 0 := fun j hj => by
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    have h1 := hrow j'.castSucc
    rw [hc, conj_entries ht, hg, D1_val, borderedMatrix_last_castSucc] at h1
    exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero (hd0 _) (hd0 _))
  have hko := mem_maximalCompact_of_mirabolic hz hκ1 hκ2
  refine ⟨hko, fun a k hk he => ?_⟩
  have hup : g = D1 Q (Q.up (dA Q a)) * D1 Q (Q.up k) := by rw [hg, he, up_mul, D1_mul]
  have hϖ : ∀ i, ‖(Q.Dy.ϖ ^ a i).val‖ = ((Q.y.q : ℝ)⁻¹) ^ a i := fun i => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' Q.Dy.unif]
  refine ⟨?_, fun i => ?_⟩
  · have hgd : ‖g.val.det‖ = 1 := by
      have hud : u.val.det = 1 := by
        rw [det_of_isUpperTriangular hu.1]; exact Finset.prod_eq_one fun i _ => hu.2 i
      have h1 : (u * g).val.det = (t * κ * t⁻¹).val.det := by rw [hc]
      rw [Units.val_mul, det_mul, hud, one_mul] at h1
      rw [h1, Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul]
      exact norm_det_eq_one_of_mem_maximalCompact₂ hko
    have h2 : g.val.det = (Q.up h).val.det := by rw [hg, D1_val, det_d1]
    rw [h2] at hgd
    have h3 : ‖(Q.up h).val.det‖ = ‖h.val.det‖ := by
      show ‖((h.val).map Q.e.f).det‖ = _
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, phi_norm]
    rw [h3, he, Units.val_mul, det_mul, norm_mul, norm_det_eq_one_of_mem_maximalCompact₂ hk, mul_one] at hgd
    rw [← hgd]
    show _ = ‖(diagonal fun i => (Q.Dy.ϖ ^ a i).val).det‖
    rw [det_diagonal, norm_prod]
    exact Finset.prod_congr rfl fun i _ => (hϖ i).symm
  · have hinv : D1 Q (Q.up k) * (u * g)⁻¹ = D1 Q (Q.up (dA Q a)⁻¹) * u⁻¹ := by
      rw [up_inv, D1_inv, hup]; group
    have hM : ∀ r s, ‖((u * g)⁻¹).val r s‖ ≤ (Q.x.q : ℝ) ^ (e * (m + 1)) := fun r s => by
      rw [hc, show (t * κ * t⁻¹)⁻¹ = t * κ⁻¹ * t⁻¹ by group, conj_entries ht, norm_mul]
      exact (mul_le_mul (diag_ratio hq r s) (norm_entry_le_one_of_mem_maximalCompact (inv_mem hko) r s) (norm_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have hK : ∀ r s, ‖(D1 Q (Q.up k)).val r s‖ ≤ 1 := fun r s => by
      rw [D1_val]
      cases r using Fin.lastCases <;> cases s using Fin.lastCases <;> simp [norm_baseChange_entry_le_one Q hk]
    have hle : ‖(D1 Q (Q.up k) * (u * g)⁻¹).val i.castSucc i.castSucc‖ ≤ (Q.x.q : ℝ) ^ (e * (m + 1)) := by
      rw [Units.val_mul, Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (hK _ _) (hM _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiag : (D1 Q (Q.up (dA Q a)⁻¹)).val = B4 (diagonal fun i => Q.e.f (Q.Dy.ϖ ^ (-a i)).val) 0 0 1 := by
      rw [D1_val]
      congr 1
      show ((dA Q a)⁻¹).val.map Q.e.f = _
      exact diagonal_map (map_zero _)
    have hui : (u⁻¹).val i.castSucc i.castSucc = 1 := by
      have hti : (u⁻¹).val.BlockTriangular id := by
        haveI : Invertible u.val := u.invertible
        rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hu.1
      have h1 := congrFun (congrFun (Units.inv_mul u) i.castSucc) i.castSucc
      rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc (fun l _ hl => ?_) (by simp), hu.2, mul_one,
        one_apply_eq] at h1
      · exact h1
      · rcases lt_or_gt_of_ne hl with hl | hl
        · rw [hti (show id l < id i.castSucc from hl), zero_mul]
        · rw [hu.1 (show id i.castSucc < id l from hl), mul_zero]
    rw [hinv, Units.val_mul, hdiag, Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single i
      (fun l _ hl => by simp [Ne.symm hl]) (by simp)] at hle
    simp only [borderedMatrix_castSucc_last, borderedMatrix_castSucc_castSucc, diagonal_apply_eq, Pi.zero_apply, zero_mul, add_zero, hui, mul_one, phi_norm] at hle
    rwa [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' Q.Dy.unif, _root_.inv_zpow', neg_neg] at hle

end ArtinGaloisProofs.WhittakerVectorSizeBound

import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

theorem memI {g : GLv (Fin n) v} : g ∈ AutomorphicRepresentationsGL.Iw v n ↔
    (∀ r c, ‖g.val r c‖ ≤ 1) ∧ ‖g.val.det‖ = 1 ∧ ∀ r c, c < r → ‖g.val r c‖ < 1 := by
  rw [mem_I, IsIwahoriElement₂, mem_integralGL_iff_norm_det, and_assoc]; rfl
theorem diagonal_conj_val (s : Fin n → (Fv K v)ˣ) (g : GLv (Fin n) v) (r c) :
    (dg s * g * (dg s)⁻¹).val r c = (s r).val * g.val r c * ((s c)⁻¹).val := by
  rw [← diagonalGL_inv₃, Units.val_mul, Units.val_mul, diagonalGL_val, diagonalGL_val, mul_diagonal, diagonal_mul]; rfl
theorem diagonal_conj_det (s : Fin n → (Fv K v)ˣ) (g : GLv (Fin n) v) : (dg s * g * (dg s)⁻¹).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj _ _
theorem cjI (s : Fin n → (Fv K v)ˣ) (g : GLv (Fin n) v) : dg s * g * (dg s)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n ↔
    (∀ r c, ‖(s r).val‖ * ‖g.val r c‖ * ‖(s c).val‖⁻¹ ≤ 1) ∧ ‖g.val.det‖ = 1 ∧
      ∀ r c, c < r → ‖(s r).val‖ * ‖g.val r c‖ * ‖(s c).val‖⁻¹ < 1 := by
  rw [memI, diagonal_conj_det]; simp only [diagonal_conj_val, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
theorem diagonal_conj_mem_iwahori (s : Fin n → (Fv K v)ˣ) {g : GLv (Fin n) v} (hg : g ∈ AutomorphicRepresentationsGL.Iw v n)
    (h : ∀ r c, g.val r c ≠ 0 → ‖(s r).val‖ ≤ ‖(s c).val‖) : dg s * g * (dg s)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  obtain ⟨h1, h2, h3⟩ := memI.1 hg
  have key : ∀ r c, ‖(s r).val‖ * ‖g.val r c‖ * ‖(s c).val‖⁻¹ ≤ ‖g.val r c‖ := fun r c => by
    by_cases e : g.val r c = 0
    · simp [e]
    have p : 0 < ‖(s c).val‖ := norm_pos_iff.2 (s c).ne_zero
    rw [mul_comm ‖(s r).val‖, mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one p).2 (h r c e))
  exact (cjI s g).2 ⟨fun r c => (key r c).trans (h1 r c), h2, fun r c e => (key r c).trans_lt (h3 r c e)⟩
section th
variable (σ : Fv K v ≃+* Fv K v)
abbrev th : GLv (Fin n) v →* GLv (Fin n) v := GeneralLinearGroup.map σ.toRingHom
theorem th_val (g : GLv (Fin n) v) (r c) : (th σ g).val r c = σ (g.val r c) := rfl
theorem th_det (g : GLv (Fin n) v) : (th σ g).val.det = σ g.val.det := by
  exact (RingHom.map_det σ.toRingHom g.val).symm
theorem th_symm (g : GLv (Fin n) v) : th σ.symm (th σ g) = g := Units.ext <| Matrix.ext fun r c => by
  simp [th_val]
theorem th_symm' (g : GLv (Fin n) v) : th σ (th σ.symm g) = g := Units.ext <| Matrix.ext fun r c => by
  simp [th_val]
variable {σ} (hσ : ∀ x, ‖σ x‖ = ‖x‖)
include hσ
theorem diagonal_conj_galois_mem_iwahori_iff (s : Fin n → (Fv K v)ˣ) (g : GLv (Fin n) v) :
    dg s * th σ g * (dg s)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n ↔ dg s * g * (dg s)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  simp only [cjI, th_val, th_det, hσ]
theorem th_I (g : GLv (Fin n) v) : th σ g ∈ AutomorphicRepresentationsGL.Iw v n ↔ g ∈ AutomorphicRepresentationsGL.Iw v n := by
  simpa using diagonal_conj_galois_mem_iwahori_iff hσ 1 g
theorem th_cont : Continuous (th σ : GLv (Fin n) v → GLv (Fin n) v) :=
  glMap_cont (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
end th

def up (v : Pl K) (b : Fin n → ℤ) (k : ℤ) : Fin n → (Fv K v)ˣ := fun i => unif v ^ (k * b i)
def Hf (v : Pl K) (b : Fin n → ℤ) (k : ℤ) : Subgroup (GLv (Fin n) v) :=
  AutomorphicRepresentationsGL.Iw v n ⊓ (AutomorphicRepresentationsGL.Iw v n).comap (MulAut.conj (dg (up v b k))).toMonoidHom
theorem mem_Hf {b : Fin n → ℤ} {k : ℤ} {g : GLv (Fin n) v} :
    g ∈ Hf v b k ↔ g ∈ AutomorphicRepresentationsGL.Iw v n ∧ dg (up v b k) * g * (dg (up v b k))⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  simp [Hf, MulAut.conj_apply]
theorem up_add (b : Fin n → ℤ) (k l : ℤ) : dg (up v b (k + l)) = dg (up v b k) * dg (up v b l) := by
  rw [← diagonalGL_mul₂]; congr 1; funext i; simp only [up, Pi.mul_apply, ← _root_.zpow_add, add_mul]
theorem up_zero (b : Fin n → ℤ) : dg (up v b 0) = 1 := by
  rw [← diagonalGL_one₃]; congr 1; funext i; simp [up]
theorem diagonalGL_comm₃ (s s' : Fin n → (Fv K v)ˣ) : dg s * dg s' = dg s' * dg s := by
  rw [← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]
theorem Hf_zero (b : Fin n → ℤ) {g : GLv (Fin n) v} : g ∈ Hf v b 0 ↔ g ∈ AutomorphicRepresentationsGL.Iw v n := by
  rw [mem_Hf, up_zero]; simp
theorem fac_up (b : Fin n → ℤ) (k : ℤ) (g : GLv (Fin n) v) (r c) :
    ‖(up v b k r).val‖ * ‖g.val r c‖ * ‖(up v b k c).val‖⁻¹ = qv v ^ (k * (b c - b r)) * ‖g.val r c‖ := by
  have q0 : qv v ≠ 0 := (residueCard_pos₃ v).ne'
  rw [up, up, norm_unif_zpow, norm_unif_zpow, ← _root_.zpow_neg, mul_right_comm, ← zpow_add₀ q0]
  congr 2; ring
variable {b : Fin n → ℤ}
theorem memHf_lo (hb : StrictAnti b) {k : ℤ} (hk : 0 ≤ k) {g : GLv (Fin n) v} :
    g ∈ Hf v b k ↔ g ∈ AutomorphicRepresentationsGL.Iw v n ∧ ∀ r c, c < r → qv v ^ (k * (b c - b r)) * ‖g.val r c‖ < 1 := by
  rw [mem_Hf, cjI]; simp only [fac_up]
  refine ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, ⟨fun r c => ?_, (memI.1 h.1).2.1, h.2⟩⟩⟩
  rcases lt_or_ge c r with e | e
  · exact (h.2 r c e).le
  · have : k * (b c - b r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk (by linarith [hb.antitone e])
    exact mul_le_one₀ (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le this) (norm_nonneg _) ((memI.1 h.1).1 r c)
theorem memHf_up (hb : StrictAnti b) {k : ℤ} (hk : k ≤ 0) {g : GLv (Fin n) v} :
    g ∈ Hf v b k ↔ g ∈ AutomorphicRepresentationsGL.Iw v n ∧ ∀ r c, r < c → qv v ^ (k * (b c - b r)) * ‖g.val r c‖ ≤ 1 := by
  rw [mem_Hf, cjI]; simp only [fac_up]
  have le : ∀ r c, c ≤ r → qv v ^ (k * (b c - b r)) ≤ 1 := fun r c e =>
    zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (mul_nonpos_of_nonpos_of_nonneg hk (by linarith [hb.antitone e]))
  refine ⟨fun h => ⟨h.1, fun r c e => h.2.1 r c⟩, fun h => ⟨h.1, ⟨fun r c => ?_, (memI.1 h.1).2.1, fun r c e =>
    (mul_le_of_le_one_left (norm_nonneg _) (le r c e.le)).trans_lt ((memI.1 h.1).2.2 r c e)⟩⟩⟩
  rcases lt_or_ge r c with e | e
  · exact h.2 r c e
  · exact mul_le_one₀ (le r c e) (norm_nonneg _) ((memI.1 h.1).1 r c)
theorem Hf_mono_lo (hb : StrictAnti b) {k : ℤ} (hk : 0 ≤ k) : Hf v b (k + 1) ≤ Hf v b k := fun g h => by
  rw [memHf_lo hb (by omega)] at h; rw [memHf_lo hb hk]
  refine ⟨h.1, fun r c e => lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h.2 r c e)⟩
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb e])
theorem Hf_mono_up (hb : StrictAnti b) {k : ℤ} (hk : k ≤ 0) : Hf v b (k - 1) ≤ Hf v b k := fun g h => by
  rw [memHf_up hb (by omega)] at h; rw [memHf_up hb hk]
  refine ⟨h.1, fun r c e => le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h.2 r c e)⟩
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb e])
theorem small {x : Fv K v} (h : ∀ k : ℕ, qv v ^ (k : ℤ) * ‖x‖ ≤ 1) : x = 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) (inv_residueCard_lt_one₂ v)
  have := h k
  rw [zpow_natCast] at this
  rw [inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos (residueCard_pos₃ v) k)] at hk
  linarith
theorem Hf_lo (hb : StrictAnti b) {g : GLv (Fin n) v} (h : ∀ k : ℕ, g ∈ Hf v b k) : ∀ r c, c < r → g.val r c = 0 :=
  fun r c e => small fun k => by
    have := ((memHf_lo hb (Int.natCast_nonneg k)).1 (h k)).2 r c e
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans this.le
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb e, Int.natCast_nonneg k])
theorem Hf_up (hb : StrictAnti b) {g : GLv (Fin n) v} (h : ∀ k : ℕ, g ∈ Hf v b (-k)) : ∀ r c, r < c → g.val r c = 0 :=
  fun r c e => small fun k => by
    have := ((memHf_up hb (by simp)).1 (h k)).2 r c e
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans this
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb e, Int.natCast_nonneg k])
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

variable {b : Fin n → ℤ}
theorem roI {g : GLv (Fin n) v} (h : g ∈ AutomorphicRepresentationsGL.Iw v n) (a : Fin n) :
    ∃ m ∈ AutomorphicRepresentationsGL.Iw v n, m.val = 1 - RowOperationMatrix g a fun j => mu n a < mu n j :=
  uni _ (RO_mul_self_eq_zero (lt_irrefl _))
    (fun i j => by simp only [RowOperationMatrix, of_apply]; split_ifs <;> simp [norm_diag_eq_one_of_mem_iwahori₂ h, (mem_integralGLSubgroup.1 (I_le h)).1 a j])
    fun i j e => by
      simp only [RowOperationMatrix, of_apply]; split_ifs with x <;> simp only [norm_zero, one_pos, norm_div, norm_diag_eq_one_of_mem_iwahori₂ h, div_one]
      exact (mem_I.1 h).2 _ _ (x ▸ e)
theorem exists_row_operation_mem_filtration {k : ℤ} {g : GLv (Fin n) v} (h : g ∈ Hf v b k) (a : Fin n) :
    ∃ m ∈ Hf v b k, m.val = 1 - RowOperationMatrix g a fun j => mu n a < mu n j := by
  rw [mem_Hf] at h
  obtain ⟨m, hm, e⟩ := roI h.1 a
  obtain ⟨m', hm', e'⟩ := roI h.2 a
  refine ⟨m, mem_Hf.2 ⟨hm, ?_⟩, e⟩
  convert hm' using 1
  have d := (norm_diag_eq_one_of_mem_iwahori₂ h.1 a)
  have d0 : g.val a a ≠ 0 := fun z => by simp [z] at d
  refine Units.ext (Matrix.ext fun r c => ?_)
  rw [diagonal_conj_val, e, e']
  simp only [RowOperationMatrix, Matrix.sub_apply, of_apply, diagonal_conj_val, one_apply]
  split_ifs <;> subst_vars <;> simp_all; field_simp
theorem elimHf {k : ℤ} {i : GLv (Fin n) v} (h : i ∈ Hf v b k) :
    ∃ m ∈ Hf v b k, m ∈ unipotentRadicalGL (-mu n) (Fv K v) ∧ i * m ∈ weightParabolicGL v (mu n) :=
  elim (fun g h a => norm_pos_iff.1 (by simp [norm_diag_eq_one_of_mem_iwahori₂ (mem_Hf.1 h).1])) mu_inj (fun g h a => exists_row_operation_mem_filtration h a) h

theorem norm_up (b : Fin n → ℤ) (k : ℤ) (r) : ‖(up v b k r).val‖ = qv v ^ (-(k * b r)) := norm_unif_zpow v _
theorem norm_up_inv (b : Fin n → ℤ) (k : ℤ) (r) : ‖((up v b k)⁻¹ r).val‖ = qv v ^ (k * b r) := by
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, norm_up, _root_.zpow_neg, inv_inv]
theorem up_neg (b : Fin n → ℤ) (k : ℤ) : dg (up v b (-k)) = (dg (up v b k))⁻¹ := by
  rw [← diagonalGL_inv₃]; congr 1; funext i; simp [up, neg_mul, _root_.zpow_neg]
theorem diagonalGL_mem_parabolic (s : Fin n → (Fv K v)ˣ) : dg s ∈ weightParabolicGL v (mu n) := fun r c e => by
  rw [diagonalGL_val, diagonal_apply_ne]; intro h; subst h; exact lt_irrefl _ e
theorem diagonal_conj_mem_parabolic (s : Fin n → (Fv K v)ˣ) {g : GLv (Fin n) v} (h : g ∈ weightParabolicGL v (mu n)) : dg s * g * (dg s)⁻¹ ∈ weightParabolicGL v (mu n) :=
  fun r c e => by rw [diagonal_conj_val, h r c e]; simp
theorem th_par (σ : Fv K v ≃+* Fv K v) {g : GLv (Fin n) v} (h : g ∈ weightParabolicGL v (mu n)) : th σ g ∈ weightParabolicGL v (mu n) :=
  fun r c e => by rw [th_val, h r c e, map_zero]
theorem par_ne {g : GLv (Fin n) v} (h : g ∈ weightParabolicGL v (mu n)) {r c} (e : g.val r c ≠ 0) : r ≤ c := by
  by_contra l; exact e (h r c (by simp [mu]; omega))
theorem rad_ne {g : GLv (Fin n) v} (h : g ∈ unipotentRadicalGL (-mu n) (Fv K v)) {r c} (e : g.val r c ≠ 0) : c ≤ r := by
  by_contra l; push Not at l
  exact e ((mem_unipotentRadicalGL.1 h r c (by simp [mu]; omega)).trans (one_apply_ne l.ne))
variable {σ : Fv K v ≃+* Fv K v} (hσ : ∀ x, ‖σ x‖ = ‖x‖)
include hσ
theorem symm_norm : ∀ x, ‖σ.symm x‖ = ‖x‖ := fun x => by rw [← hσ, σ.apply_symm_apply]
theorem step1 (hb : StrictAnti b) (k : ℕ) {i : GLv (Fin n) v} (hi : i ∈ Hf v b k) :
    ∃ P ∈ AutomorphicRepresentationsGL.Iw v n, ∃ i' ∈ Hf v b (k + 1), th σ P * (dg (up v b 1) * i) * P⁻¹ = dg (up v b 1) * i' := by
  obtain ⟨m, hm, hr, hp⟩ := elimHf hi
  have hmi := inv_mem hm
  refine ⟨m⁻¹, (mem_Hf.1 hmi).1, (dg (up v b 1))⁻¹ * th σ m⁻¹ * dg (up v b 1) * (i * m), mem_Hf.2 ⟨?_, ?_⟩, by group⟩
  · refine mul_mem ?_ (mem_Hf.1 (mul_mem hi hm)).1
    have := diagonal_conj_mem_iwahori (up v b 1)⁻¹ ((th_I hσ _).2 (mem_Hf.1 hmi).1) fun r c e => by
      rw [norm_up_inv, norm_up_inv]
      have l := rad_ne (inv_mem hr) (fun z => e (by rw [th_val, z, map_zero]))
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by simpa using hb.antitone l)
    rwa [diagonalGL_inv₃, inv_inv] at this
  · have hD : dg (up v b ((k : ℤ) + 1)) = dg (up v b k) * dg (up v b 1) := by
      rw [← up_add]
    have E : dg (up v b ((k : ℤ) + 1)) * ((dg (up v b 1))⁻¹ * th σ m⁻¹ * dg (up v b 1) * (i * m)) *
        (dg (up v b ((k : ℤ) + 1)))⁻¹ = (dg (up v b k) * th σ m⁻¹ * (dg (up v b k))⁻¹) *
        (dg (up v b ((k : ℤ) + 1)) * (i * m) * (dg (up v b ((k : ℤ) + 1)))⁻¹) := by rw [hD]; group
    rw [E]
    refine mul_mem ((diagonal_conj_galois_mem_iwahori_iff hσ _ _).2 (mem_Hf.1 hmi).2) (diagonal_conj_mem_iwahori _ (mem_Hf.1 (mul_mem hi hm)).1 fun r c e => ?_)
    rw [norm_up, norm_up]
    have l := par_ne hp e
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb.antitone l])

theorem step2 (hb : StrictAnti b) (k : ℕ) {c : GLv (Fin n) v} (hc : c ∈ Hf v b (-k)) (hu : c ∈ weightParabolicGL v (mu n)) :
    ∃ P ∈ AutomorphicRepresentationsGL.Iw v n, ∃ c' ∈ Hf v b (-((k : ℤ) + 1)), c' ∈ weightParabolicGL v (mu n) ∧
      th σ P * (c * dg (up v b 1)) * P⁻¹ = c' * dg (up v b 1) := by
  have cI := (mem_Hf.1 hc).1
  have d0 : ∀ i, c.val i i ≠ 0 := fun i z => by simpa [z] using norm_diag_eq_one_of_mem_iwahori₂ cI i
  set dd : GLv (Fin n) v := dg fun i => Units.mk0 _ (d0 i)
  have ddI : dd ∈ AutomorphicRepresentationsGL.Iw v n := dg_mem_iwahori_of_norm_eq_one fun i => norm_diag_eq_one_of_mem_iwahori₂ cI i
  set nn := c * dd⁻¹
  have nnI : nn ∈ AutomorphicRepresentationsGL.Iw v n := mul_mem cI (inv_mem ddI)
  have hs := symm_norm hσ
  set Y := th σ.symm nn
  have YI : Y ∈ AutomorphicRepresentationsGL.Iw v n := (th_I hs _).2 nnI
  have Yp : Y ∈ weightParabolicGL v (mu n) := th_par _ (mul_mem hu (inv_mem (diagonalGL_mem_parabolic _)))
  refine ⟨Y⁻¹, inv_mem YI, dd * (dg (up v b 1) * Y * (dg (up v b 1))⁻¹), mem_Hf.2 ⟨?_, ?_⟩,
    mul_mem (diagonalGL_mem_parabolic _) (diagonal_conj_mem_parabolic _ Yp), ?_⟩
  · exact mul_mem ddI (diagonal_conj_mem_iwahori _ YI fun r c e => by
      rw [norm_up, norm_up]
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb.antitone (par_ne Yp e)]))
  · have hD : dg (up v b (-((k : ℤ) + 1))) = dg (up v b (-k)) * (dg (up v b 1))⁻¹ := by
      rw [← up_neg, ← up_add]; ring_nf
    have c1 : dg (up v b (-((k : ℤ) + 1))) * dd = dd * dg (up v b (-((k : ℤ) + 1))) := diagonalGL_comm₃ _ _
    have c2 : dg (up v b (-(k : ℤ))) * dd = dd * dg (up v b (-(k : ℤ))) := diagonalGL_comm₃ _ _
    have E : dg (up v b (-((k : ℤ) + 1))) * (dd * (dg (up v b 1) * Y * (dg (up v b 1))⁻¹)) *
        (dg (up v b (-((k : ℤ) + 1))))⁻¹ = dd * (dg (up v b (-k)) * Y * (dg (up v b (-k)))⁻¹) := by
      rw [← mul_assoc, c1, hD]; group
    rw [E]
    refine mul_mem ddI ((diagonal_conj_galois_mem_iwahori_iff hs _ _).2 ?_)
    have E' : dg (up v b (-(k : ℤ))) * nn * (dg (up v b (-(k : ℤ))))⁻¹ =
        (dg (up v b (-(k : ℤ))) * c * (dg (up v b (-(k : ℤ))))⁻¹) * dd⁻¹ := by
      have c3 : dd⁻¹ * (dg (up v b (-(k : ℤ))))⁻¹ = (dg (up v b (-(k : ℤ))))⁻¹ * dd⁻¹ := by
        rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, c2]
      calc _ = dg (up v b (-(k : ℤ))) * c * (dd⁻¹ * (dg (up v b (-(k : ℤ))))⁻¹) := by simp only [nn]; group
        _ = _ := by rw [c3]; group
    rw [E']; exact mul_mem (mem_Hf.1 hc).2 (inv_mem ddI)
  · have : th σ Y⁻¹ = nn⁻¹ := by rw [map_inv, th_symm']
    rw [this]; simp only [nn]; group
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

variable {b : Fin n → ℤ}
theorem Hf_closed (b : Fin n → ℤ) (k : ℤ) : IsClosed (Hf v b k : Set (GLv (Fin n) v)) := by
  refine Subgroup.isClosed_of_isOpen _ ?_
  rw [Hf, Subgroup.coe_inf, Subgroup.coe_comap]
  exact I_open.inter (I_open.preimage ((continuous_const.mul continuous_id).mul continuous_const))
theorem par_closed : IsClosed (weightParabolicGL v (mu n) : Set (GLv (Fin n) v)) := by
  have : (weightParabolicGL v (mu n) : Set (GLv (Fin n) v)) = ⋂ r, ⋂ c, {g | mu n r < mu n c → g.val r c = 0} := by
    ext g; simp [weightParabolicGL]
  rw [this]
  refine isClosed_iInter fun r => isClosed_iInter fun c => ?_
  by_cases h : mu n r < mu n c
  · simpa [h] using isClosed_eq (gl_entry_cont r c) continuous_const
  · simp [h]
theorem th_refl (g : GLv (Fin n) v) : th (RingEquiv.refl (Fv K v)) g = g := Units.ext (Matrix.ext fun _ _ => rfl)
variable {σ : Fv K v ≃+* Fv K v} (hσ : ∀ x, ‖σ x‖ = ‖x‖)
include hσ
theorem stage1 (hb : StrictAnti b) {M : GLv (Fin n) v} {i : GLv (Fin n) v} (hi : i ∈ AutomorphicRepresentationsGL.Iw v n)
    (hM : M = dg (up v b 1) * i) :
    ∃ P ∈ AutomorphicRepresentationsGL.Iw v n, ∃ c ∈ AutomorphicRepresentationsGL.Iw v n, c ∈ weightParabolicGL v (mu n) ∧ th σ P * M * P⁻¹ = dg (up v b 1) * c := by
  set f : GLv (Fin n) v → GLv (Fin n) v := fun P => (dg (up v b 1))⁻¹ * (th σ P * M * P⁻¹)
  have hf : Continuous f := continuous_const.mul (((th_cont hσ).mul continuous_const).mul continuous_inv)
  set S : ℕ → Set (GLv (Fin n) v) := fun k => {P | P ∈ AutomorphicRepresentationsGL.Iw v n ∧ f P ∈ Hf v b k}
  have ne : ∀ k, (S k).Nonempty := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by simp [f, hM, Hf_zero, hi]⟩
    | succ k ih =>
      obtain ⟨P, hP, hk⟩ := ih
      obtain ⟨Q, hQ, i', hi', e⟩ := step1 hσ hb k hk
      refine ⟨Q * P, mul_mem hQ hP, ?_⟩
      have : f (Q * P) = i' := by
        rw [← mul_right_inj (dg (up v b 1)), ← e]; simp only [f, map_mul, mul_inv_cancel_left]; group
      simp only [Set.mem_setOf_eq, this]; exact_mod_cast hi'
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k P h => ⟨h.1, Hf_mono_lo hb (Int.natCast_nonneg k) (by exact_mod_cast h.2)⟩) ne
    (I_cpt.of_isClosed_subset ((Subgroup.isClosed_of_isOpen _ I_open).inter ((Hf_closed b _).preimage hf))
      fun _ h => h.1)
    fun k => (Subgroup.isClosed_of_isOpen _ I_open).inter ((Hf_closed b _).preimage hf)
  simp only [Set.mem_iInter] at hP
  refine ⟨P, (hP 0).1, f P, (Hf_zero b).1 (hP 0).2, fun r c e => Hf_lo hb (fun k => (hP k).2) r c ?_, by simp [f]⟩
  simp [mu] at e; omega
theorem stage2 (hb : StrictAnti b) {U c : GLv (Fin n) v} (hc : c ∈ AutomorphicRepresentationsGL.Iw v n) (hu : c ∈ weightParabolicGL v (mu n))
    (hU : U = c * dg (up v b 1)) :
    ∃ P ∈ AutomorphicRepresentationsGL.Iw v n, ∃ D ∈ AutomorphicRepresentationsGL.Iw v n, (∀ r c, r ≠ c → D.val r c = 0) ∧ th σ P * U * P⁻¹ = D * dg (up v b 1) := by
  set f : GLv (Fin n) v → GLv (Fin n) v := fun P => th σ P * U * P⁻¹ * (dg (up v b 1))⁻¹
  have hf : Continuous f := (((th_cont hσ).mul continuous_const).mul continuous_inv).mul continuous_const
  set S : ℕ → Set (GLv (Fin n) v) := fun k => {P | P ∈ AutomorphicRepresentationsGL.Iw v n ∧ f P ∈ Hf v b (-k) ∧ f P ∈ weightParabolicGL v (mu n)}
  have cl : ∀ k, IsClosed (S k) := fun k => (Subgroup.isClosed_of_isOpen _ I_open).inter
    (((Hf_closed b _).preimage hf).inter (par_closed.preimage hf))
  have ne : ∀ k, (S k).Nonempty := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by simp [f, hU, Hf_zero, hc], by simpa [f, hU] using hu⟩
    | succ k ih =>
      obtain ⟨P, hP, hk, hp⟩ := ih
      obtain ⟨Q, hQ, c', hc', hp', e⟩ := step2 hσ hb k hk hp
      refine ⟨Q * P, mul_mem hQ hP, ?_⟩
      have : f (Q * P) = c' := by
        rw [← mul_left_inj (dg (up v b 1)), ← e]; simp only [f, map_mul]; group
      simp only [Set.mem_setOf_eq, this]; exact ⟨by push_cast; exact hc', hp'⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k P h => ⟨h.1, Hf_mono_up hb (by simp) (by
      have := h.2.1; rwa [show -((k + 1 : ℕ) : ℤ) = -↑k - 1 by push_cast; ring] at this), h.2.2⟩) ne
    (I_cpt.of_isClosed_subset (cl 0) fun _ h => h.1) cl
  simp only [Set.mem_iInter] at hP
  refine ⟨P, (hP 0).1, f P, (Hf_zero b).1 (by simpa using (hP 0).2.1), fun r c e => ?_, by simp [f]⟩
  rcases lt_or_gt_of_ne e with l | l
  · exact Hf_up hb (fun k => (hP k).2.1) r c l
  · exact (hP 0).2.2 r c (by simp [mu]; omega)
theorem iwahori_twisted_contraction (hb : StrictAnti b) {g : GLv (Fin n) v} {a a' : GLv (Fin n) v} (ha : a ∈ AutomorphicRepresentationsGL.Iw v n)
    (ha' : a' ∈ AutomorphicRepresentationsGL.Iw v n) (hg : g = a * dg (up v b 1) * a') :
    ∃ P ∈ AutomorphicRepresentationsGL.Iw v n, ∃ D ∈ AutomorphicRepresentationsGL.Iw v n, (∀ r c, r ≠ c → D.val r c = 0) ∧ th σ P * g * P⁻¹ = D * dg (up v b 1) := by
  have hs := symm_norm hσ
  have aI : th σ.symm a ∈ AutomorphicRepresentationsGL.Iw v n := (th_I hs _).2 ha
  obtain ⟨P₁, h₁, c, hc, hcp, e₁⟩ := stage1 hσ hb (mul_mem ha' aI) rfl
  obtain ⟨P₂, h₂, D, hD, hdg, e₂⟩ := stage2 hσ hb (c := dg (up v b 1) * c * (dg (up v b 1))⁻¹)
    (diagonal_conj_mem_iwahori _ hc fun r c e => by
      rw [norm_up, norm_up]
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by nlinarith [hb.antitone (par_ne hcp e)]))
    (diagonal_conj_mem_parabolic _ hcp) (U := dg (up v b 1) * c) (by group)
  refine ⟨P₂ * P₁ * (th σ.symm a)⁻¹, mul_mem (mul_mem h₂ h₁) (inv_mem aI), D, hD, hdg, ?_⟩
  rw [← e₂, ← e₁, hg]; simp only [map_mul, map_inv, th_symm']; group
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw

section diag
variable {k : Type} [Field k] {n : ℕ}
def IsDiagonalGL₂ (g : GL (Fin n) k) : Prop := ∀ r c, r ≠ c → g.val r c = 0
theorem IsDiagonalGL₂.eq {g : GL (Fin n) k} (h : IsDiagonalGL₂ g) : g.val = diagonal fun i => g.val i i := Matrix.ext fun r c => by
  by_cases e : r = c
  · subst e; simp
  · rw [h r c e, diagonal_apply_ne _ e]
theorem IsDiagonalGL₂.mul_apply {g g' : GL (Fin n) k} (h : IsDiagonalGL₂ g) (h' : IsDiagonalGL₂ g') (i) : (g * g').val i i = g.val i i * g'.val i i := by
  rw [Units.val_mul, h.eq, h'.eq]; simp
theorem IsDiagonalGL₂.mul {g g' : GL (Fin n) k} (h : IsDiagonalGL₂ g) (h' : IsDiagonalGL₂ g') : IsDiagonalGL₂ (g * g') := fun r c e => by
  rw [Units.val_mul, h.eq, h'.eq, diagonal_mul_diagonal, diagonal_apply_ne _ e]
theorem IsDiagonalGL₂.comm {g g' : GL (Fin n) k} (h : IsDiagonalGL₂ g) (h' : IsDiagonalGL₂ g') : Commute g g' := Units.ext <| by
  rw [Units.val_mul, Units.val_mul, h.eq, h'.eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring
theorem IsDiagonalGL₂.inv {g : GL (Fin n) k} (h : IsDiagonalGL₂ g) : IsDiagonalGL₂ g⁻¹ := fun r c e => by
  have hg : ∀ i, g.val i i ≠ 0 := fun i z => by
    have := congrArg Matrix.det h.eq
    rw [det_diagonal] at this
    exact (isUnits_det_units g).ne_zero (this.trans (Finset.prod_eq_zero (Finset.mem_univ i) z))
  have : (g⁻¹).val = diagonal fun i => (g.val i i)⁻¹ := by
    rw [← mul_one (g⁻¹).val, ← show g.val * diagonal (fun i => (g.val i i)⁻¹) = 1 by
      rw [h.eq, diagonal_mul_diagonal]; simp [hg], ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [this, diagonal_apply_ne _ e]
theorem IsDiagonalGL₂.conj {D D' y : GL (Fin n) k} (hD : IsDiagonalGL₂ D) (hD' : IsDiagonalGL₂ D') (h : D * y = y * D')
    (hne : ∀ r c, r ≠ c → D.val r r ≠ D'.val c c) : IsDiagonalGL₂ y := fun r c e => by
  have := congrArg (fun g : GL (Fin n) k => g.val r c) h
  simp only [Units.val_mul] at this
  rw [hD.eq, hD'.eq, diagonal_mul, mul_diagonal] at this
  rcases mul_eq_mul_right_iff.1 (this.trans (mul_comm _ _)) with z | z
  · exact absurd z (hne r c e)
  · exact z
end diag

section nrm
variable {G' : Type} [Group G']
theorem nrm_zero (θ : G' → G') (δ : G') : nrm θ 0 δ = 1 := by simp [nrm]
theorem nrm_succ (θ : G' → G') (d : ℕ) (δ : G') : nrm θ (d + 1) δ = nrm θ d (θ δ) * δ := by
  simp [nrm, List.ofFn_succ, Function.iterate_succ_apply]
theorem nrm_tw (θ : G' →* G') (d : ℕ) (y δ : G') : nrm θ d ((θ y)⁻¹ * δ * y) = (θ^[d] y)⁻¹ * nrm θ d δ * y := by
  induction d generalizing y δ with
  | zero => simp [nrm_zero]
  | succ d ih =>
    rw [nrm_succ, nrm_succ, map_mul, map_mul, map_inv, ih, Function.iterate_succ_apply]; group
theorem nrm_fix (θ : G' →* G') (d : ℕ) {x : G'} (hx : θ x = x) (δ : G') : nrm θ d (x⁻¹ * δ * x) = x⁻¹ * nrm θ d δ * x := by
  have : θ^[d] x = x := Function.iterate_fixed hx d
  have h := nrm_tw θ d x δ
  rwa [hx, this] at h
end nrm
section it
variable {k : Type} [Field k] {n : ℕ} (σ : k →+* k)
theorem generalLinearGroup_map_iterate_val (d : ℕ) (g : GL (Fin n) k) (r c) : ((GeneralLinearGroup.map σ)^[d] g).val r c = σ^[d] (g.val r c) := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
theorem isDiagonalGL_norm_map (d : ℕ) {δ : GL (Fin n) k} (h : IsDiagonalGL₂ δ) : IsDiagonalGL₂ (nrm (GeneralLinearGroup.map σ) d δ) ∧
    ∀ i, (nrm (GeneralLinearGroup.map σ) d δ).val i i = ∏ j ∈ Finset.range d, σ^[j] (δ.val i i) := by
  induction d generalizing δ with
  | zero => exact ⟨fun r c e => by simp [nrm_zero, one_apply_ne e], fun i => by simp [nrm_zero]⟩
  | succ d ih =>
    have h' : IsDiagonalGL₂ (GeneralLinearGroup.map σ δ) := fun r c e => by
      change σ (δ.val r c) = 0; rw [h r c e, map_zero]
    obtain ⟨a, b⟩ := ih h'
    refine ⟨by rw [nrm_succ]; exact a.mul h, fun i => ?_⟩
    rw [nrm_succ, a.mul_apply h, b, Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]; rfl
theorem prod_fix (d : ℕ) (hd : ∀ x, σ^[d] x = x) (x : k) :
    σ (∏ j ∈ Finset.range d, σ^[j] x) = ∏ j ∈ Finset.range d, σ^[j] x := by
  rw [map_prod]
  simp only [← Function.iterate_succ_apply' σ]
  rcases d with _ | d
  · simp
  · rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun j => σ^[j] x), hd, Function.iterate_zero, id]
end it
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}

theorem pow_apply (f : Fv L w ≃+* Fv L w) (k : ℕ) (x : Fv L w) : (f ^ k) x = f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl
theorem galois_iterate_degree (x : Fv L w) : e.s^[d] x = x := by
  have h := pow_orderOf_eq_one e.s
  rw [e.ord] at h
  rw [← pow_apply, h]; rfl
theorem galoisGL_iterate_degree (g : GLv (Fin n) w) : (e.θ n)^[d] g = g := Units.ext <| Matrix.ext fun _ _ => by
  rw [generalLinearGroup_map_iterate_val]; exact galois_iterate_degree e _
theorem j_val (g : GLv (Fin n) u) (r c) : (e.j n g).val r c = e.ι (g.val r c) := rfl
theorem j_det (g : GLv (Fin n) u) : (e.j n g).val.det = e.ι g.val.det := (RingHom.map_det e.ι g.val).symm
theorem th_j (g : GLv (Fin n) u) : e.θ n (e.j n g) = e.j n g := Units.ext <| Matrix.ext fun r c =>
  (e.fix _).2 ⟨_, rfl⟩
theorem j_inj : Function.Injective e.ι := e.ι.injective
theorem j_I (hd : 0 < d) (g : GLv (Fin n) u) : e.j n g ∈ AutomorphicRepresentationsGL.Iw w n ↔ g ∈ AutomorphicRepresentationsGL.Iw u n := by
  have hd' : d ≠ 0 := hd.ne'
  simp only [memI, j_val, j_det, e.nι]
  refine and_congr (forall₂_congr fun r c => pow_le_one_iff_of_nonneg (norm_nonneg _) hd')
    (and_congr (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd') (forall₂_congr fun r c =>
      imp_congr_right fun _ => pow_lt_one_iff_of_nonneg (norm_nonneg _) hd'))
variable {e}
theorem norm_map_uniformizer_zpow (hq : qv w = qv u ^ d) (m : ℤ) : ‖e.ι (unif u ^ m).val‖ = qv w ^ (-m) := by
  rw [e.nι, norm_unif_zpow, hq, ← zpow_natCast, ← zpow_natCast (qv u) d, ← _root_.zpow_mul, ← _root_.zpow_mul,
    mul_comm]
theorem unram (hq : qv w = qv u ^ d) {x : Fv L w} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ ε : (Fv L w)ˣ, ‖ε.val‖ = 1 ∧ x = e.ι (unif u ^ m).val * ε.val := by
  obtain ⟨k, hk⟩ := exists_norm_zpow hx
  have h0 : e.ι (unif u ^ (-k)).val ≠ 0 := (map_ne_zero e.ι).2 (Units.ne_zero _)
  refine ⟨-k, Units.mk0 (x / e.ι (unif u ^ (-k)).val) (div_ne_zero hx h0), ?_, ?_⟩
  · rw [Units.val_mk0, norm_div, norm_map_uniformizer_zpow hq, hk, neg_neg, div_self (zpow_pos (residueCard_pos₃ w) _).ne']
  · rw [Units.val_mk0, mul_div_cancel₀ _ h0]
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  {n : ℕ}

section gen
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem Dg_dg_of_units (s : Fin n → (Fv K v)ˣ) : IsDiagonalGL₂ (dg s) := fun r c e => by rw [diagonalGL_val, diagonal_apply_ne _ e]
theorem mem_iwahori_of_isDiagonalGL {X : GLv (Fin n) v} (h : IsDiagonalGL₂ X) (h1 : ∀ i, ‖X.val i i‖ = 1) : X ∈ AutomorphicRepresentationsGL.Iw v n := by
  rw [memI, h.eq, det_diagonal, norm_prod]
  refine ⟨fun r c => ?_, by simp [h1], fun r c e => ?_⟩
  · by_cases e : r = c
    · subst e; simp [h1]
    · simp [diagonal_apply_ne _ e]
  · simp [diagonal_apply_ne _ e.ne']
theorem diag_ne_zero_of_Dg {X : GLv (Fin n) v} (h : IsDiagonalGL₂ X) (i) : X.val i i ≠ 0 := fun z => by
  have := congrArg Matrix.det h.eq
  rw [det_diagonal] at this
  exact (isUnits_det_units X).ne_zero (this.trans (Finset.prod_eq_zero (Finset.mem_univ i) z))
theorem iwahori_diagonal_mul_uniformizer_norm {b : Fin n → ℤ} {D : GLv (Fin n) v} (hD : D ∈ AutomorphicRepresentationsGL.Iw v n) (hDg : IsDiagonalGL₂ D) :
    IsDiagonalGL₂ (D * dg (up v b 1)) ∧ ∀ i, ‖(D * dg (up v b 1)).val i i‖ = qv v ^ (-(1 * b i)) := by
  refine ⟨hDg.mul (Dg_dg_of_units _), fun i => ?_⟩
  rw [hDg.mul_apply (Dg_dg_of_units _), norm_mul, norm_diag_eq_one_of_mem_iwahori₂ hD, one_mul, diagonalGL_val, diagonal_apply_eq, norm_up]
theorem diag_entry_ne_of_norm_injective {X Y : GL (Fin n) (Fv K v)} {ρ : Fin n → ℝ} (hρ : Function.Injective ρ) (hX : ∀ i, ‖X.val i i‖ = ρ i)
    (hY : ∀ i, ‖Y.val i i‖ = ρ i) : ∀ r c, r ≠ c → X.val r r ≠ Y.val c c := fun r c e h =>
  e (hρ (by rw [← hX, ← hY, h]))
theorem injective_qpow_of_strictAnti {b : Fin n → ℤ} (hb : StrictAnti b) : Function.Injective fun i => qv v ^ (-(1 * b i)) := fun r c h => by
  have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' h
  exact hb.injective (by simpa using this)
theorem mem_elementCentralizer_iff_comm {γ c : GLv (Fin n) v} : c ∈ ElementCentralizer γ ↔ c * γ = γ * c := by
  rw [Subgroup.mem_centralizer_singleton_iff]
variable {b : Fin n → ℤ} (hb : StrictAnti b)
include hb
theorem G_conj {γ g : GLv (Fin n) v} {a a' : GLv (Fin n) v} (ha : a ∈ AutomorphicRepresentationsGL.Iw v n) (ha' : a' ∈ AutomorphicRepresentationsGL.Iw v n)
    (h : g⁻¹ * γ * g = a * dg (up v b 1) * a') :
    ∃ g₁ D, D ∈ AutomorphicRepresentationsGL.Iw v n ∧ IsDiagonalGL₂ D ∧ g₁⁻¹ * γ * g₁ = D * dg (up v b 1) := by
  obtain ⟨P, -, D, hD, hDg, e⟩ := iwahori_twisted_contraction (σ := RingEquiv.refl _) (fun _ => rfl) hb ha ha' h
  rw [th_refl] at e
  exact ⟨g * P⁻¹, D, hD, hDg, by rw [← e]; group⟩
theorem G_set {γ g₁ D : GLv (Fin n) v} (hD : D ∈ AutomorphicRepresentationsGL.Iw v n) (hDg : IsDiagonalGL₂ D) (h1 : g₁⁻¹ * γ * g₁ = D * dg (up v b 1))
    (x : GLv (Fin n) v) : (∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ a' ∈ AutomorphicRepresentationsGL.Iw v n, x⁻¹ * γ * x = a * dg (up v b 1) * a') ↔
      ∃ c ∈ ElementCentralizer γ, ∃ i ∈ AutomorphicRepresentationsGL.Iw v n, x = c * g₁ * i := by
  obtain ⟨t1, t2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := b) hD hDg
  constructor
  · rintro ⟨a, ha, a', ha', h⟩
    obtain ⟨P, hP, D₂, hD₂, hDg₂, e⟩ := iwahori_twisted_contraction (σ := RingEquiv.refl _) (fun _ => rfl) hb ha ha' h
    rw [th_refl] at e
    obtain ⟨s1, s2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := b) hD₂ hDg₂
    have hy : IsDiagonalGL₂ (g₁⁻¹ * x * P⁻¹) := IsDiagonalGL₂.conj t1 s1 (by rw [← h1, ← e]; group) (diag_entry_ne_of_norm_injective (injective_qpow_of_strictAnti hb) t2 s2)
    refine ⟨g₁ * (g₁⁻¹ * x * P⁻¹) * g₁⁻¹, mem_elementCentralizer_iff_comm.2 ?_, P, hP, by group⟩
    have c := (hy.comm t1).eq
    have hγ : γ = g₁ * (D * dg (up v b 1)) * g₁⁻¹ := by rw [← h1]; group
    rw [hγ]; calc _ = g₁ * ((g₁⁻¹ * x * P⁻¹) * (D * dg (up v b 1))) * g₁⁻¹ := by group
      _ = _ := by rw [c]; group
  · rintro ⟨c, hc, i, hi, rfl⟩
    refine ⟨i⁻¹ * D, mul_mem (inv_mem hi) hD, i, hi, ?_⟩
    have hcc : c⁻¹ * γ * c = γ := by rw [mul_assoc, ← mem_elementCentralizer_iff_comm.1 hc]; group
    calc _ = i⁻¹ * (g₁⁻¹ * (c⁻¹ * γ * c) * g₁) * i := by group
      _ = _ := by rw [hcc, h1]; group
end gen
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}

theorem isDiagonalGL_twistedNorm {δ : GLv (Fin n) w} (h : IsDiagonalGL₂ δ) : IsDiagonalGL₂ (nrm (e.θ n) d δ) ∧
    ∀ i, (nrm (e.θ n) d δ).val i i = ∏ j ∈ Finset.range d, e.s^[j] (δ.val i i) := isDiagonalGL_norm_map e.s.toRingHom d h
theorem iterate_norm (j : ℕ) (x : Fv L w) : ‖e.s^[j] x‖ = ‖x‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', e.ns, ih]
theorem norm_N (x : Fv L w) : ‖∏ j ∈ Finset.range d, e.s^[j] x‖ = ‖x‖ ^ d := by
  rw [norm_prod]; simp [iterate_norm]
theorem Dg_j_of_Dg {X : GLv (Fin n) u} (h : IsDiagonalGL₂ X) : IsDiagonalGL₂ (e.j n X) := fun r c h' => by rw [j_val, h r c h', map_zero]
variable {e}
theorem qw (hq : qv w = qv u ^ d) (k : ℤ) : qv u ^ (-(1 * ((d : ℤ) * k))) = qv w ^ (-(1 * k)) := by
  rw [hq, ← zpow_natCast, ← _root_.zpow_mul]; ring_nf
variable {a : Fin n → ℤ}
theorem exists_twisted_conj_diagonal_norm (hd : 0 < d) (hq : qv w = qv u ^ d) (ha : StrictAnti a) {γ g₁ D : GLv (Fin n) u}
    (hD : D ∈ AutomorphicRepresentationsGL.Iw u n) (hDg : IsDiagonalGL₂ D) (h1 : g₁⁻¹ * γ * g₁ = D * dg (up u (fun i => (d : ℤ) * a i) 1))
    {δ : GLv (Fin n) w} (hc : Commute δ (e.j n γ)) (hN : nrm (e.θ n) d δ = e.j n γ) :
    IsDiagonalGL₂ ((e.j n g₁)⁻¹ * δ * e.j n g₁) ∧ (∀ i, ‖((e.j n g₁)⁻¹ * δ * e.j n g₁).val i i‖ = qv w ^ (-(1 * a i))) ∧
      nrm (e.θ n) d ((e.j n g₁)⁻¹ * δ * e.j n g₁) = e.j n (D * dg (up u (fun i => (d : ℤ) * a i) 1)) := by
  have hb : StrictAnti fun i => (d : ℤ) * a i := fun r c h => by
    have := ha h; simp only; exact mul_lt_mul_of_pos_left this (by exact_mod_cast hd)
  obtain ⟨t1, t2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := fun i => (d : ℤ) * a i) hD hDg
  set X := D * dg (up u (fun i => (d : ℤ) * a i) 1)
  set J := e.j n g₁
  have hN' : nrm (e.θ n) d (J⁻¹ * δ * J) = e.j n X := by
    rw [nrm_fix _ _ (th_j e g₁), hN, ← h1]; simp [J]
  have jX := Dg_j_of_Dg e t1
  have cm : e.j n X * (J⁻¹ * δ * J) = (J⁻¹ * δ * J) * e.j n X := by
    rw [← h1]; simp only [map_mul, map_inv, J]
    calc _ = (e.j n g₁)⁻¹ * (e.j n γ * δ) * e.j n g₁ := by group
      _ = _ := by rw [← hc.eq]; group
  have hne : ∀ r c, r ≠ c → (e.j n X).val r r ≠ (e.j n X).val c c := fun r c h => by
    rw [j_val, j_val]; exact (j_inj e).ne (diag_entry_ne_of_norm_injective (injective_qpow_of_strictAnti hb) t2 t2 r c h)
  have hdg : IsDiagonalGL₂ (J⁻¹ * δ * J) := IsDiagonalGL₂.conj jX jX cm hne
  refine ⟨hdg, fun i => ?_, hN'⟩
  have := congrArg (fun g : GLv (Fin n) w => ‖g.val i i‖) hN'
  simp only [(isDiagonalGL_twistedNorm e hdg).2, norm_N, j_val, e.nι, t2, qw hq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (zpow_pos (residueCard_pos₃ w) _).le hd.ne').1 this
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  {e : LocalCyclicExtension u w d} {n : ℕ} {a : Fin n → ℤ}

theorem H_tw (ha : StrictAnti a) {δ x a₁ a₂ : GLv (Fin n) w} (h1 : a₁ ∈ AutomorphicRepresentationsGL.Iw w n) (h2 : a₂ ∈ AutomorphicRepresentationsGL.Iw w n)
    (h : (e.θ n x)⁻¹ * δ * x = a₁ * dg (up w a 1) * a₂) : ∃ P ∈ AutomorphicRepresentationsGL.Iw w n, ∃ D₃ ∈ AutomorphicRepresentationsGL.Iw w n, IsDiagonalGL₂ D₃ ∧
      (e.θ n (x * P⁻¹))⁻¹ * δ * (x * P⁻¹) = D₃ * dg (up w a 1) := by
  obtain ⟨P, hP, D₃, hD₃, hDg, E⟩ := iwahori_twisted_contraction (σ := e.s) e.ns ha h1 h2 h
  refine ⟨P, hP, D₃, hD₃, hDg, ?_⟩
  rw [← E, map_mul, map_inv]; group
theorem tw_nrm (hd : 0 < d) {δ z : GLv (Fin n) w} : nrm (e.θ n) d ((e.θ n z)⁻¹ * δ * z) = z⁻¹ * nrm (e.θ n) d δ * z := by
  rw [nrm_tw, galoisGL_iterate_degree]
theorem diagonal_mul_inv_mem_iwahori (X : GLv (Fin n) w) (hX : IsDiagonalGL₂ X) (h : ∀ i, ‖X.val i i‖ = qv w ^ (-(1 * a i))) :
    X * (dg (up w a 1))⁻¹ ∈ AutomorphicRepresentationsGL.Iw w n := by
  have hd : IsDiagonalGL₂ (dg (up w a 1))⁻¹ := (Dg_dg_of_units _).inv
  refine mem_iwahori_of_isDiagonalGL (hX.mul hd) fun i => ?_
  rw [hX.mul_apply hd, norm_mul, h, ← diagonalGL_inv₃, diagonalGL_val, diagonal_apply_eq, norm_up_inv, ← zpow_add₀ (residueCard_pos₃ w).ne']
  simp
theorem H_set (hd : 0 < d) (hq : qv w = qv u ^ d) (ha : StrictAnti a) {γ g₁ D : GLv (Fin n) u}
    (hD : D ∈ AutomorphicRepresentationsGL.Iw u n) (hDg : IsDiagonalGL₂ D) (h1 : g₁⁻¹ * γ * g₁ = D * dg (up u (fun i => (d : ℤ) * a i) 1))
    {δ : GLv (Fin n) w} (hc : Commute δ (e.j n γ)) (hN : nrm (e.θ n) d δ = e.j n γ)
    (htpl : ∀ t ∈ ElementCentralizer γ, Commute δ (e.j n t)) (x : GLv (Fin n) w) :
    (∃ a₁ ∈ AutomorphicRepresentationsGL.Iw w n, ∃ a₂ ∈ AutomorphicRepresentationsGL.Iw w n, (e.θ n x)⁻¹ * δ * x = a₁ * dg (up w a 1) * a₂) ↔
      ∃ c ∈ ElementCentralizer γ, ∃ i ∈ AutomorphicRepresentationsGL.Iw w n, x = e.j n c * e.j n g₁ * i := by
  have hb : StrictAnti fun i => (d : ℤ) * a i := fun r c h => by
    have := ha h; simp only; exact mul_lt_mul_of_pos_left this (by exact_mod_cast hd)
  obtain ⟨t1, t2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := fun i => (d : ℤ) * a i) hD hDg
  obtain ⟨p1, p2, p3⟩ := exists_twisted_conj_diagonal_norm (e := e) hd hq ha hD hDg h1 hc hN
  set X := D * dg (up u (fun i => (d : ℤ) * a i) 1)
  set J := e.j n g₁
  set δ' := J⁻¹ * δ * J
  have hJ : e.θ n J = J := th_j e g₁
  constructor
  · rintro ⟨a₁, h₁, a₂, h₂, h⟩
    obtain ⟨P, hP, D₃, hD₃, hDg₃, E⟩ := H_tw ha h₁ h₂ h
    obtain ⟨s1, s2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := a) hD₃ hDg₃
    set z := J⁻¹ * (x * P⁻¹)
    have Ez : (e.θ n z)⁻¹ * δ' * z = D₃ * dg (up w a 1) := by
      rw [← E]; simp only [z, δ', map_mul, map_inv, hJ]; group
    have Nz : e.j n X * z = z * nrm (e.θ n) d (D₃ * dg (up w a 1)) := by
      rw [← Ez, tw_nrm hd, p3]; group
    obtain ⟨n1, n2⟩ := isDiagonalGL_twistedNorm e s1
    have jn : ∀ i, ‖(e.j n X).val i i‖ = (qv w ^ (-(1 * a i))) ^ d := fun i => by rw [j_val, e.nι, t2, qw hq]
    have nn : ∀ i, ‖(nrm (e.θ n) d (D₃ * dg (up w a 1))).val i i‖ = (qv w ^ (-(1 * a i))) ^ d := fun i => by
      rw [n2, norm_N, s2]
    have inj : Function.Injective fun i => (qv w ^ (-(1 * a i))) ^ d := fun r c h =>
      injective_qpow_of_strictAnti ha ((pow_left_inj₀ (zpow_pos (residueCard_pos₃ w) _).le (zpow_pos (residueCard_pos₃ w) _).le hd.ne').1 h)
    have hz : IsDiagonalGL₂ z := IsDiagonalGL₂.conj (Dg_j_of_Dg e t1) n1 Nz (diag_entry_ne_of_norm_injective inj jn nn)
    have := fun i => unram (e := e) hq (diag_ne_zero_of_Dg hz i)
    choose m ε hε hz' using this
    set y : GLv (Fin n) u := dg fun i => unif u ^ m i
    have zy : z = e.j n y * dg ε := Units.ext <| by
      rw [hz.eq, Units.val_mul]
      change _ = (y.val.map e.ι) * _
      rw [diagonalGL_val, diagonalGL_val, diagonal_map (map_zero _), diagonal_mul_diagonal]
      congr 1; funext i; exact hz' i
    have yc : y * X = X * y := ((Dg_dg_of_units _).comm t1).eq
    refine ⟨g₁ * y * g₁⁻¹, mem_elementCentralizer_iff_comm.2 ?_, dg ε * P, mul_mem (mem_iwahori_of_isDiagonalGL (Dg_dg_of_units _) fun i => by
      rw [diagonalGL_val, diagonal_apply_eq]; exact hε i) hP, ?_⟩
    · have hγ : γ = g₁ * X * g₁⁻¹ := by rw [← h1]; group
      rw [hγ]; calc _ = g₁ * (y * X) * g₁⁻¹ := by group
        _ = _ := by rw [yc]; group
    · have : x = J * z * P := by simp only [z]; group
      rw [this, zy]; simp only [J, map_mul, map_inv]; group
  · rintro ⟨c, hc', i, hi, rfl⟩
    have E : (e.θ n (e.j n c * J * i))⁻¹ * δ * (e.j n c * J * i) = (e.θ n i)⁻¹ * δ' * i := by
      simp only [map_mul, th_j, hJ, δ']
      have := (htpl c hc').eq
      calc _ = (e.θ n i)⁻¹ * J⁻¹ * ((e.j n c)⁻¹ * (δ * e.j n c)) * J * i := by group
        _ = _ := by rw [this]; group
    refine ⟨(e.θ n i)⁻¹ * (δ' * (dg (up w a 1))⁻¹), mul_mem ((th_I e.ns _).2 (inv_mem hi)) (diagonal_mul_inv_mem_iwahori _ p1 p2), i, hi, ?_⟩
    rw [E]; group
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  {e : LocalCyclicExtension u w d} {n : ℕ} {a : Fin n → ℤ}

theorem Dinv' {b : Fin n → ℤ} (X : GLv (Fin n) u) (hX : IsDiagonalGL₂ X) (h : ∀ i, ‖X.val i i‖ = qv u ^ (-(1 * b i))) :
    X * (dg (up u b 1))⁻¹ ∈ AutomorphicRepresentationsGL.Iw u n := by
  have hd : IsDiagonalGL₂ (dg (up u b 1))⁻¹ := (Dg_dg_of_units _).inv
  refine mem_iwahori_of_isDiagonalGL (hX.mul hd) fun i => ?_
  rw [hX.mul_apply hd, norm_mul, h, ← diagonalGL_inv₃, diagonalGL_val, diagonal_apply_eq, norm_up_inv, ← zpow_add₀ (residueCard_pos₃ u).ne']
  simp
theorem H_to_G (hn : 0 < n) (hd : 0 < d) (hq : qv w = qv u ^ d) (ha : StrictAnti a) {γ : GLv (Fin n) u} (hγ : Sep γ)
    {δ x a₁ a₂ : GLv (Fin n) w} (h₁ : a₁ ∈ AutomorphicRepresentationsGL.Iw w n) (h₂ : a₂ ∈ AutomorphicRepresentationsGL.Iw w n) (hN : nrm (e.θ n) d δ = e.j n γ)
    (h : (e.θ n x)⁻¹ * δ * x = a₁ * dg (up w a 1) * a₂) : ∃ g, ∃ b₁ ∈ AutomorphicRepresentationsGL.Iw u n, ∃ b₂ ∈ AutomorphicRepresentationsGL.Iw u n,
      g⁻¹ * γ * g = b₁ * dg (up u (fun i => (d : ℤ) * a i) 1) * b₂ := by
  obtain ⟨P, hP, D₃, hD₃, hDg₃, E⟩ := H_tw ha h₁ h₂ h
  obtain ⟨s1, s2⟩ := iwahori_diagonal_mul_uniformizer_norm (b := a) hD₃ hDg₃
  set Λ := nrm (e.θ n) d (D₃ * dg (up w a 1))
  have hΛ : (x * P⁻¹)⁻¹ * e.j n γ * (x * P⁻¹) = Λ := by rw [← hN, ← tw_nrm hd, E]
  obtain ⟨n1, n2⟩ := isDiagonalGL_twistedNorm e s1
  have fx : ∀ i, Λ.val i i ∈ e.ι.range := fun i => (e.fix _).1 (by rw [n2]; exact prod_fix e.s.toRingHom d (galois_iterate_degree e) _)
  choose f hf using fx
  have f0 : ∀ i, f i ≠ 0 := fun i z => diag_ne_zero_of_Dg n1 i (by rw [← hf i, z, map_zero])
  set Φ : GLv (Fin n) u := dg fun i => Units.mk0 (f i) (f0 i)
  have jΦ : e.j n Φ = Λ := Units.ext <| by
    rw [n1.eq]; change Φ.val.map e.ι = _
    rw [diagonalGL_val, diagonal_map (map_zero _)]; congr 1; funext i; exact hf i
  have cp : Φ.val.charpoly = γ.val.charpoly := by
    refine Polynomial.map_injective e.ι e.ι.injective ?_
    rw [← charpoly_map, ← charpoly_map]
    change (e.j n Φ).val.charpoly = (e.j n γ).val.charpoly
    rw [jΦ, ← hΛ, SimpleTraceFormula.ProperConjugation.charpoly_conj_gl_field]
  obtain ⟨c₀, hc⟩ := SimpleTraceFormula.ProperConjugation.isConj hn hγ cp
  set c : GLv (Fin n) u := c₀.val
  have nf : ∀ i, ‖Φ.val i i‖ = qv u ^ (-(1 * ((d : ℤ) * a i))) := fun i => by
    rw [qw hq]
    have := congrArg norm (hf i)
    rw [e.nι, n2, norm_N, s2] at this
    rw [diagonalGL_val, diagonal_apply_eq, Units.val_mk0]
    exact (pow_left_inj₀ (norm_nonneg _) (zpow_pos (residueCard_pos₃ w) _).le hd.ne').1 this
  refine ⟨c⁻¹, Φ * (dg (up u (fun i => (d : ℤ) * a i) 1))⁻¹, Dinv' Φ (Dg_dg_of_units _) nf, 1, one_mem _, ?_⟩
  have : c * γ * c⁻¹ = Φ := by rw [hc.eq]; group
  rw [inv_inv, this]; group
theorem iter_mul (j : ℕ) (p q : Fv L w) : e.s^[j] (p * q) = e.s^[j] p * e.s^[j] q := by
  rw [← pow_apply, ← pow_apply, ← pow_apply, map_mul]
theorem iter_ι (j : ℕ) (y : Fv F u) : e.s^[j] (e.ι y) = e.ι y :=
  Function.iterate_fixed ((e.fix _).2 ⟨y, rfl⟩) j
theorem G_to_H (hd : 0 < d) (hNm : ∀ y : Fv F u, ‖y‖ = 1 → ∃ x : Fv L w, ∏ j ∈ Finset.range d, e.s^[j] x = e.ι y)
    {γ g₁ D : GLv (Fin n) u} (hD : D ∈ AutomorphicRepresentationsGL.Iw u n) (hDg : IsDiagonalGL₂ D)
    (h1 : g₁⁻¹ * γ * g₁ = D * dg (up u (fun i => (d : ℤ) * a i) 1)) :
    ∃ δ, Commute δ (e.j n γ) ∧ nrm (e.θ n) d δ = e.j n γ := by
  obtain ⟨t1, -⟩ := iwahori_diagonal_mul_uniformizer_norm (b := fun i => (d : ℤ) * a i) hD hDg
  set X := D * dg (up u (fun i => (d : ℤ) * a i) 1)
  choose x hx using fun i => hNm (D.val i i) (norm_diag_eq_one_of_mem_iwahori₂ hD i)
  have x0 : ∀ i, x i ≠ 0 := fun i z => by
    have := hx i
    rw [Finset.prod_eq_zero (i := 0) (by simp [hd]) (by simp [z])] at this
    exact (map_ne_zero e.ι).2 (fun h => by simpa [h] using norm_diag_eq_one_of_mem_iwahori₂ hD i) this.symm
  set δ₀ : GLv (Fin n) w := dg fun i => Units.mk0 (e.ι (unif u ^ a i).val * x i)
    (mul_ne_zero ((map_ne_zero e.ι).2 (Units.ne_zero _)) (x0 i))
  obtain ⟨m1, m2⟩ := isDiagonalGL_twistedNorm e (Dg_dg_of_units (s := fun i => Units.mk0 (e.ι (unif u ^ a i).val * x i)
    (mul_ne_zero ((map_ne_zero e.ι).2 (Units.ne_zero _)) (x0 i))))
  have N0 : nrm (e.θ n) d δ₀ = e.j n X := Units.ext <| by
    rw [m1.eq, (Dg_j_of_Dg e t1).eq]; congr 1; funext i
    rw [m2, j_val, hDg.mul_apply (Dg_dg_of_units _), diagonalGL_val, diagonal_apply_eq, diagonalGL_val, diagonal_apply_eq]
    simp only [Units.val_mk0, iter_mul, iter_ι, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hx]
    rw [← map_pow, ← map_mul, mul_comm]; congr 2
    rw [← Units.val_pow_eq_pow_val]; congr 1; simp only [up]
    rw [← zpow_natCast, ← _root_.zpow_mul]; ring_nf
  set J := e.j n g₁
  have hγ : γ = g₁ * X * g₁⁻¹ := by rw [← h1]; group
  refine ⟨J * δ₀ * J⁻¹, ?_, ?_⟩
  · have c : Commute δ₀ (e.j n X) := (Dg_dg_of_units _).comm (Dg_j_of_Dg e t1)
    rw [hγ]; simp only [map_mul, map_inv, J]
    exact (c.conj (e.j n g₁)) |> fun h => by simpa [mul_assoc] using h
  · have := nrm_fix (e.θ n) d (x := J⁻¹) (by rw [map_inv, th_j]) δ₀
    rw [inv_inv] at this
    rw [this, N0, hγ]; simp [J]
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
def NmU : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (u : Pl F) (w : Pl L) (d : ℕ)
  (e : LocalCyclicExtension u w d), 0 < d → SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d → ∀ y : Fv F u, ‖y‖ = 1 →
    ∃ x : Fv L w, ∏ j ∈ Finset.range d, e.s^[j] x = e.ι y
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem torusElement_eq_diagonal_uniformizer {K : Type} [Field K] [NumberField K] (v : Pl K) (b : Fin n → ℤ) : SymplecticTransfer.tμ n v b = dg (up v b 1) := by
  rw [SymplecticTransfer.tμ]; congr 1; funext i; simp [up]
theorem doubleCosetIndicator_eq {G : Type} [Group G] (K' : Subgroup G) (t x : G) :
    doubleCosetIndicator₄ K' t x = if ∃ a ∈ K', ∃ b ∈ K', x = a * t * b then 1 else 0 := rfl
theorem doubleCosetIndicator_ne_zero_iff {G : Type} [Group G] {K' : Subgroup G} {t x : G} : doubleCosetIndicator₄ K' t x ≠ 0 ↔ ∃ a ∈ K', ∃ b ∈ K', x = a * t * b := by
  rw [doubleCosetIndicator_eq]; split_ifs with h <;> simp [h]
theorem cl1 (hq : qv w = qv u ^ d) (x : GLv (Fin n) w) : doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw w n) x (e.θ n x) = 1 := by
  set ϖ : (Fv L w)ˣ := Units.map e.ι.toMonoidHom (unif u)
  have hϖ : ‖ϖ.val‖ = (qv w)⁻¹ := by
    simp only [ϖ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, e.nι, norm_unif, hq, inv_pow]
  obtain ⟨-, -, -, h⟩ := iwahoriBruhat L w n ϖ hϖ
  obtain ⟨a, ha, b, hb, w', m, hX⟩ := h x
  have fx : e.θ n (a * x * b) = a * x * b := Units.ext <| Matrix.ext fun r c => by
    change e.s ((a * x * b).val r c) = _
    rw [hX]; simp only [of_apply]; split_ifs
    · simp only [ϖ, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      exact (e.fix _).2 ⟨_, rfl⟩
    · exact map_zero _
  rw [doubleCosetIndicator_eq, if_pos]
  refine ⟨(e.θ n a)⁻¹ * a, mul_mem (inv_mem ((th_I e.ns _).2 ha)) ha, b * (e.θ n b)⁻¹,
    mul_mem hb (inv_mem ((th_I e.ns _).2 hb)), ?_⟩
  have : x = a⁻¹ * (a * x * b) * b⁻¹ := by group
  conv_lhs => rw [this, map_mul, map_mul, fx, map_inv, map_inv]
  group
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Elem
open SimpleTraceFormula.Iw
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem om (hNm : NmU) (tpl : LocalTwistedCentraliserProperties) (hn : 0 < n) (hd : 0 < d) (μ : Measure (GLv (Fin n) u))
    (μ' : Measure (GLv (Fin n) w)) [hμ : μ.IsHaarMeasure] [hμ' : μ'.IsHaarMeasure] (hq : qv w = qv u ^ d)
    {a : Fin n → ℤ} (ha : StrictAnti a) :
    OrbitalIntegralsMatch (e.j n) (e.θ n) d μ μ' Sep (μ'.real (AutomorphicRepresentationsGL.Iw w n) / μ.real (AutomorphicRepresentationsGL.Iw u n) : ℝ) (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw w n) (SymplecticTransfer.tμ n w a))
      (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) (SymplecticTransfer.tμ n u fun i => d * a i)) := by
  obtain ⟨hce, hTP⟩ := tpl F L u w d e n μ μ' hn hd hμ hμ'
  rw [torusElement_eq_diagonal_uniformizer, torusElement_eq_diagonal_uniformizer]
  have hb : StrictAnti fun i => (d : ℤ) * a i := fun r c h => mul_lt_mul_of_pos_left (ha h) (by exact_mod_cast hd)
  intro γ hγ
  refine ⟨fun δ hc hN ν hν => ?_, fun ⟨g, hg⟩ => ?_⟩
  swap
  · obtain ⟨a₁, h₁, a₂, h₂, E⟩ := doubleCosetIndicator_ne_zero_iff.1 hg
    obtain ⟨g₁, D, hD, hDg, h1⟩ := G_conj hb h₁ h₂ E
    exact G_to_H hd (hNm F L u w d e hd hq) hD hDg h1
  have : BorelSpace (GLv (Fin n) u) := ⟨rfl⟩
  have : BorelSpace (GLv (Fin n) w) := ⟨rfl⟩
  have : LG (GLv (Fin n) u) := locallyCompactGroup_generalLinear
  have : LG (GLv (Fin n) w) := locallyCompactGroup_generalLinear
  have := isTwoSidedHaarMeasure_generalLinear μ
  have := isTwoSidedHaarMeasure_generalLinear μ'
  have cT : IsClosed (ElementCentralizer γ : Set (GLv (Fin n) u)) := Set.isClosed_centralizer _
  have := LG.sub _ cT
  have := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (SimpleTraceFormula.ProperConjugation.elementCentralizer_comm_of_separable hn hγ _ x.2 _ y.2)
  have hi' : Topology.IsClosedEmbedding (ElementCentralizer γ).subtype := cT.isClosedEmbedding_subtypeVal
  have hi : Topology.IsClosedEmbedding ((e.j n).comp (ElementCentralizer γ).subtype) := hce.comp hi'
  have htpl := (hTP γ hγ δ hc hN).2.1
  unfold TwistedOrbitalIntegral₂
  by_cases hg : ∃ g, doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) (dg (up u (fun i => (d : ℤ) * a i) 1)) (g⁻¹ * γ * g) ≠ 0
  · obtain ⟨g, hg⟩ := hg
    obtain ⟨a₁, h₁, a₂, h₂, E⟩ := doubleCosetIndicator_ne_zero_iff.1 hg
    obtain ⟨g₁, D, hD, hDg, h1⟩ := G_conj hb h₁ h₂ E
    rw [vol ν μ' _ hi (e.j n g₁) _ I_open I_cpt _ fun x => by
        rw [doubleCosetIndicator_eq]; refine if_congr ?_ rfl rfl
        rw [H_set hd hq ha hD hDg h1 hc hN htpl x]
        exact ⟨fun ⟨c, hc, k, hk, h⟩ => ⟨⟨c, hc⟩, k, hk, h⟩, fun ⟨c, k, hk, h⟩ => ⟨c.1, c.2, k, hk, h⟩⟩,
      vol ν μ _ hi' g₁ _ I_open I_cpt _ fun x => by
        rw [id, doubleCosetIndicator_eq]; refine if_congr ?_ rfl rfl
        rw [G_set hb hD hDg h1 x]
        exact ⟨fun ⟨c, hc, k, hk, h⟩ => ⟨⟨c, hc⟩, k, hk, h⟩, fun ⟨c, k, hk, h⟩ => ⟨c.1, c.2, k, hk, h⟩⟩]
    have hV : {t : ElementCentralizer γ | (e.j n g₁)⁻¹ * ((e.j n).comp (ElementCentralizer γ).subtype) t * e.j n g₁ ∈ AutomorphicRepresentationsGL.Iw w n} =
        {t : ElementCentralizer γ | g₁⁻¹ * (ElementCentralizer γ).subtype t * g₁ ∈ AutomorphicRepresentationsGL.Iw u n} := by
      ext t; simp only [Set.mem_ofPred_eq, MonoidHom.coe_comp, Function.comp_apply]
      rw [← map_inv, ← map_mul, ← map_mul, j_I e hd]
    rw [hV]
    have hI : μ.real (AutomorphicRepresentationsGL.Iw u n) ≠ 0 :=
      (ENNReal.toReal_pos (I_open.measure_ne_zero μ ⟨1, one_mem _⟩) I_cpt.measure_lt_top.ne).ne'
    push_cast; field_simp
    rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 hI)]
  · push Not at hg
    have h0 : ∀ x, doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw w n) (dg (up w a 1)) ((e.θ n x)⁻¹ * δ * x) = 0 := fun x => by
      by_contra h
      obtain ⟨a₁, h₁, a₂, h₂, E⟩ := doubleCosetIndicator_ne_zero_iff.1 h
      obtain ⟨g, b₁, hb₁, b₂, hb₂, E'⟩ := H_to_G hn hd hq ha hγ h₁ h₂ hN E
      exact doubleCosetIndicator_ne_zero_iff.2 ⟨b₁, hb₁, b₂, hb₂, E'⟩ |> fun h' => h' (hg g)
    simp [h0, hg]
theorem elem_of (hNm : NmU) (tpl : LocalTwistedCentraliserProperties) : Elem := fun _ _ _ _ _ _ _ _ _ e _ μ μ' hn hd _ _ hq =>
  ⟨cl1 e hq, fun _ ha => om e hNm tpl hn hd μ μ' hq ha⟩
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

variable {κ₀ κ : Type} [Field κ₀] [Field κ] (r : Res (Fv F u) κ₀) (ρ : Res (Fv L w) κ) (hd : 0 < d)
def ιb : closedUnitBallSubring₉ (Fv F u) →+* closedUnitBallSubring₉ (Fv L w) :=
  (e.ι.comp (closedUnitBallSubring₉ (Fv F u)).subtype).codRestrict _ fun x => by
    change ‖e.ι x‖ ≤ 1; rw [e.nι]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_closedUnitBallSubring_le_one x)
def sb : closedUnitBallSubring₉ (Fv L w) →+* closedUnitBallSubring₉ (Fv L w) :=
  (e.s.toRingHom.comp (closedUnitBallSubring₉ (Fv L w)).subtype).codRestrict _ fun x => by
    change ‖e.s x‖ ≤ 1; rw [e.ns]; exact norm_coe_closedUnitBallSubring_le_one x
@[simp] theorem ιb_val (x : closedUnitBallSubring₉ (Fv F u)) : (ιb e x : Fv L w) = e.ι x := rfl
@[simp] theorem galoisUnitBall_val (x : closedUnitBallSubring₉ (Fv L w)) : (sb e x : Fv L w) = e.s x := rfl
include hd in
def ιr : κ₀ →+* κ := r.red.liftOfSurjective r.surj ⟨ρ.red.comp (ιb e), fun x hx => by
  rw [RingHom.mem_ker] at *
  rw [RingHom.comp_apply, ρ.ker, ιb_val, e.nι]
  exact pow_lt_one₀ (norm_nonneg _) ((r.ker x).1 hx) hd.ne'⟩
theorem ιr_red (x : closedUnitBallSubring₉ (Fv F u)) : ιr e r ρ hd (r.red x) = ρ.red (ιb e x) :=
  RingHom.liftOfSurjective_comp_apply _ r.surj _ x
def sr : κ →+* κ := ρ.red.liftOfSurjective ρ.surj ⟨ρ.red.comp (sb e), fun x hx => by
  rw [RingHom.mem_ker] at *
  rw [RingHom.comp_apply, ρ.ker, galoisUnitBall_val, e.ns]; exact (ρ.ker x).1 hx⟩
theorem sr_red (x : closedUnitBallSubring₉ (Fv L w)) : sr e ρ (ρ.red x) = ρ.red (sb e x) :=
  RingHom.liftOfSurjective_comp_apply _ ρ.surj _ x
theorem residueGalois_iterate_red (j : ℕ) (x : closedUnitBallSubring₉ (Fv L w)) : (sr e ρ)^[j] (ρ.red x) = ρ.red ((sb e)^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, sr_red, ih, Function.iterate_succ_apply]
theorem coe_sb_iterate (j : ℕ) (x : closedUnitBallSubring₉ (Fv L w)) : (((sb e)^[j] x : closedUnitBallSubring₉ (Fv L w)) : Fv L w) = e.s^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
theorem sr_ιr (c : κ₀) : sr e ρ (ιr e r ρ hd c) = ιr e r ρ hd c := by
  obtain ⟨x, rfl⟩ := r.surj c
  rw [ιr_red, sr_red]; congr 1; exact Subtype.ext ((e.fix _).2 ⟨_, rfl⟩)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem mem_b1 {x : Fv K v} (h : ‖x‖ ≤ 1) : x ∈ closedUnitBallSubring₉ (Fv K v) := h
theorem card_res {κ' : Type} [Field κ'] [Fintype κ'] (ρ' : Res (Fv K v) κ') : (Fintype.card κ' : ℝ) = SymplecticTransfer.qv v := by
  obtain ⟨R, hc, h1, h2, h3⟩ := exists_reps v
  let f : R → κ' := fun x => ρ'.red ⟨x.1, mem_b1 (h1 _ x.2)⟩
  have inj : Function.Injective f := fun x y h => by
    have h' : ‖((⟨x.1, mem_b1 (h1 _ x.2)⟩ : closedUnitBallSubring₉ (Fv K v)) : Fv K v) - (⟨y.1, mem_b1 (h1 _ y.2)⟩ : closedUnitBallSubring₉ (Fv K v))‖ < 1 :=
      ρ'.eq.1 h
    exact Subtype.ext (h2 _ x.2 _ y.2 h')
  have sur : Function.Surjective f := fun c => by
    obtain ⟨x, rfl⟩ := ρ'.surj c
    obtain ⟨y, hy, h⟩ := h3 x (norm_coe_closedUnitBallSubring_le_one x)
    exact ⟨⟨y, hy⟩, ρ'.eq.2 (by rw [← norm_neg, neg_sub]; exact h)⟩
  have : Nat.card κ' = Nat.card R := (Nat.card_eq_of_bijective f ⟨inj, sur⟩).symm
  rw [← hc, ← Nat.card_eq_fintype_card, this, Nat.card_eq_finsetCard]
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

variable {κ₀ κ : Type} [Field κ₀] [Field κ] [Fintype κ] (r : Res (Fv F u) κ₀) (ρ : Res (Fv L w) κ) (hd : 0 < d)
theorem hρ_id : ∀ a, ρ.red (inc (Fv L w) a) = algebraMap κ κ (ρ.red a) := fun _ => rfl
include hd in
theorem mem_range_of_residue_fixed (x : κ) (hx : sr e ρ x = x) : x ∈ (ιr e r ρ hd).range := by
  classical
  by_cases x0 : x = 0
  · exact x0 ▸ zero_mem _
  set Q := Fintype.card κ - 1
  set g : (closedUnitBallSubring₉ (Fv L w))[X] := X ^ Q - 1
  have hQ : (Q : κ) = -1 := by
    have := FiniteField.cast_card_eq_zero κ
    have h1 : 1 ≤ Fintype.card κ := Fintype.card_pos
    rw [show Fintype.card κ = Q + 1 by omega] at this; push_cast at this; linear_combination this
  have gm : g.map ρ.red = X ^ Q - 1 := by simp [g]
  have gd : (g.map ρ.red).derivative = C (Q : κ) * X ^ (Q - 1) := by rw [gm]; simp [derivative_X_pow]
  have h0 : aeval x (g.map ρ.red) = 0 := by
    rw [gm]; simp [FiniteField.pow_card_sub_one_eq_one x x0, Q]
  have h1 : ∀ y : κ, y ≠ 0 → aeval y (g.map ρ.red).derivative ≠ 0 := fun y hy => by
    rw [gd]; simp [hQ, hy]
  obtain ⟨ζ, hζ, hg⟩ := hensel ρ ρ (hρ_id ρ) g x h0 (h1 x x0)
  have ev : ∀ z : closedUnitBallSubring₉ (Fv L w), evalUnitBallPolynomial g z = z ^ Q - 1 := fun z => by simp [g, evalUnitBallPolynomial]
  have hg' : evalUnitBallPolynomial g (sb e ζ) = 0 := by
    rw [ev] at hg ⊢; rw [← map_pow, sub_eq_zero.1 hg, map_one, sub_self]
  have hs : ρ.red (sb e ζ) = x := by rw [← sr_red, hζ, hx]
  have uniq : sb e ζ = ζ := by
    obtain ⟨c, hc⟩ := unitBallEval_taylor g (x := ζ) (h := sb e ζ - ζ) (Commute.all _ _)
    rw [add_sub_cancel, hg', hg, zero_add] at hc
    have hd1 : ‖((evalUnitBallPolynomial g.derivative ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)‖ = 1 := by
      rw [← ρ.ne, red_unitBallEval ρ ρ (hρ_id ρ), hζ, ← derivative_map]; exact h1 x x0
    have hlt : ‖((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)‖ < 1 := by rw [← ρ.ker, map_sub, hs, hζ, sub_self]
    have key := congrArg (fun z : closedUnitBallSubring₉ (Fv L w) => ‖(z : Fv L w)‖) hc
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_zero, norm_zero] at key
    by_contra hne
    have hpos : 0 < ‖((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)‖ := norm_pos_iff.2 fun z =>
      hne (sub_eq_zero.1 (Subtype.ext z))
    set t := ‖((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)‖
    have e1 : ‖((evalUnitBallPolynomial g.derivative ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w) * ((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)‖ = t := by
      rw [norm_mul, hd1, one_mul]
    have e2 : ‖((c : closedUnitBallSubring₉ (Fv L w)) : Fv L w) * ((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w) ^ 2‖ ≤ t ^ 2 := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_coe_closedUnitBallSubring_le_one c)
    have e3 := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := ((evalUnitBallPolynomial g.derivative ζ : closedUnitBallSubring₉ (Fv L w)) :
      Fv L w) * ((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w)) (y := ((c : closedUnitBallSubring₉ (Fv L w)) : Fv L w) *
      ((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w) ^ 2) (by rw [e1]; exact (e2.trans_lt (by nlinarith)).ne'))
    rw [← key, e1] at e3
    exact hpos.ne' (by have := le_max_left t (‖((c : closedUnitBallSubring₉ (Fv L w)) : Fv L w) *
      ((sb e ζ - ζ : closedUnitBallSubring₉ (Fv L w)) : Fv L w) ^ 2‖); linarith)
  have hf : e.s ζ = ζ := congrArg Subtype.val uniq
  obtain ⟨y, hy⟩ := (e.fix _).1 hf
  have y1 : ‖y‖ ≤ 1 := by
    have := norm_coe_closedUnitBallSubring_le_one ζ
    rw [← hy, e.nι] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 this
  refine ⟨r.red ⟨y, mem_b1 y1⟩, ?_⟩
  rw [ιr_red, ← hζ]; congr 1; exact Subtype.ext hy
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

variable {κ₀ κ : Type} [Field κ₀] [Field κ] [Fintype κ₀] [Fintype κ] (r : Res (Fv F u) κ₀) (ρ : Res (Fv L w) κ)
  (hd : 0 < d) (hq : qv w = qv u ^ d)
include hq in
theorem galois_residue_prod_eq_norm_and_sum_eq_trace : ∃ σ : κ ≃+* κ, (∀ y, σ y = sr e ρ y) ∧ ∀ y : κ,
    (∏ j ∈ Finset.range d, (sr e ρ)^[j] y = ιr e r ρ hd (@Algebra.norm κ₀ κ _ _ (ιr e r ρ hd).toAlgebra y)) ∧
    (∑ j ∈ Finset.range d, (sr e ρ)^[j] y = ιr e r ρ hd (@Algebra.trace κ₀ κ _ _ (ιr e r ρ hd).toAlgebra y)) := by
  classical
  letI : Algebra κ₀ κ := (ιr e r ρ hd).toAlgebra
  have hc : Fintype.card κ = Fintype.card κ₀ ^ d := by
    have h := card_res ρ
    rw [hq, ← card_res r] at h
    exact_mod_cast h
  have hf : Module.finrank κ₀ κ = d := by
    have := Module.card_eq_pow_finrank (K := κ₀) (V := κ)
    rw [hc] at this
    exact (Nat.pow_right_injective (Fintype.one_lt_card (α := κ₀))).eq_iff.1 this.symm
  have bij : Function.Bijective (sr e ρ) := (Finite.injective_iff_bijective).1 (sr e ρ).injective
  let σ : κ ≃ₐ[κ₀] κ := AlgEquiv.ofBijective { sr e ρ with commutes' := fun c => sr_ιr e r ρ hd c } bij
  have hσ : ∀ y, σ y = sr e ρ y := fun _ => rfl
  have fix : IntermediateField.fixedField (Subgroup.zpowers σ) = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    have : sr e ρ y = y := by rw [← hσ]; exact hy ⟨σ, Subgroup.mem_zpowers σ⟩
    obtain ⟨c, rfl⟩ := mem_range_of_residue_fixed e r ρ hd y this
    exact IntermediateField.algebraMap_mem _ c
  have top : Subgroup.zpowers σ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers σ), fix, IntermediateField.fixingSubgroup_bot]
  have cardG : Nat.card Gal(κ/κ₀) = d := by rw [IsGalois.card_aut_eq_finrank, hf]
  have ord : orderOf σ = d := by
    rw [← Nat.card_zpowers, top, Subgroup.card_top, cardG]
  have hbij : Set.BijOn (fun j : ℕ => σ ^ j) (Finset.range d : Set ℕ) Set.univ := by
    refine ⟨fun _ _ => Set.mem_univ _, fun i hi j hj h => ?_, fun τ _ => ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact pow_injOn_Iio_orderOf (by rwa [ord]) (by rwa [ord]) h
    · have : τ ∈ Subgroup.zpowers σ := top ▸ Subgroup.mem_top τ
      obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 this)
      refine ⟨k % d, by simp [Nat.mod_lt _ hd], ?_⟩
      simp only [← hk]; rw [← ord, pow_mod_orderOf]
  have it : ∀ (j : ℕ) y, (σ ^ j) y = (sr e ρ)^[j] y := fun j y => by rw [AlgEquiv.coe_pow]; rfl
  refine ⟨σ.toRingEquiv, hσ, fun y => ⟨?_, ?_⟩⟩
  · change _ = algebraMap κ₀ κ _
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.prod_nbij (fun j => σ ^ j) (fun a ha => Finset.mem_univ _)
      hbij.injOn (by simpa using hbij.surjOn) (fun j _ => rfl)]
    simp [it]
  · change _ = algebraMap κ₀ κ _
    rw [trace_eq_sum_automorphisms, ← Finset.sum_nbij (fun j => σ ^ j) (fun a ha => Finset.mem_univ _)
      hbij.injOn (by simpa using hbij.surjOn) (fun j _ => rfl)]
    simp [it]
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

def GaloisNormProduct (x : Fv L w) : Fv L w := ∏ j ∈ Finset.range d, e.s^[j] x
theorem galoisNorm_mul (x x' : Fv L w) : GaloisNormProduct e (x * x') = GaloisNormProduct e x * GaloisNormProduct e x' := by
  simp only [GaloisNormProduct, iter_mul, Finset.prod_mul_distrib]
theorem galoisNorm_fixed (x : Fv L w) : e.s (GaloisNormProduct e x) = GaloisNormProduct e x := prod_fix e.s.toRingHom d (galois_iterate_degree e) x
theorem norm_Nm_eq_pow (x : Fv L w) : ‖GaloisNormProduct e x‖ = ‖x‖ ^ d := norm_N e x
theorem galoisNorm_continuous : Continuous (GaloisNormProduct e) := by
  have hs : Continuous e.s := (AddMonoidHomClass.isometry_of_norm e.s e.ns).continuous
  exact continuous_finset_prod _ fun j _ => hs.iterate j
theorem norm_prod_one_add_sub_sum_le_sq {K : Type} [Field K] [NumberField K] {v : Pl K} (S : Finset ℕ) (a : ℕ → Fv K v) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ∀ j ∈ S, ‖a j‖ ≤ ε) : ‖∏ j ∈ S, (1 + a j) - 1 - ∑ j ∈ S, a j‖ ≤ ε ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; positivity
  | insert i S hi ih =>
    have hS := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i S)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    set E := ∏ j ∈ S, (1 + a j) - 1 - ∑ j ∈ S, a j
    have hsum : ‖∑ j ∈ S, a j‖ ≤ ε := norm_sum_le_of_le_local _ _ h0 fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have : (1 + a i) * ∏ j ∈ S, (1 + a j) - 1 - (a i + ∑ j ∈ S, a j) = E + a i * ∑ j ∈ S, a j + a i * E := by
      simp only [E]; ring
    rw [this]
    refine norm_add_le_of_le_local (norm_add_le_of_le_local hS ?_) ?_
    · rw [norm_mul, sq]; exact mul_le_mul hai hsum (norm_nonneg _) h0
    · rw [norm_mul]
      calc ‖a i‖ * ‖E‖ ≤ 1 * ε ^ 2 := mul_le_mul (hai.trans h1) hS (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
variable {κ₀ κ : Type} [Field κ₀] [Field κ] (r : Res (Fv F u) κ₀) (ρ : Res (Fv L w) κ) (hd : 0 < d)
theorem red_galoisNorm (x : closedUnitBallSubring₉ (Fv L w)) :
    ρ.red ⟨GaloisNormProduct e x, mem_b1 (by rw [norm_Nm_eq_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_closedUnitBallSubring_le_one x))⟩ =
      ∏ j ∈ Finset.range d, (sr e ρ)^[j] (ρ.red x) := by
  have : (⟨GaloisNormProduct e x, mem_b1 (by rw [norm_Nm_eq_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_closedUnitBallSubring_le_one x))⟩ : closedUnitBallSubring₉ (Fv L w)) =
      ∏ j ∈ Finset.range d, (sb e)^[j] x := Subtype.ext <| by
    change _ = (closedUnitBallSubring₉ (Fv L w)).subtype _
    rw [map_prod]; simp [GaloisNormProduct, coe_sb_iterate]
  rw [this, map_prod]; simp [residueGalois_iterate_red]
theorem red_galoisTrace (x : closedUnitBallSubring₉ (Fv L w)) :
    ρ.red ⟨∑ j ∈ Finset.range d, e.s^[j] x, mem_b1 (norm_sum_le_of_le_local _ _ zero_le_one fun j _ => by
      rw [iterate_norm]; exact norm_coe_closedUnitBallSubring_le_one x)⟩ = ∑ j ∈ Finset.range d, (sr e ρ)^[j] (ρ.red x) := by
  have : (⟨∑ j ∈ Finset.range d, e.s^[j] x, mem_b1 (norm_sum_le_of_le_local _ _ zero_le_one fun j _ => by
      rw [iterate_norm]; exact norm_coe_closedUnitBallSubring_le_one x)⟩ : closedUnitBallSubring₉ (Fv L w)) = ∑ j ∈ Finset.range d, (sb e)^[j] x := Subtype.ext <| by
    change _ = (closedUnitBallSubring₉ (Fv L w)).subtype _
    rw [map_sum]; simp [coe_sb_iterate]
  rw [this, map_sum]; simp [residueGalois_iterate_red]
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

variable {κ₀ κ : Type} [Field κ₀] [Field κ] (r : Res (Fv F u) κ₀) (ρ : Res (Fv L w) κ) (hd : 0 < d)
theorem iterate_one_add_fixed_mul (j : ℕ) (p z : Fv L w) (hp : e.s p = p) : e.s^[j] (1 + p * z) = 1 + p * e.s^[j] z := by
  rw [← pow_apply, map_add, map_one, map_mul, pow_apply, pow_apply, Function.iterate_fixed hp]
include hd in
theorem exists_unit_norm_approx_succ (hq : qv w = qv u ^ d)
    (hT : ∀ c : κ₀, ∃ z : κ, ∑ j ∈ Finset.range d, (sr e ρ)^[j] z = ιr e r ρ hd c) {y : Fv F u} (hy : ‖y‖ = 1)
    (k : ℕ) {x : Fv L w} (hx1 : ‖x‖ = 1) (hx : ‖GaloisNormProduct e x - e.ι y‖ ≤ qv w ^ (-((k : ℤ) + 1))) :
    ∃ x', ‖x'‖ = 1 ∧ ‖GaloisNormProduct e x' - e.ι y‖ ≤ qv w ^ (-((k : ℤ) + 2)) := by
  have q0 := residueCard_pos₃ w
  set p := e.ι (unif u ^ ((k : ℤ) + 1)).val
  have hp : ‖p‖ = qv w ^ (-((k : ℤ) + 1)) := norm_map_uniformizer_zpow hq _
  have p0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; positivity)
  have ps : e.s p = p := (e.fix _).2 ⟨_, rfl⟩
  set c := (GaloisNormProduct e x - e.ι y) / p
  have hc1 : ‖c‖ ≤ 1 := by rw [norm_div, hp, div_le_one (by positivity)]; exact hx
  have cfix : e.s c = c := by simp only [c, map_div₀, map_sub, galoisNorm_fixed, ps, (e.fix _).2 ⟨y, rfl⟩]
  obtain ⟨c', hc'⟩ := (e.fix c).1 cfix
  have hc'1 : ‖c'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 (by rw [← e.nι, hc']; exact hc1)
  have hy1 : ‖y‖ ≤ 1 := hy.le
  set yb : closedUnitBallSubring₉ (Fv F u) := ⟨y, mem_b1 hy1⟩
  have y0r : r.red yb ≠ 0 := r.ne.2 hy
  obtain ⟨zr, hzr⟩ := hT (-(r.red ⟨c', mem_b1 hc'1⟩) / r.red yb)
  obtain ⟨z, rfl⟩ := ρ.surj zr
  set T := ∑ j ∈ Finset.range d, e.s^[j] z
  have hT1 : ‖T‖ ≤ 1 := norm_sum_le_of_le_local _ _ zero_le_one fun j _ => by rw [iterate_norm]; exact norm_coe_closedUnitBallSubring_le_one z
  have hN1 : ‖GaloisNormProduct e x‖ ≤ 1 := by rw [norm_Nm_eq_pow, hx1, one_pow]
  have key : ‖c + GaloisNormProduct e x * T‖ < 1 := by
    have hb : ‖c + GaloisNormProduct e x * T‖ ≤ 1 := norm_add_le_of_le_local hc1 (by rw [norm_mul]; exact mul_le_one₀ hN1 (norm_nonneg _) hT1)
    have e1 : ρ.red ⟨c + GaloisNormProduct e x * T, mem_b1 hb⟩ = ρ.red ⟨c, mem_b1 hc1⟩ + ρ.red ⟨GaloisNormProduct e x, mem_b1 hN1⟩ *
        ρ.red ⟨T, mem_b1 hT1⟩ := by rw [← map_mul, ← map_add]; rfl
    have e2 : ρ.red ⟨c, mem_b1 hc1⟩ = ιr e r ρ hd (r.red ⟨c', mem_b1 hc'1⟩) := by
      rw [ιr_red]; congr 1; exact Subtype.ext hc'.symm
    have e3 : ρ.red ⟨GaloisNormProduct e x, mem_b1 hN1⟩ = ιr e r ρ hd (r.red yb) := by
      rw [ιr_red]; refine ρ.eq.2 ?_
      change ‖GaloisNormProduct e x - e.ι y‖ < 1
      exact hx.trans_lt (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ w) (by omega))
    have e4 : ρ.red ⟨T, mem_b1 hT1⟩ = ιr e r ρ hd (-(r.red ⟨c', mem_b1 hc'1⟩) / r.red yb) := by
      rw [← hzr]; exact red_galoisTrace e ρ z
    have := (ρ.ker ⟨c + GaloisNormProduct e x * T, mem_b1 hb⟩).1 (by
      rw [e1, e2, e3, e4, ← map_mul, ← map_add]; field_simp; simp)
    exact this
  have key' := (SymplecticTransfer.norm_lt_one_iff _).1 key
  refine ⟨x * (1 + p * z), ?_, ?_⟩
  · have hpz : ‖p * z‖ < 1 := by
      rw [norm_mul, hp]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ w) (by omega)) (norm_coe_closedUnitBallSubring_le_one z)
    rw [norm_mul, hx1, one_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hpz.ne'),
      norm_one, max_eq_left hpz.le]
  · set E := ∏ j ∈ Finset.range d, (1 + p * e.s^[j] z) - 1 - ∑ j ∈ Finset.range d, p * e.s^[j] z
    have hE : ‖E‖ ≤ (qv w ^ (-((k : ℤ) + 1))) ^ 2 := norm_prod_one_add_sub_sum_le_sq _ _ (by positivity)
      (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ w).le (by omega)) fun j _ => by
        rw [norm_mul, hp, iterate_norm]; exact mul_le_of_le_one_right (by positivity) (norm_coe_closedUnitBallSubring_le_one z)
    have hNp : GaloisNormProduct e (1 + p * z) = 1 + p * T + E := by
      simp only [GaloisNormProduct, iterate_one_add_fixed_mul e _ _ _ ps, E, T, Finset.mul_sum]; ring
    have : GaloisNormProduct e (x * (1 + p * z)) - e.ι y = p * (c + GaloisNormProduct e x * T) + GaloisNormProduct e x * E := by
      rw [galoisNorm_mul, hNp]
      have : GaloisNormProduct e x - e.ι y = p * c := by simp only [c]; field_simp
      linear_combination this
    rw [this]
    refine norm_add_le_of_le_local ?_ ?_
    · rw [norm_mul, hp]
      calc qv w ^ (-((k : ℤ) + 1)) * ‖c + GaloisNormProduct e x * T‖ ≤ qv w ^ (-((k : ℤ) + 1)) * (qv w)⁻¹ :=
            mul_le_mul_of_nonneg_left key' (by positivity)
        _ = _ := by rw [← zpow_neg_one, ← zpow_add₀ q0.ne']; ring_nf
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hN1).trans (hE.trans ?_)
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le (by push_cast; omega)
end Elem
end SimpleTraceFormula
end
end
section
open NumberField Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Elem
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)

theorem nmU : NmU := by
  intro F L _ _ _ _ u w d e hd hq y hy
  obtain ⟨κ₀, _, _, ⟨r⟩⟩ := exists_res (Fv F u)
  obtain ⟨κ, _, _, ⟨ρ⟩⟩ := exists_res (Fv L w)
  obtain ⟨-, -, hNT⟩ := galois_residue_prod_eq_norm_and_sum_eq_trace e r ρ hd hq
  letI : Algebra κ₀ κ := (ιr e r ρ hd).toAlgebra
  have : FiniteDimensional κ₀ κ := Module.Finite.of_finite
  have hT : ∀ c : κ₀, ∃ z : κ, ∑ j ∈ Finset.range d, (sr e ρ)^[j] z = ιr e r ρ hd c := fun c => by
    obtain ⟨z, hz⟩ := Algebra.trace_surjective κ₀ κ c
    exact ⟨z, by rw [(hNT z).2, hz]⟩
  have q0 := residueCard_pos₃ w
  set S : ℕ → Set (Fv L w) := fun k => {x | ‖x‖ = 1 ∧ ‖GaloisNormProduct e x - e.ι y‖ ≤ qv w ^ (-((k : ℤ) + 1))}
  have cl : ∀ k, IsClosed (S k) := fun k => (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le ((galoisNorm_continuous e).sub continuous_const).norm continuous_const)
  have ne : ∀ k, (S k).Nonempty := fun k => by
    induction k with
    | zero =>
      set yb : closedUnitBallSubring₉ (Fv F u) := ⟨y, mem_b1 hy.le⟩
      obtain ⟨z, hz⟩ := FiniteField.norm_surjective κ₀ κ (r.red yb)
      obtain ⟨x₀, rfl⟩ := ρ.surj z
      have z0 : ρ.red x₀ ≠ 0 := fun h => by
        rw [h, Algebra.norm_zero] at hz; exact (r.ne (x := yb)).2 hy hz.symm
      refine ⟨x₀, ρ.ne.1 z0, ?_⟩
      have : ρ.red ⟨GaloisNormProduct e x₀, mem_b1 (by rw [norm_Nm_eq_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_closedUnitBallSubring_le_one x₀))⟩ =
          ρ.red (ιb e yb) := by rw [red_galoisNorm, (hNT _).1, hz, ιr_red]
      have h' : ‖GaloisNormProduct e x₀ - e.ι y‖ < 1 := by
        have h0 := ρ.eq.1 this; change ‖GaloisNormProduct e x₀ - e.ι y‖ < 1 at h0; exact h0
      have := (SymplecticTransfer.norm_lt_one_iff _).1 h'
      simpa using this
    | succ k ih =>
      obtain ⟨x, hx1, hx⟩ := ih
      obtain ⟨x', h1, h2⟩ := exists_unit_norm_approx_succ e r ρ hd hq hT hy k hx1 hx
      exact ⟨x', h1, by push_cast; rw [show -((k : ℤ) + 1 + 1) = -((k : ℤ) + 2) by ring]; exact h2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k x h => ⟨h.1, h.2.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le (by push_cast; omega))⟩) ne
    ((isCompact_closedBall (0 : Fv L w) 1).of_isClosed_subset (cl 0) fun x h => by simp [h.1.le])
    cl
  simp only [Set.mem_iInter] at hx
  refine ⟨x, sub_eq_zero.1 (small fun k => ?_)⟩
  calc qv w ^ (k : ℤ) * ‖GaloisNormProduct e x - e.ι y‖ ≤ qv w ^ (k : ℤ) * qv w ^ (-((k : ℤ) + 1)) :=
        mul_le_mul_of_nonneg_left (hx k).2 (by positivity)
    _ ≤ 1 := by rw [← zpow_add₀ q0.ne']; exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ w).le (by omega)
end Elem
end SimpleTraceFormula
end
end
section
namespace SimpleTraceFormula
theorem elem : LocalTwistedCentraliserProperties → Elem := Elem.elem_of Elem.nmU
end SimpleTraceFormula
end

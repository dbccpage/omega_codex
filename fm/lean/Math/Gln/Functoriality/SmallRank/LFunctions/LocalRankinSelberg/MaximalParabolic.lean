import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.JacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.DescendingProductExponents
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.TwoBlockParabolic
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg PiTensorProduct
open AutomorphicComparison (Rp GLv)
section ten
variable {r : ℕ} {Y : Fin (r + 1) → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
def ContractFirstFactor (l : Y 0 →ₗ[ℂ] ℂ) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ⨂[ℂ] j : Fin r, Y j.succ :=
  lift (LinearMap.uncurryLeft (l.smulRight (tprod ℂ)))
def InsertFirstFactor (y : Y 0) : (⨂[ℂ] j : Fin r, Y j.succ) →ₗ[ℂ] ⨂[ℂ] i, Y i := lift ((PiTensorProduct.tprod ℂ).curryLeft y)
theorem Ctr_t (l : Y 0 →ₗ[ℂ] ℂ) (x) : ContractFirstFactor l (tprod ℂ x) = l (x 0) • tprod ℂ (fun j : Fin r => x j.succ) := by
  simp [ContractFirstFactor]; rfl
theorem Ins_t (y : Y 0) (x) : InsertFirstFactor y (tprod ℂ x) = tprod ℂ (Fin.cons y x : ∀ i, Y i) := by simp [InsertFirstFactor]
theorem Ctr_map (l : Y 0 →ₗ[ℂ] ℂ) (B : ∀ i, Module.End ℂ (Y i)) (w) :
    ContractFirstFactor l (map B w) = map (fun j : Fin r => B j.succ) (ContractFirstFactor (l ∘ₗ B 0) w) := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x => simp [Ctr_t]
  | add x y p q => simp [p, q]
theorem Ctr_smul (l : Y 0 →ₗ[ℂ] ℂ) (c : ℂ) (w) : ContractFirstFactor (c • l) w = c • ContractFirstFactor l w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x => simp [Ctr_t, smul_smul, mul_left_comm]
  | add x y p q => simp [p, q]
theorem Ins_map (y : Y 0) (B : ∀ i, Module.End ℂ (Y i)) (z) :
    map B (InsertFirstFactor y z) = InsertFirstFactor (B 0 y) (map (fun j : Fin r => B j.succ) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Ins_t, map_tprod]; congr 2; funext i; refine Fin.cases rfl (fun _ => rfl) i
  | add x y p q => simp [p, q]
theorem Ctr_Ins (l : Y 0 →ₗ[ℂ] ℂ) (y : Y 0) (z) : ContractFirstFactor l (InsertFirstFactor y z) = l y • z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x => simp [Ins_t, Ctr_t, smul_smul, mul_comm]
  | add x y p q => simp [p, q]
end ten
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {a b : ℕ}
def IsBlockUpperTriangular₄ (p : GG (a + b) v) (A : GG a v) (D : GG b v) : Prop := (∀ i j, p.val (.natAdd a i) (.castAdd b j) = 0) ∧
  (∀ i j, p.val (.castAdd b i) (.castAdd b j) = A.val i j) ∧ ∀ i j, p.val (.natAdd a i) (.natAdd a j) = D.val i j
variable {p p' : GG (a + b) v} {A A' : GG a v} {D D' : GG b v}
theorem IsBlockUpperTriangular₄.mul (h : IsBlockUpperTriangular₄ p A D) (h' : IsBlockUpperTriangular₄ p' A' D') : IsBlockUpperTriangular₄ (p * p') (A * A') (D * D') := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_add, h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2] <;> simp
theorem IsBlockUpperTriangular₄.inv (h : IsBlockUpperTriangular₄ p A D) : IsBlockUpperTriangular₄ p⁻¹ A⁻¹ D⁻¹ := by
  have e : ∀ i j, (p.val * (p⁻¹).val) i j = (1 : Matrix _ _ (Fv F v)) i j := fun i j => by rw [← Units.val_mul]; simp
  have e' : ∀ i j, ((p⁻¹).val * p.val) i j = (1 : Matrix _ _ (Fv F v)) i j := fun i j => by rw [← Units.val_mul]; simp
  have k : ∀ {κ : Type} {X Y : Matrix (Fin b) κ (Fv F v)}, (D.val * X : Matrix _ κ _) = Y → X = ((D⁻¹).val * Y : Matrix _ κ _) := fun e => by
    rw [← e, ← Matrix.mul_assoc, ← Units.val_mul]; simp
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine (congrFun₂ (k (X := of fun i j => (p⁻¹).val (.natAdd a i) (.castAdd b j)) (Y := 0) (Matrix.ext fun i j => ?_)) i j).trans (by simp)
    have := e (.natAdd a i) (.castAdd b j)
    rw [one_apply_ne (by simp [Fin.ext_iff]; omega)] at this
    simp only [mul_apply, Fin.sum_univ_add, h.1, h.2.2, zero_mul, Finset.sum_const_zero, zero_add] at this
    exact this
  · have : (of fun i j => (p⁻¹).val (.castAdd b i) (.castAdd b j)) * A.val = 1 := Matrix.ext fun i j => by
      have := e' (.castAdd b i) (.castAdd b j)
      simp only [mul_apply, Fin.sum_univ_add, h.1, h.2.1, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.trans (by simp [one_apply])
    have := congrArg (· * (A⁻¹).val) this
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, Matrix.one_mul] at this
    exact congrFun₂ this i j
  · refine (congrFun₂ (k (X := of fun i j => (p⁻¹).val (.natAdd a i) (.natAdd a j)) (Y := 1) (Matrix.ext fun i j => ?_)) i j).trans (by simp)
    have := e (.natAdd a i) (.natAdd a j)
    simp only [mul_apply, Fin.sum_univ_add, h.1, h.2.2, zero_mul, Finset.sum_const_zero, zero_add] at this
    exact this.trans (by simp [one_apply])
theorem IsBlockUpperTriangular₄.cong {m} (h : IsBlockUpperTriangular₄ p A D) (c : Cong v m p.val) : Cong v m A.val ∧ Cong v m D.val :=
  ⟨fun i j => by simpa [h.2.1, one_apply] using c (.castAdd b i) (.castAdd b j),
    fun i j => by simpa [h.2.2, one_apply] using c (.natAdd a i) (.natAdd a j)⟩
theorem isBlockUpperTriangular_lowerBlock (D : GG b v) : IsBlockUpperTriangular₄ (low a D) 1 D := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> rw [low_val]
  · rw [dif_neg (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega)]
  · rw [dif_neg (by simp)]; simp [one_apply]
  · rw [dif_pos (by simp)]; simp
theorem low_emb (A : GG a v) (D : GG b v) : low a D * emb (Nat.le_add_right a b) A = emb (Nat.le_add_right a b) A * low a D :=
  Units.ext (Matrix.ext fun i j => by
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_add, low_val, emb_val, upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [Fin.val_inj, fun i : Fin a => i.2.not_ge, (Nat.lt_add_right _ (Fin.is_lt _)).ne, (Nat.lt_add_right _ (Fin.is_lt _)).ne'])
theorem mem_Bx_of_cong_mul_lw {m : ℕ} (hm : 0 < m) (h : IsBlockUpperTriangular₄ p A D) {x : Fin b → Fin a → Fv F v}
    (c : Cong v m (p * lw (Nat.le_add_right a b) (of x)).val) : x ∈ MatrixNormBall v b a (-m) := by
  have e1 : ∀ i j, (lw (Nat.le_add_right a b) (of x)).val (.natAdd a i) (.castAdd b j) = x i j := fun i j => by
    rw [lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, dif_pos (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega)]; simp
  have e2 : ∀ i j, (lw (Nat.le_add_right a b) (of x)).val (.natAdd a i) (.natAdd a j) = (1 : Matrix _ _ (Fv F v)) i j :=
    fun i j => by rw [lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, dif_neg (by simp)]; simp [one_apply]
  have c1 : Cong v m D.val := fun i j => by
    have := c (.natAdd a i) (.natAdd a j)
    rw [Matrix.sub_apply, Units.val_mul, mul_apply, Fin.sum_univ_add] at this
    simp only [h.1, h.2.2, e2, zero_mul, Finset.sum_const_zero, zero_add] at this
    rw [← mul_apply, Matrix.mul_one] at this
    rw [Matrix.sub_apply]; convert this using 3; simp [one_apply]
  have c2 : ∀ i j, ‖(D.val * of x : Matrix _ (Fin a) _) i j‖ ≤ (qv v)⁻¹ ^ m := fun i j => by
    have := c (.natAdd a i) (.castAdd b j)
    rw [Matrix.sub_apply, one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero] at this
    rw [Units.val_mul, mul_apply, Fin.sum_univ_add] at this
    simp only [h.1, h.2.2, e1, zero_mul, Finset.sum_const_zero, zero_add] at this
    exact this
  intro i j
  have := norm_mul_entry_le_nonarchimedean zero_le_one (by have := residueCard_pos₃ v; positivity) (mem_integralGLSubgroup.1 (principalCongruenceSubgroupGL_le₄ m ((mem_principalCongruenceSubgroupGL_pos hm).2 c1))).2 c2 i j
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, one_mul, ← qn] at this
theorem lowerUnipotent_mem_principalCongruenceSubgroup {m : ℕ} (hm : 0 < m) {x : Fin b → Fin a → Fv F v} (h : x ∈ MatrixNormBall v b a (-m)) :
    lw (Nat.le_add_right a b) (of x) ∈ PrincipalCongruenceSubgroupGL v _ m := (mem_principalCongruenceSubgroupGL_pos hm).2 fun i j => by
  rw [lowerUnipotent_val₃, add_sub_cancel_left, lowerBlockMatrix_apply, ← qn]
  split_ifs
  · exact h _ _
  · exact norm_zero.le.trans (residueCard_zpow_pos _).le
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg PiTensorProduct E2
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Lc (rx reindexGL_val₅ rx_rx_symm det_reindexGL₂ mem_I)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {a b r : ℕ} {ψ : AddChar (Fv F v) Circle}
  {blk : Fin (a + b) → Fin (r + 1)} {mo su} {blk2 : Fin b → Fin r} {mo2 su2}
structure DropFirstBlockData (blk : Fin (a + b) → Fin (r + 1)) (mo su) (blk2 : Fin b → Fin r) (mo2 su2) where
  e : Fin a ≃ Blocks.B ⟨r + 1, blk, mo, su⟩ (0 : Fin (r + 1))
  f : ∀ j : Fin r, Blocks.B ⟨r, blk2, mo2, su2⟩ j ≃ Blocks.B ⟨r + 1, blk, mo, su⟩ j.succ
  h0 : ∀ i, blk (.castAdd b i) = 0
  h1 : ∀ i, blk (.natAdd a i) = (blk2 i).succ
  he : ∀ i, (e i).1 = .castAdd b i
  hf : ∀ j x, (f j x).1 = .natAdd a x.1
variable (R : DropFirstBlockData blk mo su blk2 mo2 su2)
abbrev DropFirstBlockData.β (_ : DropFirstBlockData blk mo su blk2 mo2 su2) : Blocks (a + b) := ⟨r + 1, blk, mo, su⟩
abbrev DropFirstBlockData.γ (_ : DropFirstBlockData blk mo su blk2 mo2 su2) : Blocks b := ⟨r, blk2, mo2, su2⟩
theorem DropFirstBlockData.rho_zero_eq_half : R.β.rho (0 : Fin (r + 1)) = b / 2 := by
  simp only [Blocks.rho, Finset.card_filter, Fin.sum_univ_add, R.h0, R.h1, Fin.succ_pos, Fin.not_lt_zero, lt_irrefl]
  simp
theorem DropFirstBlockData.rho_succ_eq_add (j : Fin r) : R.β.rho j.succ = -a / 2 + R.γ.rho j := by
  simp only [Blocks.rho, Finset.card_filter, Fin.sum_univ_add, R.h0, R.h1, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero]
  simp; ring
variable {l : ∀ i, GLv (R.β.B i) v} {q : GG (a + b) v} {D : GG b v}
abbrev DropFirstBlockData.tl (l : ∀ i, GLv (R.β.B i) v) (j : Fin r) : GLv (R.γ.B j) v := rx (R.f j).symm (l j.succ)
theorem DropFirstBlockData.split (h : R.β.HasLeviComponent l q) : ∃ D, IsBlockUpperTriangular₄ q (rx R.e.symm (l (0 : Fin (r + 1)))) D ∧ R.γ.HasLeviComponent (R.tl l) D := by
  have z : ∀ {l : ∀ i, GLv (R.β.B i) v} {q : GG (a + b) v}, R.β.HasLeviComponent l q → ∀ i j, q.val (.natAdd a i) (.castAdd b j) = 0 :=
    fun h i j => h.1 _ _ (by show blk _ < blk _; rw [R.h0, R.h1]; exact Fin.succ_pos _)
  have m : ∀ {p p' : GG (a + b) v}, (∀ i j, p.val (.natAdd a i) (.castAdd b j) = 0) → p * p' = 1 →
      ((of fun i j => p.val (.natAdd a i) (.natAdd a j)) * (of fun i j => p'.val (.natAdd a i) (.natAdd a j)) :
        Matrix (Fin b) (Fin b) (Fv F v)) = 1 :=
    fun {p p'} z e => Matrix.ext fun i j => by
      have := congrArg (fun g : GG (a + b) v => g.val (.natAdd a i) (.natAdd a j)) e
      simp only [Units.val_mul, mul_apply, Fin.sum_univ_add, z, zero_mul, Finset.sum_const_zero, zero_add] at this
      exact this.trans (by simp [one_apply])
  refine ⟨⟨_, _, m (z h) (mul_inv_cancel q), m (z h.inv) (inv_mul_cancel q)⟩, ⟨z h, fun i j => ?_, fun _ _ => rfl⟩,
    fun i j e => h.1 _ _ (by show blk _ < blk _; rw [R.h1, R.h1]; exact Fin.succ_lt_succ_iff.2 e), fun j x y => ?_⟩
  · rw [← R.he, ← R.he, h.2]; rfl
  · show q.val _ _ = _
    rw [← R.hf, ← R.hf, h.2]; rfl
def DropFirstBlockData.cs (x : GLv (R.β.B (0 : Fin (r + 1))) v) (l : ∀ j, GLv (R.γ.B j) v) : ∀ i : Fin (r + 1), GLv (R.β.B i) v :=
  Fin.cons x fun j => rx (R.f j) (l j)
theorem DropFirstBlockData.cs0 (x) (l : ∀ j, GLv (R.γ.B j) v) : R.cs x l 0 = x := rfl
theorem DropFirstBlockData.tl_cs_eq_self (x) (l : ∀ j, GLv (R.γ.B j) v) : R.tl (R.cs x l) = l := funext fun j => rx_rx_symm (R.f j).symm _
theorem DropFirstBlockData.low {l2 : ∀ j, GLv (R.γ.B j) v} (h : R.γ.HasLeviComponent l2 D) :
    R.β.HasLeviComponent (R.cs 1 l2) (low a D) := by
  have t := isBlockUpperTriangular_lowerBlock (a := a) D
  refine ⟨fun i j => ?_, fun i => Fin.cases (fun x y => ?_) (fun j x y => ?_) i⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [R.h0, R.h1, Fin.not_lt_zero, false_imp_iff, t.1, implies_true, t.2.2, Fin.succ_lt_succ_iff]
    exact h.1 i j
  · obtain ⟨x, rfl⟩ := R.e.surjective x; obtain ⟨y, rfl⟩ := R.e.surjective y
    rw [R.he, R.he, t.2.1]; simp [one_apply, DropFirstBlockData.cs]
  · obtain ⟨x, rfl⟩ := (R.f j).surjective x; obtain ⟨y, rfl⟩ := (R.f j).surjective y
    rw [R.hf, R.hf, t.2.2, h.2]; simp [reindexGL_val₅, DropFirstBlockData.cs]
theorem DropFirstBlockData.emb (A : GG a v) : R.β.HasLeviComponent (R.cs (rx R.e A) 1) (emb (Nat.le_add_right a b) A) := by
  refine ⟨fun i j e => ?_, fun i => Fin.cases (fun x y => ?_) (fun j x y => ?_) i⟩
  · rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg, one_apply_ne (by rintro rfl; exact lt_irrefl _ e)]
    rintro ⟨p, -⟩
    rw [show i = .castAdd b ⟨i, p⟩ from rfl] at e
    exact Fin.not_lt_zero _ (e.trans_eq (R.h0 _))
  · obtain ⟨x, rfl⟩ := R.e.surjective x; obtain ⟨y, rfl⟩ := R.e.surjective y
    rw [R.he, R.he, emb_val, upperLeftEmbedMatrix_apply, dif_pos (by simp)]; simp [reindexGL_val₅, DropFirstBlockData.cs]
  · obtain ⟨x, rfl⟩ := (R.f j).surjective x; obtain ⟨y, rfl⟩ := (R.f j).surjective y
    rw [R.hf, R.hf, emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]; simp [one_apply, Subtype.ext_iff, DropFirstBlockData.cs]
variable (π : ∀ i, Rp (GLv (R.β.B i) v))
abbrev DropFirstBlockData.tp (j : Fin r) : Rp (GLv (R.γ.B j) v) := reidx (R.f j) (π j.succ)
theorem DropFirstBlockData.act (h : R.γ.HasLeviComponent (R.tl l) D) : ∃ c : ℂ, Lc.act R.γ (R.tp π) 0 (R.tl l) = c • map (fun j : Fin r => (π j.succ).π (l j.succ)) ∧
    Lc.act R.β π 0 l = (nd (b / 2) (rx R.e.symm (l (0 : Fin (r + 1)))) * nd (-a / 2) D * c) • map fun i => (π i).π (l i) := by
  refine ⟨_, by simp only [Lc.act, Lc.reidx_pi, rx_rx_symm]; rfl, ?_⟩
  rw [Lc.act, Fin.prod_univ_succ, nd, nd, h.det, norm_prod, Lc.cpow_prod _ _ fun _ => norm_nonneg _, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp only [Pi.zero_apply, zero_add, R.rho_zero_eq_half, R.rho_succ_eq_add, det_reindexGL₂, Complex.cpow_add _ _ (Lc.norm_det_ne_zero _)]
variable {π}
def DropFirstBlockData.C (lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ) : (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] ⨂[ℂ] j, (R.tp π j).Y :=
  ContractFirstFactor (Y := fun i => (π i).Y) lam
def DropFirstBlockData.I (y : (π (0 : Fin (r + 1))).Y) : (⨂[ℂ] j, (R.tp π j).Y) →ₗ[ℂ] ⨂[ℂ] i, (π i).Y := InsertFirstFactor (Y := fun i => (π i).Y) y
theorem DropFirstBlockData.contract_insert (lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ) (y z) : R.C lam (R.I y z) = lam y • z :=
  Ctr_Ins (Y := fun i => (π i).Y) lam y z
theorem DropFirstBlockData.C_smul (lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ) (c : ℂ) (z) : R.C (c • lam) z = c • R.C lam z :=
  Ctr_smul (Y := fun i => (π i).Y) lam c z
theorem DropFirstBlockData.levi_action_insertion (h : R.γ.HasLeviComponent (R.tl l) D) (y : (π (0 : Fin (r + 1))).Y) (z) :
    Lc.act R.β π 0 l (R.I y z) = (nd (b / 2) (rx R.e.symm (l (0 : Fin (r + 1)))) * nd (-a / 2) D) •
      R.I ((π (0 : Fin (r + 1))).π (l (0 : Fin (r + 1))) y) (Lc.act R.γ (R.tp π) 0 (R.tl l) z) := by
  obtain ⟨c, p1, p2⟩ := R.act π h
  rw [p1, p2, mul_smul]
  exact congrArg _ ((congrArg _ (Ins_map _ _ _)).trans (map_smul (R.I _) c _).symm)
theorem DropFirstBlockData.levi_action_contraction (h : R.γ.HasLeviComponent (R.tl l) D) (lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ) (w) :
    R.C lam (Lc.act R.β π 0 l w) = (nd (b / 2) (rx R.e.symm (l (0 : Fin (r + 1)))) * nd (-a / 2) D) •
      Lc.act R.γ (R.tp π) 0 (R.tl l) (R.C (lam ∘ₗ (π (0 : Fin (r + 1))).π (l (0 : Fin (r + 1)))) w) := by
  obtain ⟨c, p1, p2⟩ := R.act π h
  rw [p1, p2, LinearMap.smul_apply, map_smul, mul_smul]
  exact congrArg _ (congrArg _ (Ctr_map _ _ _))
theorem nd_half_mul_nd_neg_half (p : GG b v) : nd (a / 2) p * nd (-a / 2) p = 1 := by
  rw [← normDetPow_add, ← add_div, add_neg_cancel, zero_div, normDetPow_zero]
def DropFirstBlockData.res (lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ) : AutomorphicComparison.ParabolicInducedSpace R.β π 0 →ₗ[ℂ] AutomorphicComparison.ParabolicInducedSpace R.γ (R.tp π) 0 where
  toFun f := ⟨fun h => nd (a / 2) h • R.C lam (f.1 (Ja.low a h)), mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq (by
      filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem _), (low_cont.tendsto' 1 1 (map_one _)).eventually
        (IsOpen.mem_nhds (mem_I.1 f.2).1 (rightTranslate_one₃ f.1))] with k p q
      funext h
      simp only [rt, normDetPow_mul, normDetPow_of_mem_integralGL _ p, mul_one, map_mul]
      exact congrArg (fun x => _ • R.C lam x) (congrFun q _)), fun l p g h => by
    rw [map_mul, (mem_I.1 f.2).2 _ _ _ (R.low h), R.levi_action_contraction (D := p) ((R.tl_cs_eq_self 1 l).symm ▸ h), R.tl_cs_eq_self, R.cs0, map_one, map_one,
      normDetPow_of_mem_integralGL _ (one_mem _), map_smul, smul_smul, normDetPow_mul]
    congr 1
    linear_combination nd (a / 2) g * nd_half_mul_nd_neg_half (a := a) p⟩⟩
  map_add' x y := Subtype.ext (funext fun h => by simp)
  map_smul' c x := Subtype.ext (funext fun h => by simp [smul_comm c])
variable {lam : (π (0 : Fin (r + 1))).Y →ₗ[ℂ] ℂ}
theorem DropFirstBlockData.res_val (f h) : (R.res lam f).1 h = nd (a / 2) h • R.C lam (f.1 (Ja.low a h)) := rfl
theorem DropFirstBlockData.res_low (f) (D : GG b v) : R.res lam (BernsteinZelevinskyTheory.BlockInducedRepresentation π (Ja.low a D) f) = nd (-a / 2) D • BernsteinZelevinskyTheory.BlockInducedRepresentation (β := R.γ) (R.tp π) D (R.res lam f) :=
  Subtype.ext (funext fun h => by
    have := nd_half_mul_nd_neg_half (a := a) D
    show nd _ h • R.C lam (f.1 (_ * _)) = nd _ D • (R.res lam f).1 (h * D)
    rw [R.res_val, smul_smul, normDetPow_mul, map_mul]; congr 1
    linear_combination (-nd (a / 2) h) * this)
theorem DropFirstBlockData.res_emb (w : IsWhittakerFunctionalGL (reidx R.e (π (0 : Fin (r + 1)))).π ψ lam) {u : GG a v} (hu : UniT u) (f) :
    R.res lam (BernsteinZelevinskyTheory.BlockInducedRepresentation π (MirabolicRankinSelberg.emb (Nat.le_add_right a b) u) f) = (ψ (supA u.val) : ℂ) • R.res lam f :=
  Subtype.ext (funext fun h => by
    have k : lam ∘ₗ (π (0 : Fin (r + 1))).π (rx R.e u) = (ψ (supA u.val) : ℂ) • lam := LinearMap.ext (w u hu)
    show nd _ h • R.C lam (f.1 (_ * _)) = (ψ _ : ℂ) • (R.res lam f).1 h
    rw [low_emb, (mem_I.1 f.2).2 _ _ _ (R.emb u), R.levi_action_contraction (D := 1) (by rw [R.tl_cs_eq_self]; exact Blocks.HasLeviComponent.one), R.tl_cs_eq_self, R.cs0,
      Lc.act_one, k, R.C_smul, show nd (b / 2) (rx R.e.symm (rx R.e u)) = 1 by simp [nd, det_reindexGL₂, hu.det],
      normDetPow_of_mem_integralGL (v := v) _ (one_mem _), one_mul, one_smul, R.res_val, smul_comm])
theorem DropFirstBlockData.sec (hs : Smooth (π (0 : Fin (r + 1))).π) {y} (e : lam y = 1) (f2 : AutomorphicComparison.ParabolicInducedSpace R.γ (R.tp π) 0) : ∀ᶠ m : ℕ in atTop,
    ∃ f, ∀ x, R.res lam (BernsteinZelevinskyTheory.BlockInducedRepresentation π (lw (Nat.le_add_right a b) (of x)) f) = (MatrixNormBall v b a (-m)).indicator (fun _ => f2) x := by
  classical
  obtain ⟨m1, h1⟩ := exists_principalCongruenceSubgroupGL (((Lc.continuous_reindexGL₇ R.e).tendsto' 1 1 (map_one _)).eventually (Jac.smooth_iff.1 hs y))
  obtain ⟨m2, h2⟩ := exists_principalCongruenceSubgroupGL (IsOpen.mem_nhds (mem_I.1 f2.2).1 (rightTranslate_one₃ f2.1))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop m1, eventually_ge_atTop m2] with m m0 l1 l2
  let Fn := fun (A : GG a v) (D : GG b v) => (nd (b / 2) A * nd (-a / 2) D) •
    R.I ((π (0 : Fin (r + 1))).π (rx R.e A) y) (f2.1 D)
  let C : GG (a + b) v → Prop := fun g => ∃ x : GG a v × GG b v, ∃ p, IsBlockUpperTriangular₄ p x.1 x.2 ∧ p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v _ m
  let f := fun g => if h : C g then Fn h.choose.1 h.choose.2 else 0
  have hf : ∀ g p A D, IsBlockUpperTriangular₄ p A D → p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v _ m → f g = Fn A D := fun g p A D t k => by
    have d : C g := ⟨(A, D), p, t, k⟩
    obtain ⟨p', t', k'⟩ := d.choose_spec
    simp only [f, dif_pos d]
    generalize d.choose.1 = A' at *
    generalize d.choose.2 = D' at *
    have c := (t.inv.mul t').cong (by simpa [mul_assoc] using (mul_mem k (inv_mem k')).1)
    have c1 := (mem_principalCongruenceSubgroupGL_pos m0).2 c.1
    have c2 := (mem_principalCongruenceSubgroupGL_pos m0).2 c.2
    rw [← mul_inv_cancel_left A A', ← mul_inv_cancel_left D D']
    simp only [Fn, normDetPow_mul _ A, normDetPow_mul _ D, normDetPow_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ m c1), normDetPow_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ m c2), mul_one, map_mul (rx _) A,
      pi_mul _ (rx _ (A⁻¹ * A')), show (π (0 : Fin (r + 1))).π (rx R.e (A⁻¹ * A')) y = y from h1 _ (principalCongruenceSubgroupGL_anti l1 c1),
      show f2.1 (D * (D⁻¹ * D')) = f2.1 D from congrFun (h2 _ (principalCongruenceSubgroupGL_anti l2 c2)) D]
  have nC : ∀ g, ¬ C g → f g = 0 := fun g h => dif_neg h
  refine ⟨⟨f, mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, fun j hj => funext fun g => ?_⟩, fun l q g h => ?_⟩⟩, fun x =>
    Subtype.ext (funext fun h => ?_)⟩
  · by_cases c : C g
    · obtain ⟨x, p, t, k⟩ := c
      exact (hf _ p _ _ t (by rw [← mul_assoc]; exact mul_mem k hj)).trans (hf _ p _ _ t k).symm
    · exact (nC _ fun ⟨x, p, t, k⟩ => c ⟨x, p, t, by simpa [mul_assoc] using mul_mem k (inv_mem hj)⟩).trans (nC _ c).symm
  · obtain ⟨D, t0, i⟩ := R.split h
    by_cases c : C g
    · obtain ⟨x, p, t, k⟩ := c
      rw [hf _ _ _ _ (t0.mul t) (by simpa [mul_assoc] using k), hf _ p _ _ t k]
      simp only [Fn, (mem_I.1 f2.2).2 _ _ _ i, map_smul, R.levi_action_insertion i, normDetPow_mul, map_mul, rx_rx_symm,
        Module.End.mul_apply, smul_smul]
      congr 1; ring
    · rw [nC _ c, map_zero]
      exact nC _ fun ⟨x, p, t, k⟩ => c ⟨(_, _), _, t0.inv.mul t, by simpa [mul_assoc] using k⟩
  show nd _ h • R.C lam (f (_ * _)) = _
  by_cases c : x ∈ MatrixNormBall v b a (-m)
  · have := nd_half_mul_nd_neg_half (a := a) h
    rw [Set.indicator_of_mem c, hf _ _ _ _ (isBlockUpperTriangular_lowerBlock h) (by simpa using lowerUnipotent_mem_principalCongruenceSubgroup m0 c)]
    simp only [Fn, map_smul, R.contract_insert, map_one, Module.End.one_apply, e, normDetPow_of_mem_integralGL _ (one_mem _), one_mul, one_smul, smul_smul, this]
  · rw [Set.indicator_of_notMem c, nC _ fun ⟨z, p, t, k⟩ => c (mem_Bx_of_cong_mul_lw m0 (t.inv.mul (isBlockUpperTriangular_lowerBlock h))
      (by rw [mul_assoc]; exact k.1)), map_zero, smul_zero]; rfl
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg PiTensorProduct E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {a b r : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
theorem four_ball (h : Cond ψ c) (l : ℤ) (ξ : Fin b → Fv F v) :
    ∫ x, (MatrixNormBall v b (a + 1) l).indicator (fun x => (ψ⁻¹ (ξ ⬝ᵥ fun i => x i 0) : ℂ)) x ∂mM v b (a + 1) =
      (mM v b (a + 1)).real (MatrixNormBall v b (a + 1) l) * (ind b v (c - l)).1 ξ := by
  have nb : ∀ x ∈ MatrixNormBall v b (a + 1) l, ‖fun i => x i 0‖ ≤ qv v ^ l := fun x hx =>
    (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 fun i => hx i 0
  by_cases e : ‖ξ‖ ≤ qv v ^ (c - l)
  · rw [show (ind b v (c - l)).1 ξ = 1 from if_pos e, integral_indicator (isOpen_matrixNormBall l).measurableSet,
      setIntegral_congr_fun (g := fun _ => 1) (isOpen_matrixNormBall l).measurableSet fun x hx => by
        simp only [AddChar.inv_apply', dotProduct_comm ξ, h.dot_triv (nb x hx) e]; simp]
    simp
  · obtain ⟨t, t1, t2⟩ := h.exists_dot (not_le.1 e)
    let z : Fin b → Fin (a + 1) → Fv F v := fun i j => if j = 0 then t i else 0
    have zb : z ∈ MatrixNormBall v b (a + 1) l := fun i j => by
      simp only [z]; split_ifs
      · exact (norm_le_pi_norm t i).trans t1
      · exact norm_zero.le.trans (residueCard_zpow_pos _).le
    rw [show (ind b v (c - l)).1 ξ = 0 from if_neg e, mul_zero]
    have := integral_add_right_eq_self (μ := mM v b (a + 1))
      ((MatrixNormBall v b (a + 1) l).indicator (fun x => (ψ⁻¹ (ξ ⬝ᵥ fun i => x i 0) : ℂ))) z
    rw [show (fun x => (MatrixNormBall v b (a + 1) l).indicator (fun x => (ψ⁻¹ (ξ ⬝ᵥ fun i => x i 0) : ℂ)) (x + z)) = fun x =>
      (ψ⁻¹ (t ⬝ᵥ ξ) : ℂ) * (MatrixNormBall v b (a + 1) l).indicator (fun x => (ψ⁻¹ (ξ ⬝ᵥ fun i => x i 0) : ℂ)) x from funext fun x => by
        by_cases p : x ∈ MatrixNormBall v b (a + 1) l
        · rw [Set.indicator_of_mem p, Set.indicator_of_mem (show x + z ∈ MatrixNormBall v b (a + 1) l from fun i j => norm_add_le_of_le_local (p i j) (zb i j)),
            show (fun i => (x + z) i 0) = t + fun i => x i 0 from funext fun i => by simp [z, add_comm], dotProduct_add,
            AddChar.map_add_eq_mul, Circle.coe_mul, dotProduct_comm]
        · rw [Set.indicator_of_notMem p, Set.indicator_of_notMem fun q => p fun i j => by
            simpa using norm_sub_le_of_le_local (q i j) (zb i j), mul_zero], integral_const_mul] at this
    by_contra k
    exact t2 (by simpa [AddChar.map_neg_eq_inv] using (mul_eq_right₀ k).1 this)
abbrev gx (g : GG b v) (x : Matrix (Fin b) (Fin a) (Fv F v)) : Matrix (Fin b) (Fin a) (Fv F v) := HMul.hMul g.val x
theorem gx_gx_inv (g : GG b v) (x : Matrix (Fin b) (Fin a) (Fv F v)) : gx g (gx g⁻¹ x) = x := by
  rw [gx, gx, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
theorem jf_low_gx_eq {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GG (a + 1 + (b + 1)) v) V) (L : V →ₗ[ℂ] ℂ) (y)
    (g : GG (b + 1) v) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) (Fv F v)) : jacquetIntegrand ψ ρ L (ρ (low (a + 1) g) y) (gx g x) =
      L (ρ (low (a + 1) g) (ρ (lw (Nat.le_add_right _ _) x) y)) * ψ⁻¹ (cornerEntry (gx g x)) := by
  have := lowerUnipotent_mul_lowerBlock (a := a + 1) g (gx g x)
  rw [show HMul.hMul (g⁻¹).val (gx g x) = x from gx_gx_inv g⁻¹ x] at this
  rw [jacquetIntegrand, ← pi_mul, ← pi_mul]
  exact congrArg (fun h => L (ρ h y) * _) this
theorem drop_abs {V V2 : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V2] [Module ℂ V2]
    {ρ : Representation ℂ (GG (a + 1 + (b + 1)) v) V} {ρ2 : Representation ℂ (GG (b + 1) v) V2} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (hs : Smooth ρ) (r : V →ₗ[ℂ] V2) {L : V2 →ₗ[ℂ] ℂ} (hL : IsWhittakerFunctionalGL ρ2 ψ L)
    (r1 : ∀ u, UniT u → ∀ f, r (ρ (emb (Nat.le_add_right _ _) u) f) = (ψ (supA u.val) : ℂ) • r f)
    (r2 : ∀ f D, r (ρ (low (a + 1) D) f) = nd (-((a + 1 : ℕ) : ℂ) / 2) D • ρ2 D (r f)) {f2}
    (r3 : ∀ᶠ m : ℕ in atTop, ∃ f, ∀ x, r (ρ (lw (Nat.le_add_right _ _) (of x)) f) =
      (MatrixNormBall v (b + 1) (a + 1) (-m)).indicator (fun _ => f2) x) (T : ℤ) : ∃ Λ, IsWhittakerFunctionalGL ρ ψ Λ ∧ ∃ y, ∃ Φ : SchwartzBruhatSpace (b + 1) v,
      (∀ x, ‖x‖ ≤ qv v ^ T → Φ.1 x = 1) ∧ ∀ g : GG (b + 1) v, Λ (ρ (emb (Nat.le_add_left _ _) g) y) =
        L (ρ2 g f2) * Φ.1 (eA _ _ ᵥ* g.val) * nd (((a + 1 : ℕ) : ℂ) / 2) g := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  obtain ⟨Λ, p, q⟩ := jac_int (ρ := ρ) (L := L ∘ₗ r) hc hs
    (fun u hu f => by simp only [LinearMap.comp_apply, r1 u hu, map_smul, smul_eq_mul]) fun u hu f => by
      rw [LinearMap.comp_apply, r2, show nd _ u = 1 by simp [nd, hu.det], one_smul]; exact hL u hu _
  obtain ⟨m, ⟨f, hf⟩, hm⟩ := (r3.and (eventually_ge_atTop (T - c).toNat)).exists
  let vol : ℂ := (mM v (b + 1) (a + 1)).real (MatrixNormBall v (b + 1) (a + 1) (-m))
  have v0 : vol ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(isOpen_matrixNormBall _).measure_ne_zero _
    ⟨0, fun _ _ => norm_zero.le.trans (residueCard_zpow_pos _).le⟩, (isCompact_matrixNormBall _).measure_lt_top.ne⟩)
  refine ⟨Λ, p, vol⁻¹ • ρ (permGL _ (sw _ _)) f, ind _ v (c - -m),
    fun x hx => if_pos (hx.trans (residueCard_zpow_mono (by omega))), fun g => ?_⟩
  have k : ∀ x, jacquetIntegrand ψ ρ (L ∘ₗ r) (ρ (low (a + 1) g) f) (gx g (of x)) =
      nd (-((a + 1 : ℕ) : ℂ) / 2) g * L (ρ2 g f2) * (MatrixNormBall v (b + 1) (a + 1) (-m)).indicator
        (fun x => (ψ⁻¹ ((eA _ _ ᵥ* g.val) ⬝ᵥ fun i => x i 0) : ℂ)) x := fun x => by
    rw [jf_low_gx_eq, LinearMap.comp_apply, r2, hf]
    by_cases e : x ∈ MatrixNormBall v (b + 1) (a + 1) (-m)
    · rw [Set.indicator_of_mem e, Set.indicator_of_mem e, L.map_smul]
      refine congrArg₂ (· * ·) (smul_eq_mul _ _) (congrArg (fun t => ((ψ⁻¹ t : Circle) : ℂ)) ?_)
      simp only [cornerEntry, mul_apply, dotProduct, MirabolicRankinSelberg.lastBasisVector_vecMul₂, of_apply]
    · simp [Set.indicator_of_notMem e]
  have := q (ρ (low (a + 1) g) f) (by
    refine HasCompactSupport.intro ((isCompact_matrixNormBall (-m)).image (f := fun x => of.symm (gx g (of x)))
      (show Continuous fun x => gx g x from continuous_const.matrix_mul continuous_id)) fun x hx => ?_
    have := k (of.symm (gx g⁻¹ (of x)))
    rwa [Set.indicator_of_notMem (a := of.symm (gx g⁻¹ (of x))) fun e => hx ⟨_, e, gx_gx_inv g (of x)⟩, mul_zero, Equiv.apply_symm_apply, gx_gx_inv] at this)
  have i := int_left' g (jacquetIntegrand ψ ρ (L ∘ₗ r) (ρ (low (a + 1) g) f))
  simp only [k, integral_const_mul, four_ball h] at i
  rw [← this, ← pi_mul, show permGL _ (sw _ _) * low (a + 1) g = emb (Nat.le_add_left _ _) g * permGL _ (sw _ _) by
    rw [low, MonoidHom.comp_apply, blockSwapConj_eq]; simp [← mul_assoc], pi_mul] at i
  have n0 := norm_det_ne_zero_complex g
  have e : nd (((a + 1 : ℕ) : ℂ) / 2) g = (‖g.val.det‖ : ℂ) ^ (a + 1) * nd (-((a + 1 : ℕ) : ℂ) / 2) g := by
    rw [← Complex.cpow_natCast, show (‖g.val.det‖ : ℂ) ^ ((a + 1 : ℕ) : ℂ) = nd _ g from rfl, ← normDetPow_add]; congr 1; ring
  rw [LinearMap.map_smul, Λ.map_smul, smul_eq_mul, e, inv_mul_eq_iff_eq_mul₀ v0]
  rw [Complex.ofReal_inv, Complex.ofReal_pow, eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ n0)] at i
  rw [i]; ring
theorem exists_whittaker_restrict_drop_first_block {blk : Fin (a + 1 + (b + 1)) → Fin (r + 1)} {mo su} {blk2 : Fin (b + 1) → Fin r} {mo2 su2}
    (R : DropFirstBlockData blk mo su blk2 mo2 su2) (mono : StrictMono R.e) {π : ∀ i, Rp (GLv (R.β.B i) v)} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (hs : Smooth (π (0 : Fin (r + 1))).π) (gn : BernsteinZelevinskyTheory.IsGenericRepresentation ψ (π (0 : Fin (r + 1))).π) :
    ∀ W2 ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct R.γ (R.tp π)) ψ, ∀ T : ℤ, ∃ W ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct R.β π) ψ, ∃ Φ : SchwartzBruhatSpace (b + 1) v,
      (∀ x, ‖x‖ ≤ qv v ^ T → Φ.1 x = 1) ∧ ∀ g : GG (b + 1) v,
        W (emb (Nat.le_add_left _ _) g) = W2 g * Φ.1 (eA _ _ ᵥ* g.val) * nd (((a + 1 : ℕ) : ℂ) / 2) g := by
  rintro _ ⟨L, hL, f2, rfl⟩ T
  obtain ⟨lam, l0, w⟩ := gn
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 l0
  replace w : IsWhittakerFunctionalGL (reidx R.e (π (0 : Fin (r + 1)))).π ψ lam := by
    let e := mono.orderIsoOfSurjective _ R.e.surjective
    rw [show R.e = e.toEquiv from Equiv.ext fun _ => rfl]
    exact fun u hu y => (w _ ((GelfandKazhdan.rI_unitriangular_iff_uniT e u).2 hu) y).trans (by rw [GelfandKazhdan.supA_rI]; rfl)
  obtain ⟨Λ, p, z, Φ, q⟩ := drop_abs (ρ := BernsteinZelevinskyTheory.BlockInducedRepresentation π) (ρ2 := BernsteinZelevinskyTheory.BlockInducedRepresentation (β := R.γ) (R.tp π)) hc h1 Red.smooth_induced_rep (R.res lam) (L := L) hL
    (fun u hu => R.res_emb w hu) R.res_low
    (R.sec hs (lam := lam) (y := (lam y)⁻¹ • y) (by rw [map_smul]; exact inv_mul_cancel₀ hy) f2) T
  exact ⟨_, ⟨Λ, p, z, rfl⟩, Φ, q⟩
theorem drop {n : ℕ} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ∀ i, (π i).Good)
    (r2 : 2 ≤ β.r) (gn : BernsteinZelevinskyTheory.IsGenericRepresentation ψ (π ⟨0, by omega⟩).π) :
    ∃ (n2 : ℕ) (h : n2 < n) (β2 : Blocks n2) (hr : β2.r + 1 = β.r) (f : ∀ j : Fin β2.r, β2.B j ≃ β.B (j.succ.cast hr)),
      ∀ W2 ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β2 fun j => reidx (f j) (π _)) ψ, ∀ R : ℤ, ∃ W ∈ AutomorphicRepresentationsGL.Wh (parabolicProduct β π) ψ, ∃ Φ : SchwartzBruhatSpace n2 v,
        (∀ x, ‖x‖ ≤ qv v ^ R → Φ.1 x = 1) ∧ ∀ a : MirabolicRankinSelberg.GG n2 v,
          W (MirabolicRankinSelberg.emb h.le a) = W2 a * Φ.1 (eA n2 _ ᵥ* a.val) * E2.nd (((n : ℂ) - n2) / 2) a := by
  classical
  obtain ⟨r, blk, mo, su⟩ := β
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by simp only at r2; omega⟩
  obtain ⟨a, b, rfl, h0⟩ : ∃ a b, n = a + 1 + (b + 1) ∧ ∀ i, blk i = 0 ↔ i.val < a + 1 := by
    obtain ⟨i1, e1⟩ := su ⟨1, r2⟩
    obtain ⟨i0, e0⟩ := su 0
    obtain ⟨j, p, q⟩ := (Finset.univ.filter fun i => blk i ≠ 0).exists_min_image id ⟨i1, by simp [e1]⟩
    have k : ∀ i, blk i = 0 ↔ i < j := fun i => ⟨fun e => not_le.1 fun l => (Finset.mem_filter.1 p).2
      (Fin.le_zero_iff.1 (e ▸ mo l)), fun l => by_contra fun e => l.not_ge (q i (by simpa using e))⟩
    have : i0.val < j := (k i0).1 e0
    exact ⟨j - 1, n - j - 1, by omega, fun i => (k i).trans (by rw [Fin.lt_def]; omega)⟩
  have ne : ∀ i, blk (.natAdd (a + 1) i) ≠ 0 := fun i e => by have := (h0 _).1 e; simp at this; omega
  have ex : ∀ x, blk x ≠ 0 → ∃ i, x = .natAdd (a + 1) i := fun x e =>
    ⟨⟨x - (a + 1), by omega⟩, Fin.ext (by have := mt (h0 x).2 e; simp; omega)⟩
  let blk2 := fun i => (blk (.natAdd (a + 1) i)).pred (ne i)
  have mo2 : Monotone blk2 := fun i j l => Fin.pred_le_pred_iff.2 (mo (show a + 1 + i.val ≤ a + 1 + j.val from Nat.add_le_add_left l _))
  have su2 : Function.Surjective blk2 := fun j => by
    obtain ⟨x, e⟩ := su j.succ
    obtain ⟨i, rfl⟩ := ex x (e ▸ Fin.succ_ne_zero j)
    exact ⟨i, by simp [blk2, e]⟩
  let R : DropFirstBlockData blk mo su blk2 mo2 su2 :=
    { e := Equiv.ofBijective (fun i => ⟨.castAdd _ i, (h0 _).2 i.2⟩) ⟨fun i j e => Fin.castAdd_injective _ _ (congrArg Subtype.val e),
        fun x => ⟨⟨x.1, (h0 _).1 x.2⟩, rfl⟩⟩
      f := fun j => Equiv.ofBijective (fun x => ⟨.natAdd _ x.1, (Fin.succ_pred _ (ne _)).symm.trans (congrArg Fin.succ x.2)⟩)
        ⟨fun i j e => Subtype.ext (Fin.natAdd_injective _ _ (congrArg Subtype.val e)), fun ⟨x, e⟩ => by
          obtain ⟨i, rfl⟩ := ex x ((show blk x = _ from e) ▸ Fin.succ_ne_zero j)
          exact ⟨⟨i, by simp [blk2, show blk _ = _ from e]⟩, rfl⟩⟩
      h0 := fun i => (h0 _).2 i.2
      h1 := fun i => (Fin.succ_pred _ _).symm
      he := fun _ => rfl
      hf := fun _ _ => rfl }
  refine ⟨b + 1, by omega, R.γ, rfl, R.f, ?_⟩
  rw [show (((a + 1 + (b + 1) : ℕ) : ℂ) - (b + 1 : ℕ)) = (a + 1 : ℕ) by push_cast; ring]
  exact exists_whittaker_restrict_drop_first_block R (fun i j l => l) hc h1 (g _).1 gn
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : Blocks n} {β' : Blocks m} {π : ∀ i, Rp (GLv (β.B i) x.v)}
  {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {P Pd : ℂ[X]}
theorem r_pos (hn : 0 < n) (β : Blocks n) : 0 < β.r := (β.blk ⟨0, hn⟩).pos
theorem exists_isReindexedLPolynomial_and_dual (G : WeilDeligneTheory.GoodPsi x ψ) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ) (i j) :
    ∃ Q Qd, IsReindexedLPolynomial (π i) (π' j) ψ Q ∧ IsReindexedLPolynomial (du (π i)) (du (π' j)) ψ Qd := by
  have g := good_reidx (Fintype.equivFin _).symm (h i).1
  have g' := good_reidx (Fintype.equivFin _).symm (h' j).1
  obtain ⟨Q, Qd, _, L⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ (card_B i) (card_B j) g g' G.1 G.2 (h i).2 (h' j).2
  exact ⟨Q, Qd, (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 L).1, lPolynomial_thetaTwist_iff_dual.1 (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 L).2⟩
def InducedLFactorMultiplicative (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) (N : ℕ) : Prop := ∀ (n m : ℕ) (β : Blocks n) (β' : Blocks m)
  (π : ∀ i, Rp (GLv (β.B i) x.v)) (π' : ∀ i, Rp (GLv (β'.B i) x.v)) (t : Fin β.r → ℝ) (t' : Fin β'.r → ℝ)
  (Q : Fin β.r → Fin β'.r → ℂ[X]) (P : ℂ[X]), β.r + β'.r = N → 0 < n → 0 < m → HasIrreducibleGenericBlocks π ψ → HasIrreducibleGenericBlocks π' ψ → Antitone t → Antitone t' →
  (∀ i, SatisfiesTemperedBound (π i) (t i)) → (∀ i, SatisfiesTemperedBound (π' i) (t' i)) → (∀ i j, IsReindexedLPolynomial (π i) (π' j) ψ (Q i j)) →
  LL (parabolicProduct β π) (parabolicProduct β' π') ψ P → P = ∏ i, ∏ j, Q i j
theorem half (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (ih : ∀ N < β.r + β'.r, InducedLFactorMultiplicative x ψ N) (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ)
    {t : Fin β.r → ℝ} {t' : Fin β'.r → ℝ} (a : Antitone t) (a' : Antitone t') (T : ∀ i, SatisfiesTemperedBound (π i) (t i)) (T' : ∀ i, SatisfiesTemperedBound (π' i) (t' i))
    {Q : Fin β.r → Fin β'.r → ℂ[X]} (q : ∀ i j, IsReindexedLPolynomial (π i) (π' j) ψ (Q i j)) (L : LL (parabolicProduct β π) (parabolicProduct β' π') ψ P) :
    ∃ R, ∏ i, ∏ j, Q i j = P * R ∧ R ∣ ∏ j, Q ⟨0, r_pos hn β⟩ j := by
  choose _ Qd _ qd using exists_isReindexedLPolynomial_and_dual G h h'
  obtain ⟨R, hR⟩ := ub J G hn hm h h' T T' q qd L
  refine ⟨R, hR, ?_⟩
  rcases (show β.r = 1 ∨ 2 ≤ β.r by have := r_pos hn β; omega) with e | r2
  swap
  · obtain ⟨n2, l, β2, hr, f, H⟩ := Ja.drop G.1 G.2 (fun i => (h i).1) r2 (generic_of_generic_reindex (h _).2)
    have n0 : 0 < n2 := let ⟨b, _⟩ := β2.surj ⟨0, by omega⟩; b.pos
    have h2 : HasIrreducibleGenericBlocks (fun j => reidx (f j) (π _)) ψ := fun j => ⟨good_reidx _ (h _).1, generic_fin_reindex _ _ (h _).2⟩
    obtain ⟨P2, _, _, L2⟩ := exists_LE n0 hm (h2.wt G) (h'.wt G)
    have L2 := (lPolynomial_of_lEpsilonFactors G.1 G.2 Red.smooth_induced_rep Red.smooth_induced_rep L2).1
    have e := ih _ (by omega) n2 m β2 β' _ π' (fun j => t (j.succ.cast hr)) t' (fun i j => Q (i.succ.cast hr) j) P2 rfl n0 hm h2 h'
      (fun i j e => a (Nat.succ_le_succ e)) a' (fun j => (T _).rx _) T'
      (fun i j => (isReindexedLPolynomial_reindex_iff (f i) (.refl _)).2 (q _ j)) L2
    obtain ⟨r, hr'⟩ := lb G l Red.smooth_induced_rep Red.smooth_induced_rep H L2 L
    rw [← Equiv.prod_comp (finCongr hr), Fin.prod_univ_succ, hr', e, mul_comm, mul_assoc] at hR
    refine ⟨r, (mul_left_cancel₀ (fun z => ?_) hR).trans (mul_comm _ _)⟩
    have := L2.1
    rw [e.trans z] at this; simp at this
  · have : ∀ i : Fin β.r, i = ⟨0, r_pos hn β⟩ := fun i => Fin.ext (by have := i.2; simp only at *; omega)
    rw [Fintype.prod_eq_single _ fun i e => absurd (this i) e] at hR
    exact ⟨P, hR.trans (mul_comm _ _)⟩
theorem laurent_mul_left_cancel_of_eventually_ne {F : Type} [Field F] [NumberField F] {v : Pl F} {a b c : ℂ → ℂ} (ha : La v a) (hb : La v b)
    (hc : ∀ᶠ s in lR, c s ≠ 0) (h : ∀ s, c s * a s = c s * b s) (s) : a s = b s :=
  congrFun (La.ext ha hb (hc.mono fun s e => mul_left_cancel₀ e (h s))) s
theorem inducedLFactorMultiplicative_of_gamma (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (N : ℕ) : InducedLFactorMultiplicative x ψ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n m β β' π π' t t' Q P e hn hm h h' a a' T T' q L
  subst e
  obtain ⟨R, e1, d1⟩ := half J G ih hn hm h h' a a' T T' q L
  choose _ Qd _ qd using exists_isReindexedLPolynomial_and_dual G h h'
  obtain ⟨Pd, P', ε, L'⟩ := exists_LE hn hm (h.wt G).th (h'.wt G).th
  obtain ⟨l1, l2⟩ := lPolynomial_of_lEpsilonFactors G.1 G.2 (smooth_thetaTwist Red.smooth_induced_rep) (smooth_thetaTwist Red.smooth_induced_rep) L'
  obtain rfl : P' = P := ((LL_congr_of_Wh_eq (th_th _) (th_th _)).1 l2).uniq L
  have qr : ∀ i j, IsReindexedLPolynomial (rπ π i) (rπ π' j) ψ (Qd i.rev j.rev) := fun i j => (isReindexedLPolynomial_reindex_iff _ _).2 (qd _ _)
  obtain ⟨R', e2, d2⟩ := half J G (by rwa [add_comm]) hm hn h'.rv h.rv (t := fun i => -t' i.rev) (t' := fun i => -t i.rev)
    (fun i j e => neg_le_neg (a' (Fin.rev_le_rev.2 e))) (fun i j e => neg_le_neg (a (Fin.rev_le_rev.2 e)))
    (fun i => (T' _).du.rx _) (fun i => (T _).du.rx _) (fun j i => LL.symm (qr i j)) ((LL_congr_of_Wh_eq whittakerModel_induced_reverse whittakerModel_induced_reverse).1 l1).symm
  obtain ⟨la, u, mu, ge⟩ := gam J G hn hm h.rv h'.rv (h.wt G).th (h'.wt G).th ⟨(whittakerModel_induced_reverse _).le, (whittakerModel_induced_reverse _).le⟩
    ⟨(whittakerModel_induced_reverse _).le, (whittakerModel_induced_reverse _).le⟩ L' qr (Qd := fun i j => Q i.rev j.rev) fun i j => by
      rw [rπ, rπ, du_reidx_comm, du_reidx_comm, rep_dual_dual, rep_dual_dual]; exact (isReindexedLPolynomial_reindex_iff _ _).2 (q _ _)
  have p1 : ∏ i : Fin β.r, ∏ j : Fin β'.r, Q i.rev j.rev = ∏ i, ∏ j, Q i j :=
    (Finset.prod_congr rfl fun i _ => Equiv.prod_comp Fin.revPerm (Q i.rev)).trans (Equiv.prod_comp Fin.revPerm fun i => ∏ j, Q i j)
  rw [Finset.prod_comm] at e2
  have key := laurent_mul_left_cancel_of_eventually_ne (la.mul (La.refl (isLaurentPolynomialIn_eval R))) ((laurent_and_inv_of_monomial mu).1.mul (isLaurentPolynomialIn_eval R'))
    (c := fun s => Pd.eval (Xs x.v s) * P'.eval (Xs x.v (1 - s)))
    (((poly_ev (by rintro rfl; simpa using l1.1)).and (ev_refl L.1)).mono fun s e => mul_ne_zero e.1 e.2) fun s => by
      have := ge s
      rw [show (∏ i : Fin (rv β).r, ∏ j : Fin (rv β').r, Q i.rev j.rev) = _ from p1.trans e1,
        show (∏ i : Fin (rv β).r, ∏ j : Fin (rv β').r, Qd i.rev j.rev) = _ from e2, eval_mul, eval_mul] at this
      simp only [Pi.mul_apply]; linear_combination this
  have g := fun i => good_reidx (Fintype.equivFin _).symm (h i).1
  have g' := fun i => good_reidx (Fintype.equivFin _).symm (h' i).1
  have R0 : R.eval 0 = 1 := by
    have := congrArg (eval 0) e1
    simp only [eval_prod, fun i j => (q i j).1, Finset.prod_const_one, eval_mul, L.1, one_mul] at this
    exact this.symm
  have : R ∣ 1 := dvd_of (v := x.v) (isLaurentPolynomialIn_const 1) (isLaurentPolynomialIn_eval R) (R0 ▸ one_ne_zero) (by simp) fun s z _ => by
    have z' := key (1 - s)
    simp only [Pi.mul_apply, sub_sub_cancel, z, mul_zero] at z'
    have y := eval_eq_zero_of_dvd_of_eval_eq_zero d1 z
    have y' := eval_eq_zero_of_dvd_of_eval_eq_zero d2 ((mul_eq_zero.1 z'.symm).resolve_left (mu.ne _))
    rw [eval_prod, Finset.prod_eq_zero_iff] at y y'
    obtain ⟨j, -, y⟩ := y
    obtain ⟨i, -, y'⟩ := y'
    have b := root_satisfiesTemperedBound G (card_B _) (g _) (g' _) (h _).2 (h' _).2 ((T _).rx _) ((T' _).rx _) (q _ j) y
    have b' := root_satisfiesTemperedBound G (card_B _) (good_reidx _ (h.rv _).1) (good_reidx _ (h'.rv _).1) (h.rv _).2 (h'.rv _).2
      (((T _).du.rx _).rx _) (((T' _).du.rx _).rx _) (qr i _) y'
    have c := a (show ⟨0, r_pos hn β⟩ ≤ Fin.revPerm.symm i from Nat.zero_le _)
    have c' := a' (show j ≤ Fin.revPerm.symm ⟨0, r_pos hm β'⟩ from by have := j.2; simp [Fin.le_def]; omega)
    simp only [Complex.sub_re, Complex.one_re] at b'
    exact (fun {s a0 b0 a1 b1 : ℝ} (b : s ≤ -(a0 + b0)) (b' : 1 - s ≤ -(-a1 + -b1)) (c : a1 ≤ a0) (c' : b1 ≤ b0) =>
      (by linarith : False)) b b' c c'
  rw [e1, eq_of_dvd this (one_dvd _) R0 eval_one, mul_one]
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m m' k : ℕ} {ψ : AddChar (Fv F v) Circle} {P Q Qd : ℂ[X]}
  {σ : Rp (GG m v)} {σ' : Rp (GG m' v)}
def Cu (σ : Rp (GG m v)) (ψ : AddChar (Fv F v) Circle) : Prop := 0 < m ∧ σ.Good ∧ (glD v _).Cusp σ.π ∧ AutomorphicRepresentationsGL.Generic σ ψ
theorem Cu.th (h : Cu σ ψ) : Cu (th σ) ψ := ⟨h.1, good_reidx _ (good_dual₂ h.2.1), fun μ _ c => eq_top_iff.2 (le_trans
  (h.2.2.1 (fun a => -μ a.rev) trivial fun k => c fun a b _ => by simpa using k a.rev b.rev trivial).ge (cv_radGL_neg_rev_le_cv_th μ)),
  inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th h.2.2.2)⟩
theorem jacquetPoly_one {ρ' : Rp (GG n v)} {j} (h : cv σ.π (unipotentRadicalGL (om m j) (Fv F v)) = ⊤) : KillsJacquetPairings σ.π ρ'.π j 1 := fun E _ _ B S a _ _ y y' => by
  rw [map_one]; exact SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (q := B.flip y') (fun u hu y => a u hu y y') (h.ge trivial)
theorem Cu.top (h : Cu σ ψ) {j} (j0 : 0 < j) (l : j < m) : cv σ.π (unipotentRadicalGL (om m j) (Fv F v)) = ⊤ :=
  h.2.2.1 _ trivial fun c => by simpa [om, j0] using c ⟨0, h.1⟩ ⟨j, l⟩ trivial
theorem cen_t {ρ : Rp (GG n v)} (g : ρ.Good) : ∃ c : ℂ, c ≠ 0 ∧ ρ.π (tμ n v fun _ => 1) = c • 1 := by
  obtain ⟨c, e⟩ := (glD v _).cen_scalar g.1 g.2 (fun _ => 1) trivial fun _ _ _ => rfl
  rw [glDatum_torus_eq₂] at e
  obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
  exact ⟨c, fun z => hy (pi_eq_zero.1 ((LinearMap.congr_fun e y).trans (by simp [z]))), e⟩
theorem cusp_R (h : Cu σ ψ) (h' : Cu σ' ψ) : ∃ a ≠ 0, ∀ j, 0 < j → j ≤ min m m' →
    KillsJacquetPairings σ.π σ'.π j (if j = m ∧ j = m' then X - C a else 1) := by
  obtain ⟨c, c0, e⟩ := cen_t h.2.1
  obtain ⟨c', c0', e'⟩ := cen_t h'.2.1
  refine ⟨c * c', mul_ne_zero c0 c0', fun j j0 l => ?_⟩
  split_ifs with k
  · obtain ⟨rfl, rfl⟩ := k
    have o : om j j = fun _ => 1 := funext fun a => if_pos a.2
    simpa [RankinSelbergRootPolynomial, pr] using killsJacquetPairings_rootPolynomial (ρ := σ.π) (ρ' := σ'.π) (j := j) (A := {c}) (A' := {c'})
      (fun y => by simp [pr, o, e, Algebra.algebraMap_eq_smul_one]) fun y => by simp [pr, o, e', Algebra.algebraMap_eq_smul_one]
  · by_cases a : j < m
    · exact jacquetPoly_one (h.top j0 a)
    · exact (jacquetPoly_one (h'.top j0 (by omega))).symm
theorem QQ_of_forall_eq_one {R : ℕ → ℂ[X]} : ∀ k, (∀ j, 0 < j → j ≤ k → R j = 1) → DescentPolynomial v R k = 1
  | 0, _ => rfl
  | k + 1, h => by simp [DescentPolynomial, MirabolicRankinSelberg.nxt, h _ k.succ_pos le_rfl, QQ_of_forall_eq_one k fun j a b => h j a (b.trans k.le_succ)]
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem Cu.wt (h : Cu σ ψ) : HasWhittakerTypeFunctional σ ψ := wt_good hc h1 h.2.1 h.2.2.2
theorem cusp_sep (h : Cu σ ψ) (h' : Cu σ' ψ) (L : LL σ σ' ψ Q) : Q.Separable ∧ (m ≠ m' → Q = 1) := by
  obtain ⟨a, a0, hR⟩ := cusp_R h h'
  obtain ⟨e, la, he⟩ := lPolynomial_dvd_descentPolynomial (h.wt hc h1) (h'.wt hc h1) h.1 hR L
  have Q0 : Q.eval 0 ≠ 0 := L.1 ▸ one_ne_zero
  by_cases k : m = m'
  · subst k
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    refine ⟨(separable_X_pow_sub_C a⁻¹ (Nat.cast_ne_zero.2 k.succ_ne_zero) (inv_ne_zero a0)).of_dvd (dvd_of_laurent_quotient Q0
      ((isLaurentPolynomialIn_const (-a⁻¹)).mul (la.mul (isLaurentPolynomialIn_eval (X ^ (k + 1))))) fun s => ?_), fun c => absurd rfl c⟩
    have := he s
    rw [min_self, DescentPolynomial, QQ_of_forall_eq_one k fun j _ l => if_neg (by omega), show ((k.succ : ℂ) + k.succ) / 2 - k.succ - s = -s by ring] at this
    have z : Xs v (-s) ^ (k + 1) * Xs v s ^ (k + 1) = 1 := by rw [← mul_pow, Xs, neg_neg, residueCard_cpow_mul_negPow, one_pow]
    simp only [MirabolicRankinSelberg.nxt, and_self, if_true, one_comp, mul_one, sub_comp, X_comp, C_comp, eval_sub, eval_pow, eval_X, eval_C,
      Pi.mul_apply] at this ⊢
    rw [Nat.succ_eq_add_one]
    field_simp; linear_combination z - Xs v s ^ (k + 1) * this
  · have : Q = 1 := eq_of_dvd (dvd_of_laurent_quotient Q0 la fun s => by rw [← he, QQ_of_forall_eq_one _ fun j _ _ => if_neg (by omega)]; simp) (one_dvd _) L.1 eval_one
    exact ⟨this ▸ separable_one, fun _ => this⟩
theorem cusp_root (h : Cu σ ψ) (h' : Cu σ' ψ) (L : LL σ σ' ψ Q) (Ld : LL (th σ) (th σ') ψ Qd) (s) (z : Q.eval (Xs v s) = 0) :
    Qd.eval (Xs v (-s)) = 0 := by
  by_cases k : m = m'
  swap; · simp [(cusp_sep hc h1 h h' L).2 k] at z
  subst k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
  obtain ⟨a, a0, hR⟩ := cusp_R h h'
  obtain ⟨Λ, S⟩ := h.wt hc h1
  obtain ⟨Λ', S'⟩ := h'.wt hc h1
  obtain ⟨P, Pd, ε, E⟩ := le_eq S S'.flip
  obtain ⟨a, b⟩ := lPolynomial_of_lEpsilonFactors hc h1 S.s S'.s (.inr (.inr ⟨rfl, E⟩))
  rw [Ld.uniq b]
  exact refl_pole S S'.flip E (fun j p q => hR j p (by simpa using q)) (QQ_of_forall_eq_one k fun j _ l => if_neg (by omega))
    (if_pos ⟨rfl, rfl⟩) (L.uniq a ▸ z)
omit hc h1
theorem X_surj {z : ℂ} (z0 : z ≠ 0) : ∃ s, Xs v s = z := ⟨-(Complex.log z / Complex.log (qv v)), by
  rw [Xs, neg_neg, Complex.cpow_def_of_ne_zero qc0, mul_div_cancel₀, Complex.exp_log z0]
  rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact_mod_cast (Real.log_pos (one_lt_residueCard₇ v)).ne'⟩
theorem sep_dvd (h : Q.Separable) (Q0 : Q.eval 0 ≠ 0) {b} (hb : La v b) (z : ∀ s, Q.eval (Xs v s) = 0 → b s = 0) :
    ∃ e, La v e ∧ ∀ s, b s = e s * Q.eval (Xs v s) := by
  obtain ⟨p, N, hp⟩ := hb
  have : Q ∣ p := by
    by_cases p0 : p = 0
    · simp [p0]
    refine (IsAlgClosed.dvd_iff_roots_le_roots h.ne_zero p0).2 ((Multiset.le_iff_subset (nodup_roots h)).2 fun w hw => ?_)
    have := (mem_roots h.ne_zero).1 hw
    obtain ⟨s, rfl⟩ := X_surj (v := v) (z := w) (by rintro rfl; exact Q0 this)
    exact (mem_roots p0).2 ((hp s).symm.trans (by rw [z s this, zero_mul]))
  obtain ⟨r, rfl⟩ := this
  refine ⟨_, (isLaurentPolynomialIn_eval r).mul (laurent_residuePower_zpow (-N)), fun s => ?_⟩
  have := residueCardNegPow_ne_zero (v := v) s
  rw [(eq_div_iff (pow_ne_zero N this)).2 (hp s)]; simp only [eval_mul, Pi.mul_apply, _root_.zpow_neg, zpow_natCast]; field_simp
theorem laurent_comp_neg {e} (h : La v e) : La v fun s => e (-s) :=
  let ⟨p, N, h⟩ := h; IsLaurentPolynomialIn₂.symm (x := fun s => Xs v (-s)) ⟨p, N, fun s => h (-s)⟩ fun s => by rw [Xs, neg_neg, residueCard_cpow_mul_negPow]
theorem laurent_mul_left_cancel {a b c : ℂ → ℂ} (ha : La v a) (hb : La v b) (hc : La v c) (c0 : c ≠ 0) (h : ∀ s, c s * a s = c s * b s) (s) :
    a s = b s := laurent_mul_left_cancel_of_eventually_ne ha hb (hc.ev c0) h s
theorem poly_ne (h : Q.eval 0 = 1) (c : ℂ) : ∀ᶠ s in lR, Q.eval (Xs v (s + c)) ≠ 0 := by
  simp only [← sh_X]; exact poly_ev fun z => by simpa [Ld.sh, eval_comp, h] using congrArg (eval 0) z
include hc h1 in
theorem cusp_rel (h : Cu σ ψ) (h' : Cu σ' ψ) (L : LL σ σ' ψ Q) (Ld : LL (th σ) (th σ') ψ Qd) :
    ∃ u, Mono v u ∧ ∀ s, Qd.eval (Xs v (-s)) = u s * Q.eval (Xs v s) := by
  obtain ⟨e, a, b⟩ := sep_dvd (cusp_sep hc h1 h h' L).1 (L.1 ▸ one_ne_zero) (laurent_comp_neg (isLaurentPolynomialIn_eval Qd)) (cusp_root hc h1 h h' L Ld)
  obtain ⟨e', a', b'⟩ := sep_dvd (cusp_sep hc h1 h.th h'.th Ld).1 (Ld.1 ▸ one_ne_zero) (laurent_comp_neg (isLaurentPolynomialIn_eval Q))
    (cusp_root hc h1 h.th h'.th Ld ((LL_congr_of_Wh_eq (th_th _) (th_th _)).2 L))
  refine ⟨e, Ja.mono_of a (laurent_comp_neg a') (laurent_mul_left_cancel_of_eventually_ne (a.mul (laurent_comp_neg a')) (isLaurentPolynomialIn_const 1) (by simpa using poly_ne (v := v) L.1 0) fun s => ?_), b⟩
  have := b' (-s)
  rw [neg_neg, b] at this
  show _ * (e s * e' (-s)) = _ * 1
  linear_combination -this
theorem mono_sh {u} (c : ℂ) : Mono v u → Mono v fun s => u (s + c) := fun ⟨a, f, a0, h⟩ =>
  ⟨a * (qv v : ℂ) ^ (-(f * c)), f, mul_ne_zero a0 (residueCardNegPow_ne_zero _), fun s => by
    beta_reduce; rw [h, mul_add, neg_add, Complex.cpow_add _ _ qc0]; ring⟩
theorem sub_quo {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {ρ z} (hc : Continuous ψ) :
    AutomorphicComparison.Quo (ParabolicInducedSpace β π z) ρ → Sub ρ (parabolicProduct β fun i => (π i).tw (z i)) ψ := fun ⟨T, a, b⟩ => by
  rw [show parabolicProduct β (fun i => (π i).tw (z i)) = AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace β π z) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) from
    invariantSubrepresentation_eq ((Lc.ind_tw (π := π) (z := z) 0).trans (by rw [add_zero])) _ _]
  exact sub_of hc Red.smooth_induced_rep inv_top (T ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _) (fun y =>
    let ⟨f, p, q⟩ := a.ge (Submodule.mem_top (x := y)); ⟨⟨⟨f, p⟩, trivial⟩, q⟩) fun g y => b g _ y.1.2
theorem reindex_refl_rep (σ : Rp (GG m v)) : reidx (.refl _) σ = σ := congrArg (Rp.mk σ.Y) (MonoidHom.ext fun g => congrArg σ.π (Units.ext rfl))
theorem isReindexedLPolynomial_of_lPolynomial (L : LL σ σ' ψ Q) : IsReindexedLPolynomial σ σ' ψ Q := (lPolynomial_reindex_iff (.refl _) (.refl _)).1 (by rwa [reindex_refl_rep, reindex_refl_rep])
theorem gen_tw {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} (c) : AutomorphicRepresentationsGL.Generic (reindexToFin ρ) ψ → AutomorphicRepresentationsGL.Generic (reindexToFin (ρ.tw c)) ψ :=
  fun ⟨W, p, q⟩ => fin_tw ρ _ ▸ ⟨_, (Ld.whittakerModel_twist (reindexToFin ρ) c).ge (Set.mem_image_of_mem _ p),
    fun e => q (funext fun g => (mul_eq_zero.1 (congrFun e g)).resolve_left (normDetPow_ne_zero _ g))⟩
theorem prod_shift_telescope (f : ℂ → ℂ) (k : ℕ) (s : ℂ) : (∏ i : Fin (k + 1), f (s + i)) * f (s - 1) = f (s + k) * ∏ i : Fin (k + 1), f (s + i - 1) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]; simp [← add_assoc]; ring
end
variable {x : WeilDeligneTheory.Pt} {n n' m m' k k' : ℕ} {ψ : AddChar x.K Circle} {σ : Rp (GG m x.v)} {σ' : Rp (GG m' x.v)} {Δ : Rp (GG n x.v)}
  {Δ' : Rp (GG n' x.v)} {P Q : ℂ[X]}
theorem isGenericCuspidal_of_supercuspidal (G : WeilDeligneTheory.GoodPsi x ψ) (h : SC σ) : Cu σ ψ := ⟨h.1, h.2.1, cusp_fin h.2.2, (Ld.sc_unit h G.1 G.2).1⟩
theorem satisfiesTemperedBound_of_isGenericCuspidal (h : Cu σ ψ) {t} (e : HasCentralExponent₄ σ t) : SatisfiesTemperedBound σ t := by
  refine of_hc zero_le_one (SquareIntegrableExponents.hc_cusp h.1 h.2.2.1 h.2.1 (fun j => ?_) 1)
  obtain ⟨ω, h⟩ := Lt.exists_isLocalCentralCharacter h.2.1
  refine ⟨ω (unif x.v ^ j), (congrArg _ (Units.ext (uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize unif x.v ^ j = u; simp [diagonal_apply]))).trans (h _), ?_⟩
  rw [e ω h, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]; simp
theorem hasIrreducibleGenericBlocks_twist_of_cuspidal {β : Blocks n} (h : Cu σ ψ) (e : ∀ i, β.B i ≃ Fin m) (c : Fin β.r → ℂ) : HasIrreducibleGenericBlocks (fun i => (reidx (e i) σ).tw (c i)) ψ :=
  fun i => ⟨Lc.good_tw (good_reidx _ h.2.1) _, gen_tw _ (generic_fin_reindex _ (.refl _) (by rw [reindex_refl_rep]; exact h.2.2.2))⟩
theorem lb_of (G : WeilDeligneTheory.GoodPsi x ψ) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (g : σ.Good) (g' : σ'.Good)
    (e : ι ≃ Fin m) (e' : ι' ≃ Fin m') (c c') (L : IsReindexedLPolynomial σ σ' ψ Q) :
    IsReindexedLPolynomial ((reidx e σ).tw c) ((reidx e' σ').tw c') ψ (Ld.sh x.v (c + c') Q) :=
  ((isReindexedLPolynomial_reindex_iff e e').2 L).tw G (good_reidx _ g) (good_reidx _ g') _ _
theorem core82 (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (a : IsSeg σ k Δ) (a' : IsSeg σ' k' Δ') (e : HasCentralExponent₄ σ 0) (e' : HasCentralExponent₄ σ' 0) (T : SatisfiesTemperedBound Δ 0)
    (T' : SatisfiesTemperedBound Δ' 0) (w : AutomorphicRepresentationsGL.Generic Δ ψ) (w' : AutomorphicRepresentationsGL.Generic Δ' ψ) (l : k' ≤ k) (L : LL Δ Δ' ψ P) (M : LL σ σ' ψ Q) :
    P = ∏ j : Fin (k' + 1), Ld.sh x.v ((k - k') / 2 + j) Q := by
  obtain ⟨c, g, ⟨r, b1, b2, b3⟩, π, rfl, f, q⟩ := a
  obtain ⟨c', g', ⟨r', b1', b2', b3'⟩, π', rfl, f', q'⟩ := a'
  choose f hf using f
  choose f' hf' using f'
  obtain rfl := funext hf
  obtain rfl := funext hf'
  have hn : 0 < n := let ⟨b, _⟩ := b3 0; b.pos
  have hn' : 0 < n' := let ⟨b, _⟩ := b3' 0; b.pos
  replace c := isGenericCuspidal_of_supercuspidal G c
  replace c' := isGenericCuspidal_of_supercuspidal G c'
  obtain ⟨P', Pd, ε, E⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ hn hn' g g' G.1 G.2 w w'
  obtain ⟨l1, l2⟩ := lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 E
  obtain rfl := L.uniq l1
  obtain ⟨Q', Qd, _, E'⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ c.1 c'.1 c.2.1 c'.2.1 G.1 G.2 c.2.2.2 c'.2.2.2
  have md := (lPolynomial_of_lEpsilonFactors G.1 G.2 c.2.1.1 c'.2.1.1 E').2
  obtain ⟨u, mu, hu⟩ := cusp_rel G.1 G.2 c c' M md
  obtain ⟨-, u', mu', ge⟩ := gam J G hn hn' (hasIrreducibleGenericBlocks_twist_of_cuspidal c f _) (hasIrreducibleGenericBlocks_twist_of_cuspidal c' f' _) (wt_good G.1 G.2 g w) (wt_good G.1 G.2 g' w')
    (sub_quo G.1 q) (sub_quo G.1 q') E (fun i j => lb_of G c.2.1 c'.2.1 _ _ _ _ (isReindexedLPolynomial_of_lPolynomial M)) fun i j => by
      rw [du_tw_eq_tw_neg, du_tw_eq_tw_neg, du_reidx_comm, du_reidx_comm]
      exact lb_of G (good_dual₂ c.2.1) (good_dual₂ c'.2.1) _ _ _ _ ((lPolynomial_reindex_iff _ _).1 md)
  have me := Ja.mono_LE g g' G.1 G.2 w w' E
  let φ := fun s => Q.eval (Xs x.v s)
  have lφ : ∀ c, La x.v fun s => φ (s + c) := fun c => by simp only [φ, ← sh_X]; exact isLaurentPolynomialIn_eval _
  have z0 : ∀ s, φ s = 0 → s.re = 0 := fun s z => by
    have p := root_satisfiesTemperedBound G c.1 c.2.1 c'.2.1 c.2.2.2 c'.2.2.2 (satisfiesTemperedBound_of_isGenericCuspidal c e) (satisfiesTemperedBound_of_isGenericCuspidal c' e') M z
    have q := root_satisfiesTemperedBound G c.1 c.th.2.1 c'.th.2.1 c.th.2.2.2 c'.th.2.2.2 ((satisfiesTemperedBound_of_isGenericCuspidal c e).du.rx _) ((satisfiesTemperedBound_of_isGenericCuspidal c' e').du.rx _) md
      (cusp_root G.1 G.2 c c' M md s z)
    simp at p q; linarith
  let d : Fin (k' + 1) → ℂ := fun j => j - (k + k') / 2
  have mU := mono_prod (v := x.v) Finset.univ fun j : Fin (k' + 1) => mono_prod Finset.univ fun i : Fin (k + 1) => mono_sh (d j + i - 1) mu
  set U := fun s => ∏ j : Fin (k' + 1), ∏ i : Fin (k + 1), u (s + (d j + i - 1))
  have lp : ∀ {I : Type} [Fintype I] {f : I → ℂ → ℂ}, (∀ i, La x.v (f i)) → La x.v fun s => ∏ i, f i s := fun {I} _ {f} h =>
    Finset.prod_induction (fun i => f i) (La x.v) (fun _ _ => IsLaurentPolynomialIn₂.mul) (isLaurentPolynomialIn_const 1) (fun i _ => h i) |> ((Finset.prod_fn _ f) ▸ ·)
  have lT := lp fun j => lφ (d j - 1)
  have key := laurent_mul_left_cancel_of_eventually_ne ((((laurent_and_inv_of_monomial me).1.mul (laurent_and_inv_of_monomial mU).1).mul (isLaurentPolynomialIn_eval P)).mul lT) (((laurent_and_inv_of_monomial mu').1.mul
    (isLaurentPolynomialIn_eval (∏ j : Fin (k' + 1), Ld.sh x.v ((k - k') / 2 + j) Q))).mul (La.refl (isLaurentPolynomialIn_eval Pd)))
    (c := fun s => ∏ j : Fin (k' + 1), ∏ i : Fin (k + 1), φ (s + (d j + i - 1)))
    ((eventually_all.2 fun j => eventually_all.2 fun i => poly_ne M.1 _).mono fun s h =>
      Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i _ => h j i) fun s => by
      have := ge s
      have h1 : (∏ i : Fin (k + 1), ∏ j : Fin (k' + 1), Ld.sh x.v (- -rhoB (k + 1) i + - -rhoB (k' + 1) j) Qd).eval (Xs x.v (1 - s)) =
          U s * ∏ j : Fin (k' + 1), ∏ i : Fin (k + 1), φ (s + (d j + i - 1)) := by
        simp only [eval_prod, sh_X, U, ← Finset.prod_mul_distrib]
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by
          rw [← hu]; congr 2; simp [rhoB, d]; ring
      have h2 : (∏ i : Fin (k + 1), ∏ j : Fin (k' + 1), Ld.sh x.v (-rhoB (k + 1) i + -rhoB (k' + 1) j) Q).eval (Xs x.v s) *
          ∏ j, φ (s + (d j - 1)) = (∏ j : Fin (k' + 1), Ld.sh x.v ((k - k') / 2 + j) Q).eval (Xs x.v s) *
            ∏ j : Fin (k' + 1), ∏ i : Fin (k + 1), φ (s + (d j + i - 1)) := by
        simp only [eval_prod, sh_X]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        convert prod_shift_telescope φ k (s + d j) using 2
        · exact Finset.prod_congr rfl fun i _ => by simp only [φ]; congr 2; simp [rhoB, d]; ring
        · ring_nf
        · simp only [φ]; congr 2; simp [d]; ring
        · exact Finset.prod_congr rfl fun i _ => by ring_nf
      have := (congrArg (ε s * P.eval (Xs x.v s) * ·) h1).symm.trans this
      simp only [Pi.mul_apply] at this ⊢
      linear_combination (∏ j, φ (s + (d j - 1))) * this + u' s * Pd.eval (Xs x.v (1 - s)) * h2
  simp only [Pi.mul_apply] at key
  refine eq_of_dvd (dvd_of ((((laurent_and_inv_of_monomial me).1.mul (laurent_and_inv_of_monomial mU).1).mul lT).mul (laurent_and_inv_of_monomial mu').2) (La.refl (isLaurentPolynomialIn_eval Pd))
    (L.1 ▸ one_ne_zero) (fun s => ?_) fun s z z' => ?_) (dvd_of ((((laurent_and_inv_of_monomial mu').1.mul (La.refl (isLaurentPolynomialIn_eval Pd))).mul
      (laurent_and_inv_of_monomial me).2).mul (laurent_and_inv_of_monomial mU).2) lT (by simp [eval_prod, Ld.sh, eval_comp, M.1]) (fun s => ?_) fun s z z' => ?_) L.1
    (by simp [eval_prod, Ld.sh, eval_comp, M.1])
  · have := mu'.ne s
    have k := key s
    simp only [Pi.mul_apply]; generalize eval (Xs x.v s) (Finset.prod _ _) = A at k ⊢; generalize ∏ i, φ (s + (d i - 1)) = B at k ⊢
    field_simp; linear_combination k
  · have p := root_satisfiesTemperedBound G hn g g' w w' T T' L z
    have q := root_satisfiesTemperedBound G hn (good_reidx _ (good_dual₂ g)) (good_reidx _ (good_dual₂ g')) (inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th w))
      (inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th w')) (T.du.rx _) (T'.du.rx _) l2 z'
    simp at p q; linarith
  · have := me.ne s
    have := mU.ne s
    have k := key s
    simp only [Pi.mul_apply]; generalize eval (Xs x.v s) (Finset.prod _ _) = A at k ⊢; generalize ∏ i, φ (s + (d i - 1)) = B at k ⊢
    field_simp; linear_combination -k
  · rw [eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨i, -, z⟩ := z
    obtain ⟨j, -, z'⟩ := Finset.prod_eq_zero_iff.1 z'
    have p := z0 _ ((sh_X _ _ _).symm.trans z)
    have q := z0 _ z'
    have : (k' : ℝ) ≤ k := by exact_mod_cast l
    have : (j : ℝ) ≤ k' := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have : (0 : ℝ) ≤ i := by positivity
    simp [d] at p q; linarith
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
open scoped TensorProduct
section alg
variable {V V' E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
  {z : Module.End ℂ V} {z' : Module.End ℂ V'} {S : Module.End ℂ E}
theorem aeval_pairing_eq_zero {A : Multiset ℂ} {Q' R : ℂ[X]} : A.Nodup → (∀ a ∈ A, Q' ∣ R.comp (C a * X)) → ∀ {B : V →ₗ[ℂ] V' →ₗ[ℂ] E},
    (∀ y y', B (aeval z (pr A) y) y' = 0) → (∀ y y', B y (aeval z' Q' y') = 0) → (∀ y y', B (z y) (z' y') = S (B y y')) →
    ∀ y y', aeval S R (B y y') = 0 := by
  induction A using Multiset.induction_on with
  | empty => intro _ _ B k _ _ y y'; rw [show B y y' = 0 by simpa [pr] using k y y', map_zero]
  | cons a A ih =>
    intro nd h B k k' e y y'
    rw [Multiset.nodup_cons] at nd
    have p : pr (a ::ₘ A) = (X - C a) * pr A := by simp [pr]
    obtain ⟨u, w, uw⟩ : IsCoprime (X - C a) (pr A) := (irreducible_X_sub_C a).coprime_iff_not_dvd.2 fun c =>
      nd.1 (rootPolynomial_eval_eq_zero_iff.1 (dvd_iff_isRoot.1 c))
    have cm : ∀ (q : ℂ[X]) y, aeval z q (z y) = z (aeval z q y) := fun q y => (map_aeval_of_intertwining z (fun _ => rfl) q y).symm
    have a1 := ih nd.2 (fun b hb => h b (Multiset.mem_cons_of_mem hb)) (B := B ∘ₗ aeval z (X - C a))
      (fun y y' => by rw [← k y y', p, map_mul]; rfl) (fun y y' => k' _ _) (fun y y' => by simp only [LinearMap.comp_apply, cm, e])
    have a2 := pairing_aeval_eq_zero_of_scalar (B := B ∘ₗ aeval z (pr A)) (z := z) (z' := z') (S := S) (h a (Multiset.mem_cons_self _ _)) (fun y y' => by
      have := k y y'
      rw [p, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
        sub_eq_zero] at this
      simpa [cm] using this) (fun y y' => k' _ _) fun y y' => by simp only [LinearMap.comp_apply, cm, e]
    have : y = aeval z (X - C a) (aeval z u y) + aeval z (pr A) (aeval z w y) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← LinearMap.add_apply, ← map_add, mul_comm,
        mul_comm (pr A), uw]; simp
    rw [this, map_add, LinearMap.add_apply, map_add]
    exact (congrArg₂ (· + ·) (a1 _ _) (a2 _ _)).trans (add_zero 0)
theorem ex_min {G : Type} [Group G] {π : Representation ℂ G V} {U : Subgroup G} {t : G} {Q : ℂ[X]} (Q0 : Q ≠ 0)
    (h : ∀ y, aeval (π t) Q y ∈ cv π U) : ∃ A : Multiset ℂ, (∀ y, aeval (π t) (pr A) y ∈ cv π U) ∧
      ∀ r, (∀ y, aeval (π t) r y ∈ cv π U) → pr A ∣ r := by
  let I : Ideal ℂ[X] :=
    { carrier := {p | ∀ y, aeval (π t) p y ∈ cv π U}
      zero_mem' := fun _ => by simp
      add_mem' := fun a b y => by simpa using add_mem (a y) (b y)
      smul_mem' := fun c p a y => by rw [smul_eq_mul, mul_comm, map_mul]; exact a _ }
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal I).principal
  have mA : ∀ r, r ∈ I ↔ p ∣ r := fun r => by rw [hp]; exact Ideal.mem_span_singleton
  have p0 : p ≠ 0 := by rintro rfl; exact Q0 (zero_dvd_iff.1 ((mA Q).1 h))
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  exact ⟨p.roots, (mA _).2 ⟨C p.leadingCoeff⁻¹, by
    have : C p.leadingCoeff⁻¹ * C p.leadingCoeff = 1 := by rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 p0), C_1]
    unfold pr; linear_combination C p.leadingCoeff⁻¹ * e - Multiset.prod _ * this⟩,
    fun r hr => (prod_multiset_X_sub_C_dvd p).trans ((mA r).1 hr)⟩
theorem pr_dvd_of_nodup_roots {A : Multiset ℂ} (h : A.Nodup) {p : ℂ[X]} (z : ∀ a ∈ A, p.eval a = 0) : pr A ∣ p := by
  by_cases p0 : p = 0
  · simp [p0]
  exact (Multiset.prod_X_sub_C_dvd_iff_le_roots p0 A).2 ((Multiset.le_iff_subset h).2 fun a ha => (mem_roots p0).2 (z a ha))
theorem nodup_abs {G : Type} [Group G] {π : Representation ℂ G V} {P U : Subgroup G} {s : G} {A : Multiset ℂ}
    (n : ∀ p ∈ P, ∀ u ∈ U, p * u * p⁻¹ ∈ U) (tP : s ∈ P) (c : ∀ q ∈ P, q * s * q⁻¹ * s⁻¹ ∈ U)
    (mf : ∀ (w : ℂ) (Y : Submodule ℂ V), (∀ q ∈ P, ∀ f ∈ Y, π q f ∈ Y) → cv π U ≤ Y → ∃ p : ℂ[X], p.eval w ≠ 0 ∧
      ((∀ f ∈ Y, aeval (π s) p f ∈ cv π U) ∨ ∀ f, aeval (π s) p f ∈ Y))
    (a : ∀ y, aeval (π s) (pr A) y ∈ cv π U) (b : ∀ r, (∀ y, aeval (π s) r y ∈ cv π U) → pr A ∣ r) : A.Nodup :=
  Multiset.nodup_iff_le.2 fun w hw => by
  obtain ⟨A1, rfl⟩ := Multiset.le_iff_exists_add.1 hw
  have st : ∀ q ∈ P, ∀ f ∈ cv π U, π q f ∈ cv π U := fun q hq f hf => action_mem_coinvariantsKer_of_conj (n q hq) hf
  have pA : pr (w ::ₘ w ::ₘ 0 + A1) = (X - C w) * ((X - C w) * pr A1) := by simp [pr, mul_assoc]
  obtain ⟨p, p0, hp | hp⟩ := mf w (cv π U ⊔ LinearMap.range (aeval (π s) (X - C w))) (fun q hq f hf => by
    obtain ⟨x, hx, _, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left (st q hq x hx)) ?_
    have : π q (aeval (π s) (X - C w) f) = (π (q * s * q⁻¹ * s⁻¹) (π s (π q f)) - π s (π q f)) + aeval (π s) (X - C w) (π q f) := by
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, map_smul, ← pi_mul]
      rw [show q * s * q⁻¹ * s⁻¹ * (s * q) = q * s by group]; abel
    rw [this]
    exact Submodule.add_mem_sup (action_sub_mem_coinvariantsKer (c q hq) _) ⟨_, rfl⟩) le_sup_left
  · have := b (p * (X - C w)) fun f => by rw [map_mul]; exact hp _ (Submodule.mem_sup_right ⟨f, rfl⟩)
    rw [pA, mul_comm p, mul_dvd_mul_iff_left (X_sub_C_ne_zero w)] at this
    exact p0 (dvd_iff_isRoot.1 ((dvd_mul_right _ _).trans this))
  · have := b (((X - C w) * pr A1) * p) fun f => by
      obtain ⟨x, hx, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (hp f)
      rw [map_mul, Module.End.mul_apply, ← e, map_add, ← Module.End.mul_apply _ _ y, ← map_mul, mul_comm _ (X - C w), ← pA]
      exact add_mem (BernsteinZelevinskyTheory.aeval_mem (st _ tP) _ hx) (a y)
    rw [pA, mul_comm _ p, mul_dvd_mul_iff_right (mul_ne_zero (X_sub_C_ne_zero w) (rootPolynomial_monic _).ne_zero)] at this
    exact p0 (dvd_iff_isRoot.1 this)
end alg
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} {c : ℝ}
theorem mf2 (D : SquareIntegrableExponents.Desc σ d c) (r2 : β.r = 2) (w : ℂ) (Y : Submodule ℂ (leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ)))
    (hY : ∀ q ∈ (glD v _).P (mu β), ∀ f ∈ Y, SquareIntegrableExponents.BlockInduction₂ σ q f ∈ Y) (le : cv (SquareIntegrableExponents.BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) ≤ Y) :
    ∃ p : ℂ[X], p.eval w ≠ 0 ∧ ((∀ f ∈ Y, aeval (SquareIntegrableExponents.BlockInduction₂ σ (Jac.tG v (mu β))) p f ∈ cv (SquareIntegrableExponents.BlockInduction₂ σ) (unipotentRadicalGL (mu β) _)) ∨
      ∀ f, aeval (SquareIntegrableExponents.BlockInduction₂ σ (Jac.tG v (mu β))) p f ∈ Y) := by
  have key : ∀ s α, SquareIntegrableExponents.Val (lv β) (nT σ) (mu β) s α → (‖α‖ = qv v ^ (-SquareIntegrableExponents.GG d c (mu β) (mu β)) ↔ ∀ a, mu β (s a) = mu β a) :=
    fun s α h => by
    rw [D.val h, (Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'), neg_inj, add_eq_left, Int.cast_eq_zero]
    refine ⟨fun e a => ?_, fun e => by simp [e]⟩
    have z : ∑ a, (mu β (s a) - mu β a) ^ 2 = 0 := by
      have := Equiv.sum_comp s fun a => mu β a * mu β a
      rw [Finset.sum_congr rfl (g := fun a => mu β (s a) * mu β (s a) + mu β a * mu β a - 2 * (mu β a * mu β (s a)))
        fun a _ => by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 z a (by simp)
  obtain ⟨p, p0, hp⟩ := SquareIntegrableExponents.mf (lv β) (smooth_nS (smooth_ten fun i => (D.g i).1)) (irr_tw (irred_ten fun i => (D.g i).1))
    ((BlockJacquetDatum v β).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (D.g i).2)) (y := mu β) (fun a b r => r.2) {w} (fun s s' α h α' h' k k' a => by
      obtain rfl : α = w := h
      obtain rfl : α' = α := h'
      have h := (key _ _ k).symm.trans (key _ _ k')
      by_cases e : ∀ a, mu β (s a) = mu β a
      · rw [e, h.1 e]
      obtain ⟨a1, h1⟩ := not_forall.1 e; obtain ⟨a2, h2⟩ := not_forall.1 (_root_.mt h.2 e)
      have g1 := k.1 a a1; have g2 := k'.1 a a2
      have bd : ∀ a, mu β a = 0 ∨ mu β a = -1 := fun a => by have := (β.blk a).2; simp only [mu]; omega
      have := bd a; have := bd a1; have := bd a2; have := bd (s a); have := bd (s' a); have := bd (s a1); have := bd (s' a2)
      omega) Y hY le
  rw [SquareIntegrableExponents.gl_t] at hp
  exact ⟨p, p0 w rfl, hp⟩
theorem nodup_I (D : SquareIntegrableExponents.Desc σ d c) (r2 : β.r = 2) {Q : ℂ[X]} (Q0 : Q ≠ 0)
    (h : ∀ y, aeval ((parabolicProduct β σ).π (tμ n v (mu β))) Q y ∈ cv (parabolicProduct β σ).π (unipotentRadicalGL (mu β) _)) :
    ∃ A : Multiset ℂ, A.Nodup ∧ ∀ y, aeval ((parabolicProduct β σ).π (tμ n v (mu β))) (pr A) y ∈ cv (parabolicProduct β σ).π (unipotentRadicalGL (mu β) _) := by
  have tt : tμ n v (mu β) = Jac.tG v (mu β) := (glDatum_torus_eq₂ _).symm.trans (SquareIntegrableExponents.gl_t _)
  rw [tt] at h ⊢
  let T : (parabolicProduct β σ).Y →ₗ[ℂ] _ := Submodule.inclusion (ind_eq σ).ge
  have e : EqOn (parabolicProduct β σ).π (SquareIntegrableExponents.BlockInduction₂ σ) ⊤ T := fun _ _ _ => rfl
  have k : ∀ p y, T (aeval ((parabolicProduct β σ).π (Jac.tG v (mu β))) p y) = aeval (SquareIntegrableExponents.BlockInduction₂ σ (Jac.tG v (mu β))) p (T y) :=
    map_aeval_of_intertwining T fun y => e _ y trivial
  obtain ⟨A, a, b⟩ := ex_min (π := SquareIntegrableExponents.BlockInduction₂ σ) (U := unipotentRadicalGL (mu β) _) (t := Jac.tG v (mu β)) Q0 fun f => by
    have := e.cv _ (h ⟨f.1, (ind_eq σ).le f.2⟩); rwa [k] at this
  refine ⟨A, nodup_abs ((glD v _).conj_mem_unipotentRadical₂ (mu β)) ?_ (fun q hq => ?_) (mf2 D r2) a b, fun y => SquareIntegrableExponents.mem_coinvariantKernel_of_injective ((glD v _).exh trivial) Red.smooth_induced_rep (smooth_leviInducedRepresentation _) e
    (Submodule.inclusion_injective _) (by have := a (T y); rw [← k] at this; exact this)⟩
  · rw [← SquareIntegrableExponents.gl_t]; exact (glD v _).L_le _ ((glD v _).t_L trivial _)
  · refine Blocks.hasLeviComponent_one_iff.1 ?_
    have a := BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨q, hq⟩
    have b := β.hasLeviComponent_levi (SquareIntegrableExponents.lt β v (mu β))
    rw [SquareIntegrableExponents.lt_levi] at b
    convert ((a.mul b).mul a.inv).mul b.inv using 1
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, SquareIntegrableExponents.lt]
    rw [← tG_commute_of_mem_levGL (mem_weightLeviGL.2 fun x y e => absurd (SquareIntegrableExponents.lev (x.2.trans y.2.symm)) e)]; simp
end
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle} {Q : ℂ[X]} {σ : Rp (GG m v)}
theorem cusp_pole (hc : Continuous ψ) (h1 : ψ ≠ 1) (h : Cu σ ψ) (d : IsDual σ (th σ)) (L : LL σ (th σ) ψ Q) : Q.eval 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
  obtain ⟨a, a0, hR⟩ := cusp_R h h.th
  obtain ⟨Λ, S⟩ := h.wt hc h1
  obtain ⟨Λ', S'⟩ := h.th.wt hc h1
  obtain ⟨P, Pd, ε, E⟩ := le_eq S S'.flip
  obtain ⟨-, b⟩ := lPolynomial_of_lEpsilonFactors hc h1 S.s S'.s (.inr (.inr ⟨rfl, E⟩))
  obtain ⟨B, B0, i⟩ := d
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 B0
  obtain ⟨y', hy'⟩ := DFunLike.ne_iff.1 hy
  rw [L.uniq ((LL_congr_of_Wh_eq (fun _ => rfl) (th_th _)).1 b).symm]
  simpa [Xs] using pair_pole S S'.flip E (fun j p q => hR j p (by simpa using q)) (QQ_of_forall_eq_one k fun j _ l => if_neg (by omega))
    (if_pos ⟨rfl, rfl⟩) (s := 0) (fun g y y' => by rw [i, sub_zero, normDetPow_zero, one_mul]) hy'
theorem QQ_eq_comp_of_single_factor {R : ℕ → ℂ[X]} (m0 : 0 < m) (d : ℕ) (h : ∀ j, 0 < j → j ≤ m + d → j ≠ m → R j = 1) :
    ∃ κ : ℂ, κ ≠ 0 ∧ DescentPolynomial v R (m + d) = (R m).comp (C κ * X ^ m) := by
  induction d with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact ⟨1, one_ne_zero, by simp [DescentPolynomial, MirabolicRankinSelberg.nxt, QQ_of_forall_eq_one k fun j a b => h j a (by omega) (by omega)]⟩
  | succ d ih =>
    obtain ⟨κ, a, e⟩ := ih fun j a b => h j a (by omega)
    refine ⟨κ * (qv v : ℂ)⁻¹ ^ m, mul_ne_zero a (pow_ne_zero _ (inv_ne_zero qc0)), ?_⟩
    rw [← add_assoc, DescentPolynomial, MirabolicRankinSelberg.nxt, h _ (by omega) (by omega) (by omega), e, comp_assoc]
    simp [mul_pow, mul_assoc, ← C_pow]
theorem not_sq {R : ℂ[X]} (h : R.Separable) (m0 : 0 < m) {κ c : ℂ} (k0 : κ ≠ 0) (c0 : c ≠ 0) :
    ¬ (X - 1) ^ 2 ∣ (R.comp (C κ * X ^ m)).comp (C c * X) := fun ⟨D, e⟩ => by
  have a := congrArg (eval 1) e
  have b := congrArg (fun p => eval 1 (derivative p)) e
  simp [derivative_comp, eval_comp, derivative_pow, k0, c0, m0.ne'] at a b
  simpa [a, b] using (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).1 h (κ * c ^ m)
theorem SatisfiesTemperedBound.tw {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} {t} (h : SatisfiesTemperedBound ρ t) (c : ℂ) : SatisfiesTemperedBound (ρ.tw c) (t + c.re) :=
  fun μ x e => by have := h _ _ (isRealExponent_of_twist e); linarith
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {c : ℝ}
theorem top_I (D : SquareIntegrableExponents.Desc π m c) (r2 : β.r = 2) (w : HasWhittakerTypeFunctional (parabolicProduct β π) ψ) {j} (j0 : 0 < j) (j1 : j < n) (j2 : j ≠ m) :
    cv (parabolicProduct β π).π (unipotentRadicalGL (om n j) (Fv F v)) = ⊤ := by
  obtain ⟨Q, Q0, h⟩ := w.choose_spec.p (om n j)
  obtain ⟨A, a, b⟩ := ex_poly Q0 h
  obtain rfl : A = 0 := Multiset.eq_zero_of_forall_notMem fun z hz => by
    obtain ⟨s, x, e, -⟩ := exponent_of_induced (fun i => (D.g i).1) ((a z).1 hz)
    have k : ∀ i, ∑ a : β.B i, om n j (s a.1) = 0 ∨ ∑ a : β.B i, om n j (s a.1) = m := fun i => by
      obtain ⟨_, q, -⟩ := e i
      obtain ⟨a0, h0⟩ := β.surj i
      have : ∀ a : β.B i, om n j (s a.1) = om n j (s a0) := fun a => by_contra fun e =>
        q.ne_top ((D.g i).2 _ trivial fun c => e (c a ⟨a0, h0⟩ trivial))
      simp only [this, Finset.sum_const, Finset.card_univ, D.un i]
      unfold om; split_ifs <;> simp
    have e := (Fintype.sum_fiberwise β.blk fun a => om n j (s a)).trans ((Equiv.sum_comp s _).trans (fundamentalCoweight_form_and_sum j1.le).2)
    have := D.un.mul
    obtain ⟨r, _, _, _⟩ := β
    obtain rfl : r = 2 := r2
    rw [Fin.sum_univ_two] at e
    simp only at this
    rcases k 0 with a | a <;> rcases k 1 with b | b <;> have := e.symm.trans (congrArg₂ (· + ·) a b) <;> omega
  exact eq_top_iff.2 fun y _ => by simpa [pr] using b y
theorem mid_I (D : SquareIntegrableExponents.Desc π m c) (r2 : β.r = 2) (w : HasWhittakerTypeFunctional (parabolicProduct β π) ψ) (g : (parabolicProduct β π).Good) :
    ∃ R : ℂ[X], R.Separable ∧ KillsJacquetPairings (parabolicProduct β π).π (th (parabolicProduct β π)).π m R := by
  classical
  obtain ⟨Q, Q0, h⟩ := w.choose_spec.p (mu β)
  obtain ⟨A, nd, a⟩ := nodup_I D r2 Q0 h
  obtain ⟨ω, ω0, e⟩ := cen_t g
  have n2 := D.un.mul
  rw [r2] at n2
  have m0 := D.pos
  have bl : ∀ a : Fin n, mu β a = if a.val < m then 0 else -1 := fun a => by
    have h1 := D.un.div a
    have h2 := (β.blk a).2
    have h3 := Nat.div_eq_zero_iff_lt m0 (x := a.val)
    simp only [mu]; split_ifs <;> omega
  have o1 : om n m = mu β + fun _ => 1 := funext fun a => by simp only [om, Pi.add_apply, bl]; split_ifs <;> rfl
  have o2 : (fun a : Fin n => -om n m a.rev) = mu β := funext fun a => by
    have := a.2; simp only [om, bl, Fin.val_rev]; split_ifs <;> omega
  have o3 : unipotentRadicalGL (om n m) (Fv F v) = unipotentRadicalGL (mu β) _ := Subgroup.ext fun u => by simp [mem_unipotentRadicalGL, Rad, o1]
  let s := ((A.map (ω * ·)).bind fun a => A.map (a * ·)).toFinset
  refine ⟨∏ c ∈ s, (X - C c), separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id, fun E _ _ B S p q r =>
    aeval_pairing_eq_zero (A := A.map (ω * ·)) (Q' := pr A) (nd.map (mul_right_injective₀ ω0)) (fun a ha => pr_dvd_of_nodup_roots nd fun b hb => ?_)
      (fun y y' => SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (q := B.flip y') (fun u hu y => p u hu y y') ?_) (fun y y' => SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (fun u hu => q u hu y) ?_) r⟩
  · simp only [eval_comp, eval_prod, eval_sub, eval_mul, eval_C, eval_X]
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.2 (Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ hb⟩)) (sub_self _)
  · obtain ⟨t, ht⟩ := rootPolynomial_dvd_comp_scale ω A
    rw [o3, o1, tμ_add, map_mul, e, mul_smul_comm, mul_one, show aeval (ω • (parabolicProduct β π).π (tμ n v (mu β))) (pr (A.map (ω * ·))) =
      aeval ((parabolicProduct β π).π (tμ n v (mu β))) ((pr (A.map (ω * ·))).comp (C ω * X)) by simp [aeval_comp, Algebra.smul_def], ht, map_mul]
    exact a _
  · rw [th_pi, star_t, o2]; exact cv_radGL_neg_rev_le_cv_th _ (o2 ▸ a y')
theorem two_prod {r : ℕ} (r2 : r = 2) (Q1 : Q.eval 1 = 0) {P} (hP : P = ∏ i : Fin r, ∏ j : Fin r, Ld.sh v (rhoB r i + -rhoB r j.rev) Q) :
    (X - 1) ^ 2 ∣ P ∧ P.eval (Xs v 1) = 0 := by
  subst r2
  have s0 : X - 1 ∣ Ld.sh v 0 Q := (dvd_iff_isRoot (a := 1)).2 (by simpa [Ld.sh] using Q1)
  simp only [Fin.prod_univ_two, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, add_neg_cancel] at hP
  refine ⟨by rw [hP, sq]; exact mul_dvd_mul (s0.mul_left _) (s0.mul_right _), ?_⟩
  simp only [hP, eval_mul, sh_X]
  rw [show 1 + (rhoB 2 1 + -rhoB 2 0) = 0 by simp [rhoB]; ring, show Xs v 0 = 1 by simp [Xs], Q1, mul_zero, mul_zero]
theorem fin_r1 {ρ : Rp (GG n v)} (w : HasWhittakerTypeFunctional ρ ψ) (g : ρ.Good) (m0 : 0 < m) (l : m < n) {Rm : ℂ[X]} (sep : Rm.Separable)
    (pk : KillsJacquetPairings ρ.π (th ρ).π m Rm) (top : ∀ j, 0 < j → j < n → j ≠ m → cv ρ.π (unipotentRadicalGL (om n j) (Fv F v)) = ⊤)
    (h : ∀ P, LL ρ (th ρ) ψ P → (X - 1) ^ 2 ∣ P ∧ P.eval (Xs v 1) = 0) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨Λ', S'⟩ := w.th.flip
  obtain ⟨Λ, S⟩ := w
  obtain ⟨P, Pd, ε, L⟩ := le_eq S S'
  obtain ⟨l1, l2⟩ := lPolynomial_of_lEpsilonFactors S.c S.c1 S.s S'.s (.inr (.inr ⟨rfl, L⟩))
  have e := l1.uniq ((LL_congr_of_Wh_eq (fun _ => rfl) (th_th _)).1 l2).symm
  obtain ⟨R', -, pk', -⟩ := ex_R S S'
  let R : ℕ → ℂ[X] := fun j => if j = m then Rm else if j = m + d + 1 then R' j else 1
  obtain ⟨κ, k0, hQ⟩ := QQ_eq_comp_of_single_factor (v := v) (R := R) m0 d fun j a b c => by simp only [R, if_neg c]; exact if_neg (by omega)
  refine exc S S' g.2 L (exceptional_of_double_zero S S' (R := R) (fun j a b => ?_) (h P l1).1 ?_) (e ▸ (h P l1).2)
  · simp only [R]; split_ifs with p q
    · exact p ▸ pk
    · exact pk' j
    · exact jacquetPoly_one (top j a (by omega) p)
  · rw [hQ]; simp only [R, if_true]
    exact not_sq sep m0 k0 (by exact_mod_cast (inv_pos.2 (residueCard_pos₃ _)).ne')
end
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {σ : Rp (GG m x.v)} {β : Blocks n} {P Q : ℂ[X]}
theorem prod_0 (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) {π : ∀ i, Rp (GLv (β.B i) x.v)} (gb : HasIrreducibleGenericBlocks π ψ) {t : Fin β.r → ℝ}
    (an : Antitone t) (T : ∀ i, SatisfiesTemperedBound (π i) (t i)) {Q : Fin β.r → Fin β.r → ℂ[X]} (q : ∀ i j, IsReindexedLPolynomial (π i) (du (π j)) ψ (Q i j))
    (l1 : LL (parabolicProduct β π) (th (parabolicProduct β π)) ψ P) : P = ∏ i : Fin β.r, ∏ j : Fin β.r, Q i j.rev :=
  inducedLFactorMultiplicative_of_gamma J G _ n n β (rv β) π (rπ π) t (fun i => -t i.rev) (fun i j => Q i j.rev) P rfl hn hn gb gb.rv an
    (fun i j l => neg_le_neg (an (Fin.rev_le_rev.2 l))) T (fun i => (T _).du.rx _)
    (fun i j => (isReindexedLPolynomial_reindex_iff (.refl _) _).2 (q _ _)) ((LL_congr_of_Wh_eq (fun _ => rfl) whittakerModel_induced_reverse).1 l1)
theorem prod_P (J : RankinSelbergGammaMultiplicative) (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) (cu : Cu σ ψ) {t} (T : SatisfiesTemperedBound σ t) (e : ∀ i, β.B i ≃ Fin m) (M : LL σ (th σ) ψ Q)
    (l1 : LL (parabolicProduct β fun i => (reidx (e i) σ).tw (rhoB β.r i)) (th (parabolicProduct β fun i => (reidx (e i) σ).tw (rhoB β.r i))) ψ P) :
    P = ∏ i : Fin β.r, ∏ j : Fin β.r, Ld.sh x.v (rhoB β.r i + -rhoB β.r j.rev) Q := by
  have an : Antitone fun i : Fin β.r => t + (rhoB β.r i).re := fun i j l => by
    have : (i : ℝ) ≤ j := by exact_mod_cast l
    simp [rhoB]; linarith
  have M' : IsReindexedLPolynomial σ (du σ) ψ Q := (lPolynomial_reindex_iff (.refl _) Fin.revPerm).1 (by rw [reindex_refl_rep]; exact M)
  refine prod_0 J G hn (hasIrreducibleGenericBlocks_twist_of_cuspidal cu e _) an (fun i => (T.rx _).tw _) (Q := fun i j => Ld.sh x.v (rhoB β.r i + -rhoB β.r j) Q)
    (fun i j => ?_) l1
  rw [du_tw_eq_tw_neg, du_reidx_comm]
  exact lb_of G cu.2.1 (good_dual₂ cu.2.1) _ _ _ _ M'
theorem r1 (J : RankinSelbergGammaMultiplicative) : Ja.R1 := fun x m σ c n β e r2 ir => by
  obtain ⟨ψ, G⟩ : ∃ ψ, WeilDeligneTheory.GoodPsi x ψ := ⟨_, (WeilDeligneTheory.psi'.std x).2⟩
  have cu := isGenericCuspidal_of_supercuspidal G c
  have d1 : (0 : ℝ) < m := Nat.cast_pos.2 c.1
  obtain ⟨e0, ce0⟩ := BernsteinZelevinskyTheory.exists_isCentralExponent c.2.1
  have ce : SquareIntegrableExponents.HasCentralExponent σ (m * (e0 / m)) := fun z => let ⟨ω, a, b⟩ := ce0 z
    ⟨ω, LinearMap.ext a, by rwa [mul_div_cancel₀ _ d1.ne']⟩
  have gb := hasIrreducibleGenericBlocks_twist_of_cuspidal cu e fun i => rhoB β.r i
  have u : SquareIntegrableExponents.Un β m := fun k => (Fintype.card_congr (e k)).trans (Fintype.card_fin m)
  have D := Ja.desc (s := 0) c ce (τ := fun i => (reidx (e i) σ).tw (rhoB β.r i)) fun k => by
    have : rhoB β.r k = ((0 + (β.rho k).re / m : ℝ) : ℂ) := by rw [u.rho, mul_div_cancel_right₀ _ d1.ne']; simp [rhoB]
    rw [this]; exact Ja.tw_tw c.2.1 (e k) _
  have T := of_hc zero_le_one (SquareIntegrableExponents.hc_cusp c.1 cu.2.2.1 c.2.1 ce 1)
  have g : (parabolicProduct β fun i => (reidx (e i) σ).tw (rhoB β.r i)).Good := ⟨Red.smooth_induced_rep, BernsteinZelevinskyTheory.irr_fn.1 ir⟩
  have w := gb.wt G
  have n2 := u.mul
  have m0 := c.1
  rw [r2] at n2
  obtain ⟨Q, _, _, E⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ c.1 c.1 c.2.1 cu.th.2.1 G.1 G.2 cu.2.2.2 cu.th.2.2.2
  have M := (lPolynomial_of_lEpsilonFactors G.1 G.2 c.2.1.1 cu.th.2.1.1 E).1
  obtain ⟨Rm, sep, pk⟩ := mid_I D r2 w g
  exact fin_r1 w g m0 (by omega) sep pk (fun j a b c => top_I D r2 w a b c) fun P l =>
    two_prod r2 (cusp_pole G.1 G.2 cu (Ld.sc_unit c G.1 G.2).2 M) (prod_P J G (by omega) cu T e M l)
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red hiding emb_self gen_iff
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx act mem_I)
open AutomorphicComparison (ParabolicInducedSpace)
open Jac hiding act AA Gd
open SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open Ja (Mono)
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle}
theorem gen_of {ρ : Rp (GG n x.v)} {ρ' : Rp (GG m x.v)} {P} (L : LL ρ ρ' ψ P) : AutomorphicRepresentationsGL.Generic ρ ψ := by
  by_contra c
  simpa using Ja.span_quot L ⊥ (by
    rintro _ ⟨a, b, W, p, W', q, Φ, rfl⟩ e h
    obtain rfl : W = 0 := by_contra fun z => c ⟨W, p, z⟩
    exact (quot_iff.1 h).1.zero ((quot_iff.1 h).2.mono fun s e => by simp [e, QuotientZetaIntegral, fk, intN]).frequently)
end LocalHarmonicAnalysis.WhittakerTypeLFactors
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL WhittakerTypeLFactors Polynomial
theorem jpss_langlandsType_lFactor_of_gamma_multiplicativity (J : RankinSelbergGammaMultiplicative) : RankinSelbergLFactorOfInduced := fun x n n' β β' Δ Δ' ψ P Q hn hn' G ⟨t, a, h⟩ ⟨t', a', h'⟩ L q => by
  have g : ∀ {n} {β : SymplecticTransfer.Blocks n} {Δ : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) x.v)} {i m σ k}, IsSeg (m := m) σ k (reindexToFin (Δ i)) → (Δ i).Good :=
    fun {n β Δ i m σ k} h => reindex_reindex_symm₂ (Fintype.equivFin _) (Δ i) ▸ Lc.good_reidx _ h.2.1
  choose m σ k h e using h
  choose m' σ' k' h' e' using h'
  have q := fun i j => (LF_iff_LL G.1 G.2 (h i).2.1.1 (h' j).2.1.1).1 (q i j)
  exact inducedLFactorMultiplicative_of_gamma J G _ _ _ β β' Δ Δ' t t' Q P rfl hn hn' (fun i => ⟨g (h i), gen_of (q i ⟨0, r_pos hn' _⟩)⟩)
    (fun j => ⟨g (h' j), gen_of (q ⟨0, r_pos hn _⟩ j).symm⟩) a a' (fun i => (Ja.segment_exponent_condition (r1 J) G (h i) (e i)).satisfiesTemperedBound_of_reindex _)
    (fun i => (Ja.segment_exponent_condition (r1 J) G (h' i) (e' i)).satisfiesTemperedBound_of_reindex _) q ((LF_iff_LL G.1 G.2 Red.smooth_induced_rep Red.smooth_induced_rep).1 L)
theorem jpss_discreteSeries_lFactor_of_gamma_multiplicativity (J : RankinSelbergGammaMultiplicative) : RankinSelbergLFactorOfSegments := fun x n n' m m' σ σ' k k' Δ Δ' ψ P Q G a a' e e' L M s => by
  replace L := (LF_iff_LL G.1 G.2 a.2.1.1 a'.2.1.1).1 L
  replace M := (LF_iff_LL G.1 G.2 a.1.2.1.1 a'.1.2.1.1).1 M
  have T := Ja.segment_exponent_condition (r1 J) G a e
  have T' := Ja.segment_exponent_condition (r1 J) G a' e'
  have key : ∀ k k' : ℕ, (∏ j : Fin (k' + 1), Ld.sh x.v ((k - k') / 2 + j) Q).eval (MirabolicRankinSelberg.Xs x.v s) =
      ∏ i ∈ Finset.range (k' + 1), evq x.v Q (s + ((k + k' : ℂ) / 2 - i)) := fun k k' => by
    rw [eval_prod, ← Finset.prod_range_reflect, Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by
      rw [sh_X, Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 j.2)]; unfold evq MirabolicRankinSelberg.Xs; congr 3; ring
  rcases le_total k' k with l | l
  · rw [min_eq_right l, ← key, ← core82 J G a a' e e' T T' (gen_of L) (gen_of L.symm) l L M]; rfl
  · rw [min_eq_left l, add_comm (k : ℂ), ← key, ← core82 J G a' a e' e T' T (gen_of L.symm) (gen_of L) l L.symm M.symm]; rfl
theorem j82 : RankinSelbergLFactorOfSegments := jpss_discreteSeries_lFactor_of_gamma_multiplicativity j31
theorem j94 : RankinSelbergLFactorOfInduced := jpss_langlandsType_lFactor_of_gamma_multiplicativity j31
end LocalHarmonicAnalysis
end
end

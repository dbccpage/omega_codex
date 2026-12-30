import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.CosetConvolution
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.BoundedMatrices
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def AntidiagonalTranspose {R : Type} (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin k) R := Mᵀ.submatrix Fin.revPerm Fin.revPerm

theorem antidiagonalTranspose_mul (M N : Matrix (Fin k) (Fin k) K) : AntidiagonalTranspose (M * N) = AntidiagonalTranspose N * AntidiagonalTranspose M := by
  simp only [AntidiagonalTranspose, transpose_mul, submatrix_mul_equiv]
theorem antidiagonalTranspose_one : AntidiagonalTranspose (1 : Matrix (Fin k) (Fin k) K) = 1 := by
  simp only [AntidiagonalTranspose, transpose_one, submatrix_one_equiv]

def BorelPreservingInvolution : GL (Fin k) K →* GL (Fin k) K where
  toFun c := ⟨AntidiagonalTranspose c⁻¹.val, AntidiagonalTranspose c.val, by rw [← antidiagonalTranspose_mul, Units.mul_inv, antidiagonalTranspose_one], by rw [← antidiagonalTranspose_mul, Units.inv_mul, antidiagonalTranspose_one]⟩
  map_one' := Units.ext (by simpa using antidiagonalTranspose_one)
  map_mul' a b := Units.ext (by
    show AntidiagonalTranspose _ = AntidiagonalTranspose _ * AntidiagonalTranspose _
    rw [← antidiagonalTranspose_mul, _root_.mul_inv_rev, Units.val_mul])

theorem borelPreservingInvolution_involutive (c : GL (Fin k) K) : BorelPreservingInvolution (BorelPreservingInvolution c) = c := Units.ext (by
  show AntidiagonalTranspose (AntidiagonalTranspose c.val) = _
  ext a b; simp [AntidiagonalTranspose])

variable {V : P ka K} {c : GL (Fin k) K} {j : ℤ} {N : B.HDiv ka K}

theorem borelInvolution_mem_maximalCompact (h : c ∈ Kx k V) : BorelPreservingInvolution c ∈ Kx k V :=
  mem_Kg_iff_integral_and_inv_integral.2 ⟨fun _ _ => (mem_Kg_iff_integral_and_inv_integral.1 h).2 _ _, fun _ _ => (mem_Kg_iff_integral_and_inv_integral.1 h).1 _ _⟩

theorem cong_borelPreservingInvolution (h : Cong V j c) : Cong V j (BorelPreservingInvolution c) := ⟨borelInvolution_mem_maximalCompact h.1, fun t ht a b => by
  have := (cong_mul_inv (cong_one V j) h).2 t ht b.rev a.rev
  rw [one_mul] at this
  rw [← antidiagonalTranspose_one]
  exact this⟩

theorem weight_borelPreservingInvolution_inv : (fp V j (BorelPreservingInvolution c⁻¹) : Om) = fp V j c := by
  have key : ∀ c : GL (Fin k) K, (fp V j c : Om) ≠ 0 → (fp V j (BorelPreservingInvolution c⁻¹) : Om) = fp V j c := fun c h => by
    obtain ⟨M, a, b⟩ := exists_integral_matrix_of_fp_ne_zero h
    have e : (BorelPreservingInvolution c⁻¹).val = AntidiagonalTranspose c.val := rfl
    rw [fp_eq_prod_of_residue_rank M a b, fp_eq_prod_of_residue_rank (AntidiagonalTranspose M) (by rw [e, ← a]; rfl) (by rw [e, AntidiagonalTranspose, det_submatrix_equiv_self, det_transpose]; exact b),
      show (AntidiagonalTranspose M).map (IsLocalRing.residue V.1) = AntidiagonalTranspose (M.map (IsLocalRing.residue V.1)) from rfl, AntidiagonalTranspose, rank_submatrix, rank_transpose]
  by_cases H : (fp V j c : Om) = 0
  · by_contra e
    have := key _ fun e' => e (e'.trans H.symm)
    rw [← map_inv, borelPreservingInvolution_involutive, inv_inv] at this
    exact e this.symm
  · exact key c H

theorem fj_borelPreservingInvolution₂ (hj : j ≠ 0) : (fj V j (BorelPreservingInvolution c) : Om) = fj V (-j) c := by
  rw [← fj_neg_inv hj, fj, fj, inv_inv, ← map_inv, weight_borelPreservingInvolution_inv, ← weight_borelPreservingInvolution_inv (c := c⁻¹), inv_inv]

def FamilyBorelInvolution : Fam ka K k →* Fam ka K k := BorelPreservingInvolution.compLeft _

theorem familyBorelInvolution_involutive (g : Fam ka K k) : FamilyBorelInvolution (FamilyBorelInvolution g) = g := funext fun _ => borelPreservingInvolution_involutive _
theorem isAdelicFamily_familyBorelInvolution {g : Fam ka K k} (h : IsAdelicFamily g) : IsAdelicFamily (FamilyBorelInvolution g) := h.subset fun _ a b => a (borelInvolution_mem_maximalCompact b)

omit [Field Om] in
theorem au_top_comp_familyBorelInvolution {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) : IsLeftRightInvariantOfLevel ⊤ N fun g => φ (FamilyBorelInvolution g) := ⟨h.1, fun g a γ _ x b => by
  simp only [map_mul]
  exact h.2 _ (isAdelicFamily_familyBorelInvolution a) (BorelPreservingInvolution γ) trivial _ fun V => cong_borelPreservingInvolution (b V)⟩

omit [Field Om] in
theorem automorphic_mul_mulSingle_mul_of_mem {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) (hV : N V = 0) {g} (hg : IsAdelicFamily g) (c x : GL (Fin k) K) (hx : x ∈ Kx k V) :
    φ (g * Pi.mulSingle V (c * x)) = φ (g * Pi.mulSingle V c) := by
  have := h.2 _ (ad_mul hg (ad_single V c)) 1 trivial (Pi.mulSingle V x) fun W => by
    by_cases e : W = V
    · subst e; simpa [hV] using cong_zero hx
    · simpa [e] using cong_one _ _
  rwa [show cst 1 = (1 : Fam ka K k) from rfl, one_mul, mul_assoc, ← Pi.mulSingle_mul] at this

theorem hk_neg_comp_familyBorelInvolution {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) (hV : N V = 0) (hj : j ≠ 0) {g} (hg : IsAdelicFamily g) :
    ConstantExtensionBaseChange.hk V (-j) (fun g => φ (FamilyBorelInvolution g)) g = ConstantExtensionBaseChange.hk V j φ (FamilyBorelInvolution g) := by
  refine Eq.trans (finsum_congr fun c => ?_) (finsum_coset_out_equiv (J := Kx k V) (fun c => fj V j c * φ (FamilyBorelInvolution g * Pi.mulSingle V c)) (fun c x hx => ?_)
    ⟨BorelPreservingInvolution, BorelPreservingInvolution, borelPreservingInvolution_involutive, borelPreservingInvolution_involutive⟩ fun a b => ?_)
  · simp only [Equiv.coe_fn_mk, fj_borelPreservingInvolution₂ hj, map_mul]
    congr 3
    exact funext (Pi.apply_mulSingle (fun _ => BorelPreservingInvolution) (fun _ => map_one _) V _)
  · have := fj_biinvariant (Om := Om) (j := j) (c := c) (one_mem _) hx
    rw [one_mul] at this
    simp only [this, automorphic_mul_mulSingle_mul_of_mem h hV (isAdelicFamily_familyBorelInvolution hg) c x hx]
  · simp only [Equiv.coe_fn_mk, ← map_inv, ← map_mul]
    exact ⟨borelInvolution_mem_maximalCompact, fun h => borelPreservingInvolution_involutive (a⁻¹ * b) ▸ borelInvolution_mem_maximalCompact h⟩

theorem uj_val_eq_one_add_and_inv_val_eq_one_sub (a : ℕ) (u : PlaceIndexedVector ka K (Fin k × Fin k)) (V : P ka K) (n : Matrix (Fin k) (Fin k) K)
    (hn : n = Matrix.of fun x y : Fin k => if (x : ℕ) < a ∧ a ≤ y then u (x, y) V else 0) : (uj a u V).val = 1 + n ∧ (uj a u V)⁻¹.val = 1 - n := by
  have h1 : n * n = 0 := by
    ext x y
    rw [Matrix.mul_apply, hn]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [of_apply]
    split_ifs <;> first | omega | simp
  have h2 : (1 + n) * (1 - n) = 1 := by rw [add_mul, mul_sub n, h1]; simp
  have h3 : (uj a u V).val = 1 + n := by
    have : (Matrix.of fun x y : Fin k => if x = y then 1 else if (x : ℕ) < a ∧ a ≤ y then u (x, y) V else 0) = 1 + n := by
      ext x y
      simp only [hn, of_apply, Matrix.add_apply, one_apply]
      split_ifs <;> first | omega | simp
    rw [uj, this, gl, dif_pos (Matrix.isUnit_det_of_right_inverse h2).ne_zero]; rfl
  exact ⟨h3, Units.inv_eq_of_mul_eq_one_right (h3 ▸ h2)⟩

theorem isC0_precomp {gen K0 om ψ} (hC : C0) (h1 : F1) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) :
    IsCuspFormWithoutCentralCharacter N fun g => φ (FamilyBorelInvolution g) := by
  have c := hC ka K Om gen K0 om ψ k F N
  obtain ⟨a, b⟩ := (c φ).1.1 h
  refine (c _).1.2 ⟨au_top_comp_familyBorelInvolution a, fun j j0 jk g hg => ?_⟩
  have hg := isAdelicFamily_familyBorelInvolution hg
  have s := (((c φ).2 (k - j)).2 _ 0 ⟨a.1, fun g x γ _ => a.2 g x γ trivial⟩ hg fun _ => zero_mem _).1
  have := (h1 ka K Om gen K0 om ψ k F _ _ s).2.2.2.2.2 (Fin k × Fin k) (Matrix.of fun x y => if y = (x.2.rev, x.1.rev) then -1 else 0)
    fun v => ⟨fun x => -v (x.2.rev, x.1.rev), by ext x; simp [mulVec, dotProduct]⟩
  refine Eq.trans (congrArg av (funext fun u => ?_)) (this.trans (b _ (by omega) (by omega) _ hg))
  simp only [map_mul]
  congr 2
  refine funext fun V => Units.ext ?_
  rw [(uj_val_eq_one_add_and_inv_val_eq_one_sub _ _ V _ rfl).1]
  show AntidiagonalTranspose (uj j u V)⁻¹.val = _
  rw [(uj_val_eq_one_add_and_inv_val_eq_one_sub _ _ V _ rfl).2]
  ext x y
  have : ((y.rev : ℕ) < j ∧ j ≤ x.rev) ↔ ((x : ℕ) < k - j ∧ k - j ≤ y) := by simp only [Fin.val_rev]; omega
  simp only [AntidiagonalTranspose, submatrix_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply, of_apply, Fin.revPerm_apply, this]
  split_ifs <;> simp [one_apply, eq_comm, sub_eq_add_neg]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

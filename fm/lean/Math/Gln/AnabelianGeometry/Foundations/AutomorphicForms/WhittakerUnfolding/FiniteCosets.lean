import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.IwahoriCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Shintani
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.DoubleCosetFunction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
section
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ} {Om : Type} [Field Om] {ψ : AddChar K Om}
def io (h : GL (Fin k) K) : GL (Fin k) K := ⟨(h⁻¹).valᵀ.submatrix Fin.revPerm Fin.revPerm, h.valᵀ.submatrix Fin.revPerm Fin.revPerm,
  by rw [submatrix_mul_equiv, ← transpose_mul, Units.mul_inv]; simp, by rw [submatrix_mul_equiv, ← transpose_mul, Units.inv_mul]; simp⟩
theorem reverseTransposeInverse_apply (h : GL (Fin k) K) (a b : Fin k) : (io h).val a b = (h⁻¹).val b.rev a.rev := rfl
theorem io_inv_val_apply_eq_rev (h : GL (Fin k) K) (a b : Fin k) : (io h)⁻¹.val a b = h.val b.rev a.rev := rfl
theorem reverseTransposeInverse_mul (h h' : GL (Fin k) K) : io (h * h') = io h * io h' := Units.ext (by
  simp only [io, Units.val_mul, submatrix_mul_equiv, _root_.mul_inv_rev, transpose_mul])
theorem reverseTransposeInverse_involutive (h : GL (Fin k) K) : io (io h) = h := Units.ext (by ext a b; rw [reverseTransposeInverse_apply, io_inv_val_apply_eq_rev]; simp)
theorem reverseTransposeInverse_inv (h : GL (Fin k) K) : io h⁻¹ = (io h)⁻¹ := Units.ext rfl
theorem io_pw_eq_pw_ng (a : Fin k → ℤ) : io (Lo.pw π a) = Lo.pw π (ng a) := Units.ext (by
  ext i j; rw [reverseTransposeInverse_apply, pw_inv_eq_pw_neg, uniformizerDiagonal_val₃, uniformizerDiagonal_val₃, diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · simp [h, ng]
  · simp [h, Ne.symm h])
theorem int_io_inv_iff {h : GL (Fin k) K} : Lo.Int O (io h)⁻¹ ↔ Lo.Int O h :=
  ⟨fun e a b => by simpa [io_inv_val_apply_eq_rev, -coe_units_inv] using e b.rev a.rev, fun e _ _ => e _ _⟩
theorem io_mem_Kg_iff {h : GL (Fin k) K} : io h ∈ Lo.IntegralGeneralLinearSubgroup O k ↔ h ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  rw [mem_Kg_iff_integral_and_inv_integral, mem_Kg_iff_integral_and_inv_integral, int_io_inv_iff, ← inv_inv (io h), ← reverseTransposeInverse_inv, int_io_inv_iff, and_comm]
theorem len_io_inv_iff {h : GL (Fin k) K} {n : ℕ} : Lo.Len O π (io h)⁻¹ n ↔ Lo.Len O π h n := by
  have : (io h)⁻¹.val.det = h.val.det := by
    change (h.valᵀ.submatrix Fin.revPerm Fin.revPerm).det = _
    rw [det_submatrix_equiv_self, det_transpose]
  rw [Lo.Len, Lo.Len, int_io_inv_iff, this]
theorem up_io_of_up {n : GL (Fin k) K} (hn : Lo.Up n) : Lo.Up (io n) := fun a b h => by
  rw [reverseTransposeInverse_apply, up_inv hn _ _ (Fin.rev_le_rev.2 h)]; simp [eq_comm]
theorem sd_inv {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) : Lo.sd n⁻¹ = -Lo.sd n := by
  have := sd_mul hn (up_inv hn)
  rw [mul_inv_cancel, sd_one] at this
  linear_combination -this
theorem sd_io_eq_neg {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) : Lo.sd (io n) = -Lo.sd n := by
  rw [← sd_inv hn]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by rw [reverseTransposeInverse_apply, Fin.rev_succ, Fin.rev_castSucc]; rfl
theorem int_mul {h h' : GL (Fin k) K} (a : Lo.Int O h) (b : Lo.Int O h') : Lo.Int O (h * h') := fun i j => by
  rw [Units.val_mul, mul_apply]; exact sum_mem fun c _ => mul_mem (a _ _) (b _ _)
theorem len_K {u u' h : GL (Fin k) K} (hu : u ∈ Lo.IntegralGeneralLinearSubgroup O k) (hu' : u' ∈ Lo.IntegralGeneralLinearSubgroup O k) {n : ℕ} : Lo.Len O π (u * h * u') n ↔ Lo.Len O π h n := by
  have : ∀ {u u' h : GL (Fin k) K}, u ∈ Lo.IntegralGeneralLinearSubgroup O k → u' ∈ Lo.IntegralGeneralLinearSubgroup O k → Lo.Len O π h n → Lo.Len O π (u * h * u') n := fun hu hu' e =>
    ⟨int_mul (int_mul (mem_Kg_iff_integral_and_inv_integral.1 hu).1 e.1) (mem_Kg_iff_integral_and_inv_integral.1 hu').1, by simp only [Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_Kg hu, valuation_det_eq_one_of_mem_Kg hu', e.2, one_mul, mul_one]⟩
  exact ⟨fun e => by simpa [mul_assoc] using this (inv_mem hu) (inv_mem hu') e, this hu hu'⟩
variable (O π) in
def InverseHeckeCosetSum (n : ℕ) (W : GL (Fin k) K → Om) (g : GL (Fin k) K) : Om := ∑ᶠ (c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k) (_ : Lo.Len O π (Quotient.out c)⁻¹ n), W (g * Quotient.out c)
theorem finsum_len_inv_mul_Kg {W : GL (Fin k) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) (g c : GL (Fin k) K) : ∀ h ∈ Lo.IntegralGeneralLinearSubgroup O k,
    (∑ᶠ (_ : Lo.Len O π (c * h)⁻¹ n), W (g * (c * h))) = ∑ᶠ (_ : Lo.Len O π c⁻¹ n), W (g * c) := fun h hh => by
  have := len_K (π := π) (h := c⁻¹) (n := n) (inv_mem hh) (one_mem _)
  rw [mul_one] at this
  rw [_root_.mul_inv_rev, this, ← mul_assoc, rk _ _ hh]
theorem Zm_right_invariant {W : GL (Fin k) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) : Lo.IsRightIntegralInvariant₄ O (InverseHeckeCosetSum O π n W) := fun g u hu => by
  unfold InverseHeckeCosetSum
  refine Eq.trans ?_ (quot_reindex (Lo.IntegralGeneralLinearSubgroup O k) (Equiv.mulLeft u) (fun a b => by simp [mul_assoc]) (fun c => ∑ᶠ (_ : Lo.Len O π c⁻¹ n), W (g * c)) (finsum_len_inv_mul_Kg rk n g))
  refine finsum_congr fun c => ?_
  have := len_K (π := π) (h := c.out⁻¹) (n := n) (one_mem _) (inv_mem hu)
  rw [one_mul] at this
  simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, this, mul_assoc]
theorem Zn_comp_io_eq_Zm {W : GL (Fin k) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) (g) : Lo.Zn O π n (fun h => W (io h)) g = InverseHeckeCosetSum O π n W (io g) := by
  unfold InverseHeckeCosetSum
  refine Eq.trans ?_ (quot_reindex (Lo.IntegralGeneralLinearSubgroup O k) (Function.Involutive.toPerm io reverseTransposeInverse_involutive) (fun a b => by
    change (io a)⁻¹ * io b ∈ _ ↔ _; rw [← reverseTransposeInverse_inv, ← reverseTransposeInverse_mul, io_mem_Kg_iff]) (fun c => ∑ᶠ (_ : Lo.Len O π c⁻¹ n), W (io g * c)) (finsum_len_inv_mul_Kg rk n (io g)))
  refine finsum_congr fun c => ?_
  change _ = ∑ᶠ (_ : Lo.Len O π (io c.out)⁻¹ n), W (io g * io c.out)
  simp only [len_io_inv_iff, reverseTransposeInverse_mul]
theorem Pw_Zm_invariant_and_Pw_Zn_comp_io {W : GL (Fin k) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W) (l : List Om) : ∀ n, Lo.IsRightIntegralInvariant₄ O (OperatorProductCoeff (InverseHeckeCosetSum O π) l n W) ∧
    OperatorProductCoeff (Lo.Zn O π) l n (fun h => W (io h)) = fun h => OperatorProductCoeff (InverseHeckeCosetSum O π) l n W (io h) := by
  induction l with
  | nil => intro n; unfold OperatorProductCoeff; split_ifs; exacts [⟨rk, rfl⟩, ⟨fun _ _ _ => rfl, rfl⟩]
  | cons y l ih =>
    intro n; unfold OperatorProductCoeff
    refine ⟨fun g u hu => ?_, funext fun h => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, Zm_right_invariant (ih _).1 _ g u hu]
    · simp only [Finset.sum_apply, Pi.smul_apply, (ih _).2, Zn_comp_io_eq_Zm (ih _).1]
theorem fr_inv (fr : Lo.Fr O π ψ) : Lo.Fr O π ψ⁻¹ := by
  obtain ⟨a, b, c, d, e, x, hx, f⟩ := fr
  exact ⟨a, b, c, d, fun x hx => by rw [AddChar.inv_apply, e _ (neg_mem hx)], -x, neg_mem hx, by rwa [AddChar.inv_apply, neg_div, neg_neg]⟩
theorem ccP (cc : LocalMatrixFunctionProperty) (fr : Lo.Fr O π ψ) {r : Om} (r0 : r ≠ 0) (hr : r ^ 2 = Nat.card (Lo.κ O)) {w : Multiset Om} (hw : w.card = k + 2) (h0 : 0 ∉ w) {s} (hs : SymmetricFunctionAlgebra.IsSch w s)
    {W : GL (Fin (k + 1)) K → Om} (lw : Lo.IsLeftWhittakerEquivariant ψ W) (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) {L : List Om} (hL : (L : Multiset Om) = w.map (· / r ^ k)) :
    ∑ᶠ (a : Fin (k + 1) → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.snoc a 0) * r ^ dl a * W (Lo.pw π a) = OperatorProductCoeff (Lo.Zn O π) L n W 1 := by
  have e : ((L.map (· * r ^ k) : List Om) : Multiset Om) = w := by
    rw [← Multiset.map_coe, hL, Multiset.map_map]; simp [r0]
  have := cc K O π Om ψ k fr r (L.map (· * r ^ k)) s W n hr (by rw [← hw, ← e]; rfl) (by rw [← e] at h0; exact h0) (e ▸ hs) lw rk
  rw [this, List.map_map]; simp [Function.comp_def, r0]
theorem ccM (cc : LocalMatrixFunctionProperty) (fr : Lo.Fr O π ψ) {r : Om} (r0 : r ≠ 0) (hr : r ^ 2 = Nat.card (Lo.κ O)) {w : Multiset Om} (hw : w.card = k + 2) (h0 : 0 ∉ w) {s} (hs : SymmetricFunctionAlgebra.IsSch w s)
    {W : GL (Fin (k + 1)) K → Om} (lw : Lo.IsLeftWhittakerEquivariant ψ W) (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) {L : List Om} (hL : (L : Multiset Om) = w.map (· / r ^ k)) :
    ∑ᶠ (a : Fin (k + 1) → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.snoc a 0) * r ^ dl a * W (Lo.pw π (ng a)) = OperatorProductCoeff (InverseHeckeCosetSum O π) L n W 1 := by
  have := ccP cc (fr_inv fr) r0 hr hw h0 hs (W := fun h => W (io h))
    (fun n g hn => by simp only [reverseTransposeInverse_mul]; rw [lw _ _ (up_io_of_up hn), sd_io_eq_neg hn, AddChar.inv_apply])
    (fun g u hu => by simp only [reverseTransposeInverse_mul]; exact rk _ _ (io_mem_Kg_iff.2 hu)) n hL
  have e : io (1 : GL (Fin (k + 1)) K) = 1 := by have := reverseTransposeInverse_mul (1 : GL (Fin (k + 1)) K) 1; simpa using this
  simpa only [io_pw_eq_pw_ng, (Pw_Zm_invariant_and_Pw_Zn_comp_io rk L n).2, e] using this
theorem finite_cosets_length_and_inv_length (zm : Lo.ZMu) (fr : Lo.Fr O π ψ) (n : ℕ) : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k | Lo.Len O π c.out n}.Finite ∧
    {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k | Lo.Len O π c.out⁻¹ n}.Finite := by
  have h := (zm K O π Om ψ k fr 0 n 1 fun _ _ _ => rfl).1
  refine ⟨h, (h.image fun c => (io c.out : _ ⧸ Lo.IntegralGeneralLinearSubgroup O k)).subset fun c hc => ?_⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (Lo.IntegralGeneralLinearSubgroup O k) (io c.out)
  refine ⟨io c.out, ?_, ?_⟩
  · have := len_K (π := π) (h := io c.out) (n := n) (one_mem _) u.2
    rw [one_mul] at this
    rw [Set.mem_ofPred_eq, e, this, ← len_io_inv_iff, reverseTransposeInverse_involutive]; exact hc
  · simp only [e, reverseTransposeInverse_mul, reverseTransposeInverse_involutive]
    rw [QuotientGroup.mk_mul_of_mem _ (io_mem_Kg_iff.2 u.2), QuotientGroup.out_eq']
end
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding

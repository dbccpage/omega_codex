import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.MassByDegree
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.SatakeParameters
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
section
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ} {R : Type} [Field R]

def InverseTransposeHom : GL (Fin k) K →* GL (Fin k) K := MonoidHom.mk' (fun h => ⟨(h⁻¹).val.transpose, h.val.transpose,
  by rw [← Matrix.transpose_mul, Units.mul_inv]; simp, by rw [← Matrix.transpose_mul, Units.inv_mul]; simp⟩)
  fun a b => Units.ext (by simp only [Units.val_mul, mul_inv_rev, Matrix.transpose_mul])

theorem inverseTransposeHom_inverseTransposeHom (h : GL (Fin k) K) : InverseTransposeHom (InverseTransposeHom h) = h := Units.ext rfl
theorem int_inverseTransposeHom_iff {h : GL (Fin k) K} : Lo.Int O (InverseTransposeHom h) ↔ Lo.Int O h⁻¹ := ⟨fun e _ _ => e _ _, fun e _ _ => e _ _⟩
theorem inverseTransposeHom_mem_Kg_iff (h : GL (Fin k) K) : InverseTransposeHom h ∈ Lo.IntegralGeneralLinearSubgroup O k ↔ h ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  rw [mem_Kg_iff_integral_and_inv_integral, mem_Kg_iff_integral_and_inv_integral, ← map_inv, int_inverseTransposeHom_iff, int_inverseTransposeHom_iff, inv_inv, and_comm]
theorem len_inverseTransposeHom_inv_iff {h : GL (Fin k) K} {n : ℕ} : Lo.Len O π (InverseTransposeHom h)⁻¹ n ↔ Lo.Len O π h n := by
  have : (InverseTransposeHom h)⁻¹.val.det = h.val.det := Matrix.det_transpose _
  rw [Lo.Len, Lo.Len, this, ← map_inv, int_inverseTransposeHom_iff, inv_inv]
theorem inverseTransposeHom_pw_one_inv : InverseTransposeHom (Lo.pw π 1 : GL (Fin k) K)⁻¹ = Lo.pw π 1 := Units.ext (Matrix.diagonal_transpose _)
theorem inverseTransposeHom_inv_mem_localHeckeDoubleCoset {h : GL (Fin k) K} {n : ℕ} : (InverseTransposeHom h)⁻¹ ∈ LocalHeckeDoubleCoset O π k n ↔ h ∈ LocalHeckeDoubleCoset O π k n := by
  refine and_congr len_inverseTransposeHom_inv_iff ?_
  conv_lhs => rw [inv_inv, ← inverseTransposeHom_pw_one_inv, ← map_mul, int_inverseTransposeHom_iff, mul_inv_rev, inv_inv, ← pw_one_mul_comm]

omit [Field R] in
theorem iv_bot_Kg_of_rk {W : GL (Fin k) K → R} (rk : Lo.IsRightIntegralInvariant₄ O W) : IsBiInvariant₂ ⊥ (Lo.IntegralGeneralLinearSubgroup O k) W := fun g γ hγ h hh => by
  rw [Subgroup.mem_bot.1 hγ, one_mul, rk _ _ hh]

theorem hecke_comp_inverseTransposeHom {W : GL (Fin k) K → R} (rk : Lo.IsRightIntegralInvariant₄ O W) {Y : Set (GL (Fin k) K)} (h0 : ∀ y ∈ Y, ∀ h ∈ Lo.IntegralGeneralLinearSubgroup O k, y * h ∈ Y)
    (e : ∀ h, (InverseTransposeHom h)⁻¹ ∈ Y ↔ h ∈ Y) (x) : hk (Lo.IntegralGeneralLinearSubgroup O k) Y (fun x => W (InverseTransposeHom x)) x = hk (Lo.IntegralGeneralLinearSubgroup O k) Y⁻¹ W (InverseTransposeHom x) := by
  have := hecke_operator_comap InverseTransposeHom _ (inverseTransposeHom_mem_Kg_iff (O := O)) 1 Y Y⁻¹ h0 (fun y => ⟨fun h => ⟨InverseTransposeHom y, (e _).1 h, by
    rw [inverseTransposeHom_inverseTransposeHom, one_mul, inv_mul_cancel]; exact one_mem _⟩, fun ⟨x, hx, h⟩ => by
      have := (e _).2 (h0 _ hx _ ((inverseTransposeHom_mem_Kg_iff _).2 h))
      rwa [map_mul, inverseTransposeHom_inverseTransposeHom, one_mul, mul_inv_cancel_left] at this⟩) W (iv_bot_Kg_of_rk rk) 1 x
  simpa only [one_mul, inv_one, mul_one] using this.symm

variable (zt : LocalZetaHeckeIdentity) {ψ : AddChar K R} (fr : Lo.Fr O π ψ) {W : GL (Fin k) K → R} {A : Multiset R} {r : R} (rk : Lo.IsRightIntegralInvariant₄ O W) (hA : A.card = k)
  (hr : r ^ 2 = Nat.card (Lo.κ O)) (hE : ∀ n g, Lo.Zn O π n W g = r ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC A n * W g)
include zt fr rk hA hr hE

theorem hecke_eigen_mul_central_uniformizer (g) : W (g * Lo.pw π 1) = A.prod * W g := by
  obtain ⟨a, b⟩ := zt K O π R ψ k fr W A r rk hA hr
  rw [← b, a.1 hE, ← esymm_card, hA]; simp

theorem satake_params_unique_of_ne_zero {A' : Multiset R} (hA' : A'.card = k) (hE' : ∀ n g, Lo.Zn O π n W g = r ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC A' n * W g) (h : W 1 ≠ 0) :
    A' = A ∧ 0 ∉ A := by
  have := fr.1
  have := fr.2.2.2.1
  have r0 : r ≠ 0 := by
    rintro rfl
    exact (Nat.card_pos (α := Lo.κ O)).ne' (by simpa using hr.symm)
  refine ⟨multiset_ext_of_esymm (hA'.trans hA.symm) fun j _ => ?_, fun h0 => h ?_⟩
  · have := ((zt K O π R ψ k fr W A' r rk hA' hr).1.1 hE' j 1).symm.trans ((zt K O π R ψ k fr W A r rk hA hr).1.1 hE j 1)
    exact mul_left_cancel₀ (pow_ne_zero _ r0) (mul_right_cancel₀ h this)
  · simpa [Multiset.prod_eq_zero h0] using hecke_eigen_mul_central_uniformizer zt fr rk hA hr hE (Lo.pw π 1)⁻¹

theorem hecke_eigen_comp_inverseTranspose (h0 : 0 ∉ A) (n g) : Lo.Zn O π n (fun x => W (InverseTransposeHom x)) g = r ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC (A.map (·⁻¹)) n * W (InverseTransposeHom g) := by
  refine (zt K O π R ψ k fr (fun x => W (InverseTransposeHom x)) _ r (fun g h hh => ?_) (by simpa using hA) hr).1.2 (fun j g => ?_) n g
  · show W _ = W _
    rw [map_mul, rk _ _ ((inverseTransposeHom_mem_Kg_iff _).2 hh)]
  rcases lt_or_ge k j with hj | hj
  · rw [tj_eq_zero_of_lt fr.2.1 hj, esymm_eq_zero_of_card_lt (by simpa [hA] using hj)]; simp
  have c := hecke_eigen_mul_central_uniformizer zt fr rk hA hr hE (InverseTransposeHom g * (Lo.pw π 1)⁻¹)
  rw [inv_mul_cancel_right] at c
  rw [tj_eq_hk_localHeckeDoubleCoset, hecke_comp_inverseTransposeHom rk (fun y hy h hh => by simpa using mul_mul_mem_localHeckeDoubleCoset hy (one_mem _) hh) (fun _ => inverseTransposeHom_inv_mem_localHeckeDoubleCoset),
    heckeOperator_translate (p := Lo.pw π 1) (Y₀ := (LocalHeckeDoubleCoset O π k j)⁻¹) (Y := LocalHeckeDoubleCoset O π k (k - j)) (fun y hy h hh => by simpa using mul_mul_mem_localHeckeDoubleCoset (Set.mem_inv.1 hy) (inv_mem hh) (one_mem _))
      (fun y => inv_mem_localHeckeDoubleCoset_iff (by omega) y) (iv_bot_Kg_of_rk rk), ← tj_eq_hk_localHeckeDoubleCoset, (zt K O π R ψ k fr W A r rk hA hr).1.1 hE, c,
    Nat.sub_sub_self hj, mul_comm j]
  subst hA
  rw [← esymm_inv A h0 hj]; ring

theorem hecke_eigen_inv_doubleCoset (h0 : 0 ∉ A) (n g) : hk (Lo.IntegralGeneralLinearSubgroup O k) {y | Lo.Len O π y n}⁻¹ W g = r ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC (A.map (·⁻¹)) n * W g :=
  (hecke_comp_inverseTransposeHom rk (Y := {y | Lo.Len O π y n}) (fun y hy h hh => by simpa using (len_K (one_mem _) hh).2 hy) (fun _ => len_inverseTransposeHom_inv_iff) (InverseTransposeHom g)).symm.trans
    (hecke_eigen_comp_inverseTranspose zt fr rk hA hr hE h0 n _)
end
end PadicSections.G.FunctionFieldLanglands.B2

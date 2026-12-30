import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.SchurSum
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Shintani
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.ZetaMoebius
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
open Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

variable (O ψ k) in
private def sp : Submodule Om (GL (Fin (k + 1)) K → Om) where
  carrier := {W | IsLeftWhittakerEquivariant ψ W ∧ IsRightIntegralInvariant₄ O W}
  add_mem' a b := ⟨fun n g u => by simp only [Pi.add_apply, a.1 n g u, b.1 n g u, mul_add],
    fun g h u => by simp only [Pi.add_apply, a.2 g h u, b.2 g h u]⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' c _ a := ⟨fun n g u => by simp only [Pi.smul_apply, a.1 n g u, smul_eq_mul, mul_left_comm],
    fun g h u => by simp only [Pi.smul_apply, a.2 g h u]⟩
private def op {A : GL (Fin (k + 1)) K → Prop} (b : isIntegralBiinvariant O A) (a : {c : GL (Fin (k + 1)) K ⧸ IntegralGeneralLinearSubgroup O (k + 1) | A c.out}.Finite) :
    Module.End Om (sp O ψ k) where
  toFun W := ⟨doubleCosetOperator₃ O A W.1, fun n g u => by simp only [doubleCosetOperator_eq_sum a, Finset.mul_sum, mul_assoc, W.2.1 n _ u], doubleCosetOperator_rightInvariant b W.2.2⟩
  map_add' _ _ := Subtype.ext (funext fun g => by simp [doubleCosetOperator_eq_sum a, Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (funext fun g => by simp [doubleCosetOperator_eq_sum a, Finset.mul_sum])
theorem cC_holds : LocalMatrixFunctionProperty := by
  intro K _ O π Om _ ψ k F r w s W n hr wl w0 hs L R
  have := F.1
  have := Fintype.ofFinite (κ O)
  have := F.2.2.2.1
  have r0 : r ≠ 0 := by
    rintro rfl
    exact (Nat.cast_ne_zero.2 (Nat.card_pos (α := κ O)).ne') (by rw [← hr]; simp : ((Nat.card (κ O) : ℕ) : Om) = 0)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Module.End Om (sp O ψ k), ∀ j W, (T j W).1 = LocalHeckeOperator₄ O π j W.1 :=
    ⟨fun j => op (isIntegralBiinvariant_length_and_integral j) (pieri_fin F j), fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Module.End Om (sp O ψ k), ∀ j W, (Z j W).1 = Zn O π j W.1 :=
    ⟨fun j => op (isIntegralBiinvariant_length j) (finite_cosets_length F j), fun _ _ => rfl⟩
  have zm := fun W : sp O ψ k => fun n g => (zMu_holds K O π Om ψ (k + 1) F W.1 n g W.2.2).2
  have pi := fun W : sp O ψ k => pieri_holds K O π Om ψ k F W.1 W.2.1 W.2.2
  have tc : ∀ i j, T i * T j = T j * T i := fun i j => by
    ext W g; simp only [Module.End.mul_apply, hT, (zm W 0 g).2 i j]
  have t1 : ∀ j, k + 1 < j → T j = 0 := fun j q => by
    ext W g; rw [hT, pieri_sum F j _ W.2.2, Finset.powersetCard_eq_empty.2 (by simpa using q)]; rfl
  have t0 : T 0 = 1 := by
    ext W g
    have e : Zn O π 0 W.1 = W.1 := funext (doubleCosetOperator_eq_self (fun _ => length_zero_iff_mem_integralGeneralLinearSubgroup) W.2.2)
    simpa [e, ← hT] using (zm W 0 g).1
  have hz : ∀ n, ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * (Nat.card (κ O) : Om) ^ j.choose 2) • (T j * Z (n - j)) = if n = 0 then 1 else 0 :=
    fun n => by
      ext W g
      simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply,
        Module.End.mul_apply, hT, hZ, smul_eq_mul, (zm W n g).1]
      split_ifs <;> rfl
  let f : (Fin (k + 1) → ℤ) → sp O ψ k →ₗ[Om] Om := fun a => r ^ dl a • (LinearMap.proj (pw π a) ∘ₗ (sp O ψ k).subtype)
  have fv : ∀ a W, f a W = r ^ dl a * W.1 (pw π a) := fun _ _ => rfl
  have := finsum_schur_snoc_mul_eq (fun j => (r ^ (j * (k + 1 - j)))⁻¹ • T j) (fun i => (r ^ k)⁻¹ ^ i • Z i)
    (fun i j => by rw [smul_mul_smul_comm, smul_mul_smul_comm, tc, mul_comm]) (by simp [t0]) (fun j q => by simp [t1 j q])
    (fun n => ?_) f (fun a d => by ext W; simp [fv, (pi W a).1 d]) (fun a d j => ?_) w s wl w0 hs ⟨W, L, R⟩ n
  · simp only [fv, ← mul_assoc, uniformizerDiagonal_zero, show dl (0 : Fin (k + 1) → ℤ) = 0 by simp [dl], zpow_zero, one_mul] at this
    rw [this]
    refine congrFun ?_ 1
    clear this hs wl w0
    induction w generalizing n with
    | nil => simp only [List.map_nil, OperatorProductCoeff]; split_ifs <;> rfl
    | cons y l ih =>
      simp only [List.map_cons, OperatorProductCoeff, ← ih, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul, hZ, smul_smul, div_eq_mul_inv y, mul_pow]
  · refine Eq.trans ?_ ((congrArg ((r ^ k)⁻¹ ^ n • ·) (hz n)).trans (by split_ifs with q <;> simp [q]))
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j q => ?_
    rcases lt_or_ge (k + 1) j with l | l
    · simp [t1 j l]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 q))
    have e : (r ^ k) ^ j = r ^ (j * (k + 1 - j)) * (r ^ 2) ^ j.choose 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self j), ← mul_add, mul_comm]
      rcases j with _ | j
      · simp
      · congr 2; omega
    rw [smul_mul_smul_comm, smul_smul, smul_smul, Nat.add_sub_cancel_left, pow_add, inv_pow _ j, e, ← hr]
    congr 1
    field_simp
  · ext W
    rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply _ (T j), map_smul, fv, hT, (pi W a).2 d, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [fv, ← Finset.mem_powersetCard_univ.1 hI, ← hr, ← pow_mul, ← mul_assoc, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg,
      ← zpow_add₀ r0, ← zpow_add₀ r0, WhittakerUnfolding.modulus_exponent_add]
    have := WhittakerUnfolding.dl_indicator_add_eq_two_mul_card I
    congr 2; push_cast at *; omega
end PadicSections.G.FunctionFieldLanglands.Cv

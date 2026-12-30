import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Weights.FreePresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Markings

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem exists_family_preserving_traces (e : n ≃ m) {ρ : X.Q →* Matrix n n (PS p σ)} {D} (f : IsIntegralFamily₂ ρ) (s : HasScalarCommutant₃ ρ) (d : IsFamilyDerivation ρ D) : ∃ (ρ' : X.Q →* Matrix m m (PS p σ)) (D' : _), IsIntegralFamily₂ ρ' ∧ HasScalarCommutant₃ ρ' ∧ IsFamilyDerivation ρ' D' ∧
    ∀ q, (D q = 0 → D' q = 0) ∧ (D' q).trace = (D q).trace ∧ (ρ' q).trace = (ρ q).trace ∧ (D' q * ρ' q⁻¹).trace = (D q * ρ q⁻¹).trace := by
  let φ := reindexAlgEquiv (PS p σ) (PS p σ) e
  have t : ∀ A, (φ A).trace = A.trace := fun A => e.symm.sum_comp fun i => A i i
  refine ⟨φ.toMonoidHom.comp ρ, φ ∘ D, fun k l I => ⟨(f _ _ I).1, fun q => ⟨((f _ _ I).2 q).1, ?_⟩⟩, fun Z h => ?_, ⟨fun k l I => d.1 _ _ I, fun x y => ?_⟩,
    fun q => ⟨fun h => (congrArg φ h).trans (map_zero _), t _, t _, (congrArg _ (map_mul φ _ _).symm).trans (t _)⟩⟩
  · rw [show (φ.toMonoidHom.comp ρ) q - 1 = φ (ρ q - 1) by rw [map_sub, map_one]; rfl]
    exact ((f _ _ I).2 q).2
  · obtain ⟨Z, rfl⟩ := φ.surjective Z
    obtain ⟨c, rfl⟩ := s Z fun q => φ.injective (by rw [map_mul, map_mul]; exact h q)
    exact ⟨c, φ.commutes c⟩
  · show φ _ = φ _ * φ _ + φ _ * φ _
    rw [d.2, map_add, map_mul, map_mul]; rfl
theorem exists_block_triangular_extension_family [Finite σ] [Nonempty n] (M : OnePunctureMarking X) {si : X.Q →* Matrix n n (PS p σ)} {E} (f : IsIntegralFamily₂ si) (sc : HasScalarCommutant₃ si) (d : IsFamilyDerivation si E) (x0 : E M.x = 0) (b0 : (1 - si (M.z (.inr 0))).det ≠ 0) :
    ∃ (ρ : X.Q →* Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (PS p σ)) (D : _) (s : PS p σ), s ≠ 0 ∧ IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ IsFamilyDerivation ρ D ∧ D M.x = 0 ∧
      ∀ q, ρ q = fromBlocks (si q) (ρ q).toBlocks₁₂ 0 1 ∧ D q = fromBlocks (s • E q) (D q).toBlocks₁₂ 0 0 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have := NoZeroDivisors.to_isDomain (PS p σ)
  have o1 : ∀ (c : ℂ_[p]) I, ‖c‖ ≤ 1 → ‖(MvPowerSeries.C c : PS p σ) I‖ ≤ 1 := fun c I h => by
    show ‖MvPowerSeries.coeff I (MvPowerSeries.C c : PS p σ)‖ ≤ 1
    rw [MvPowerSeries.coeff_C]; split_ifs <;> simp [h]
  have xe : M.x * (M.z (.inr 0) * M.z (.inl 0)) = M.z (.inl 0) * M.z (.inr 0) := by simp [OnePunctureMarking.x, M.lop.1, rel]
  obtain ⟨v, hv⟩ : ∃ v : Matrix n (Fin 1) (PS p σ), ∀ k l, v k l = .C p := ⟨of fun _ _ => _, fun _ _ => rfl⟩
  obtain ⟨ρ, ⟨fρ, r⟩, -⟩ := unipotent_rp_holds.1 p X σ _ (fun i => fromBlocks (si (X.z i)) (if i = M.e (.inl 0) then v else 0) 0 1) fun i k l I => by
    rw [← fromBlocks_one]
    rcases k with k | k <;> rcases l with l | l
    · exact (f k l I).2 _
    · split_ifs
      · show ‖v k l I‖ ≤ 1 ∧ ‖MvPowerSeries.constantCoeff (v k l - 0)‖ < 1
        exact ⟨hv k l ▸ o1 _ I p1.le, by simpa [hv] using p1⟩
      · exact ⟨norm_zero.trans_le zero_le_one, (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt zero_lt_one)⟩
    · exact ⟨norm_zero.trans_le zero_le_one, (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt zero_lt_one)⟩
    · exact ⟨by simpa [Subsingleton.elim k l] using o1 1 I (by simp), (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt zero_lt_one)⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 - si M.x * si (M.z (.inr 0)) := ⟨_, rfl⟩
  obtain ⟨D, ⟨dD, t⟩, -⟩ := (unipotent_rp_holds.2 p X σ _ ρ fρ).2.2.2.2.1 fun i => fromBlocks (A.det • E (X.z i)) (if i = M.e (.inl 0) then adjugate A * (si M.x * E (M.z (.inr 0)) * v) else 0) 0 0
  replace r := congrFun r
  replace t := congrFun t
  have cD : Continuous D := continuous_pi fun k => continuous_pi fun l => continuous_pi (dD.1 k l)
  have cE : Continuous E := continuous_pi fun k => continuous_pi fun l => continuous_pi (d.1 k l)
  have sh : ∀ q, ρ q = fromBlocks (si q) (ρ q).toBlocks₁₂ 0 1 ∧ D q = fromBlocks (A.det • E q) (D q).toBlocks₁₂ 0 0 := mem_closed_submonoid_of_generators₂ X.pro X.fr
    ⟨⟨{q | ρ q = fromBlocks (si q) (ρ q).toBlocks₁₂ 0 1 ∧ D q = fromBlocks (A.det • E q) (D q).toBlocks₁₂ 0 0}, fun {x y} u w => by
      rw [Set.mem_ofPred_eq, map_mul, map_mul, dD.2, d.2, u.1, u.2, w.1, w.2]
      simp [fromBlocks_multiply, fromBlocks_add]⟩, by
      rw [Set.mem_ofPred_eq, map_one, map_one, show D 1 = 0 by simpa using dD.2 1 1, show E 1 = 0 by simpa using d.2 1 1, ← fromBlocks_one, ← fromBlocks_zero]
      simp [-fromBlocks_one, -fromBlocks_zero]⟩
    ((isClosed_eq (continuous_of_isIntegralFamily fρ) ((continuous_of_isIntegralFamily f).matrix_fromBlocks ((continuous_of_isIntegralFamily fρ).matrix_submatrix _ _) continuous_const continuous_const)).inter
      (isClosed_eq cD ((cE.const_smul A.det).matrix_fromBlocks (cD.matrix_submatrix _ _) continuous_const continuous_const))) fun i =>
      ⟨(r i).trans (by rw [show ρ _ = _ from r i]; rfl), (t i).trans (by rw [show D _ = _ from t i]; rfl)⟩
  have ra : ρ (M.z (.inl 0)) = fromBlocks (si (M.z (.inl 0))) v 0 1 := (r _).trans (by simp)
  have rb : ρ (M.z (.inr 0)) = fromBlocks (si (M.z (.inr 0))) 0 0 1 := (r _).trans (by simp)
  have ta : D (M.z (.inl 0)) = fromBlocks (A.det • E (M.z (.inl 0))) (adjugate A * (si M.x * E (M.z (.inr 0)) * v)) 0 0 := (t _).trans (by simp)
  have tb : D (M.z (.inr 0)) = fromBlocks (A.det • E (M.z (.inr 0))) 0 0 0 := (t _).trans (by simp)
  generalize M.z (.inl 0) = a, M.z (.inr 0) = b at *
  refine ⟨ρ, D, A.det, fun z => b0 ?_, fρ, fun Z h => ?_, dD, ?_, sh⟩
  · rw [show 1 - si b = si a⁻¹ * A * si a by
      rw [hA, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_assoc, mul_assoc, xe]; simp, det_mul, det_mul, z, mul_zero, zero_mul]
  · rw [← fromBlocks_toBlocks Z] at h ⊢
    generalize Z.toBlocks₁₁ = Y, Z.toBlocks₁₂ = u, Z.toBlocks₂₁ = w, Z.toBlocks₂₂ = c at h
    have hb := h b
    have ha := h a
    simp only [ra, rb, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at ha hb
    obtain rfl : u = 0 := (smul_eq_zero.1 (show (1 - si b).det • u = 0 by
      rw [← Matrix.one_mul u, ← Matrix.smul_mul, ← adjugate_mul, Matrix.mul_assoc, Matrix.sub_mul, ← hb.2.1]; simp)).resolve_left b0
    obtain rfl : w = 0 := (smul_eq_zero.1 (show (1 - si b).det • w = 0 by
      rw [← Matrix.mul_one w, ← Matrix.mul_smul, ← mul_adjugate, ← Matrix.mul_assoc, Matrix.mul_sub, hb.2.2.1]; simp)).resolve_left b0
    obtain ⟨s, rfl⟩ := sc Y fun q => by
      have := h q
      rw [(sh q).1] at this
      simpa [fromBlocks_multiply] using congrArg toBlocks₁₁ this
    have e : c 0 0 = s := by
      have := congrFun₂ ha.2.1 (Classical.arbitrary n) 0
      simp only [Matrix.mul_zero, add_zero, zero_add, scalar_apply, diagonal_mul, mul_apply (M := v), hv, Fin.sum_univ_one] at this
      exact (mul_left_cancel₀ (fun z => p0 (by simpa using congrArg MvPowerSeries.constantCoeff z)) ((mul_comm _ _).trans this)).symm
    refine ⟨s, ?_⟩
    ext1 (k | k) (l | l)
    exacts [by simp [diagonal_apply], by simp, by simp, by simp [Subsingleton.elim k 0, Subsingleton.elim l 0, e]]
  · have := dD.2 M.x (b * a)
    rw [xe, dD.2, dD.2, map_mul, ra, rb, ta, tb, (sh M.x).1, (sh M.x).2, x0] at this
    have := congrArg toBlocks₁₂ this
    have e : A * (adjugate A * (si M.x * E b * v)) = A.det • (si M.x * E b * v) := by rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    generalize adjugate A * (si M.x * E b * v) = W, A.det = s at this e sh
    rw [hA, Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at e
    simp only [fromBlocks_multiply, fromBlocks_add, toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, smul_zero, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc] at this
    rw [(sh M.x).2, x0, smul_zero, right_eq_add.1 (e.symm.trans this), fromBlocks_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

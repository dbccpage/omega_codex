import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.TorusOrthogonality
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory

variable {n : ℕ}

lemma cont_ev (u : Lr n) : Continuous fun θ : Fin n → ℝ => ev θ u := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | single μ c =>
    simp only [ev_single]
    fun_prop

lemma integrableOn_box {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) : IntegrableOn f (box n) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

lemma int_pair (u v : Lr n) : IntegrableOn (fun θ => ev θ u * (starRingEnd ℂ) (ev θ v)) (box n) :=
  integrableOn_box ((cont_ev u).mul (Complex.continuous_conj.comp (cont_ev v)))

lemma torusPairing_add_left (u u' v : Lr n) : TorusPairing (u + u') v = TorusPairing u v + TorusPairing u' v := by
  simp only [TorusPairing, map_add, add_mul]; exact integral_add (int_pair u v) (int_pair u' v)

lemma torusPairing_add_right (u v v' : Lr n) : TorusPairing u (v + v') = TorusPairing u v + TorusPairing u v' := by
  simp only [TorusPairing, map_add, mul_add]; exact integral_add (int_pair u v) (int_pair u v')

lemma torusPairing_smul_left (c : ℂ) (u v : Lr n) : TorusPairing (c • u) v = c * TorusPairing u v := by
  simp only [TorusPairing, map_smul, smul_eq_mul, mul_assoc]; exact integral_const_mul c _

lemma torusPairing_smul_right (c : ℂ) (u v : Lr n) : TorusPairing u (c • v) = (starRingEnd ℂ) c * TorusPairing u v := by
  simp only [TorusPairing, map_smul, smul_eq_mul, map_mul]
  rw [← integral_const_mul]; congr 1; funext θ; ring

lemma torusPairing_zero_left (v : Lr n) : TorusPairing 0 v = 0 := by simp [TorusPairing]
lemma torusPairing_zero_right (u : Lr n) : TorusPairing u 0 = 0 := by simp [TorusPairing]

lemma single_eq_smul_mon (μ : Fin n → ℤ) (c : ℂ) : (single μ c : Lr n) = c • mon μ := by
  rw [mon, smul_single', mul_one]

lemma D_zero : D (0 : Lr n) = 0 := by simp [D]

lemma D_single (μ : Fin n → ℤ) (c : ℂ) :
    D (single μ c : Lr n) = ((∑ k, ((μ k : ℤ) : ℂ) ^ 2)) • single μ c := by
  rw [single_eq_smul_mon, D_smul, D_mon, smul_comm]

lemma conj_sq_sum (μ : Fin n → ℤ) : (starRingEnd ℂ) (∑ k, ((μ k : ℤ) : ℂ) ^ 2) = ∑ k, ((μ k : ℤ) : ℂ) ^ 2 := by
  simp [map_sum]

theorem torusPairing_D_symm (u v : Lr n) : TorusPairing (D u) v = TorusPairing u (D v) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => rw [D_zero, torusPairing_zero_left, torusPairing_zero_left]
  | add a b ha hb => rw [D_add, torusPairing_add_left, torusPairing_add_left, ha, hb]
  | single μ c =>
    induction v using AddMonoidAlgebra.induction_linear with
    | zero => rw [D_zero, torusPairing_zero_right, torusPairing_zero_right]
    | add a b ha hb => rw [D_add, torusPairing_add_right, torusPairing_add_right, ha, hb]
    | single ν d =>
      rw [D_single, D_single, torusPairing_smul_left, torusPairing_smul_right, conj_sq_sum, single_eq_smul_mon μ,
        single_eq_smul_mon ν, torusPairing_smul_left, torusPairing_smul_right, torusPairing_mon_mon]
      split_ifs with h
      · subst h; ring
      · ring

end ArtinGaloisProofs.SymplecticWeylMoments

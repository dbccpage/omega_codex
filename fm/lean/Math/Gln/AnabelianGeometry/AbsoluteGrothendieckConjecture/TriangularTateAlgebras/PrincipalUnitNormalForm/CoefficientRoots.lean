import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.BinomialNorms

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type}

theorem a_coeff_le (f : TA K σ) (I : σ →₀ ℕ) : ‖coeff I f.val‖ ≤ ‖f‖ := by
  rw [tateAlgebra_norm_eq_gaussNorm]; exact norm_coeff_le_gaussNorm f.restricted I

theorem a_norm_le (f : TA K σ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ I, ‖coeff I f.val‖ ≤ b) : ‖f‖ ≤ b := by
  rw [tateAlgebra_norm_eq_gaussNorm]; exact gaussNorm_le_of_norm_coeff_le hb h

theorem a_attained (f : TA K σ) : ∃ I, ‖coeff I f.val‖ = ‖f‖ := by
  rw [tateAlgebra_norm_eq_gaussNorm]; exact gaussNorm_attained f.restricted

theorem a_val_pow (f : TA K σ) (n : ℕ) : (f ^ n).val = f.val ^ n := map_pow polyradiusTateAlgebra₂.valHom f n

theorem a_val_smul (c : K) (f : TA K σ) : (c • f).val = C c * f.val := by
  rw [Algebra.smul_def, polyradiusTateAlgebra₂.algebraMap_eq, polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_C]

theorem a_val_sum {ι : Type*} (s : Finset ι) (f : ι → TA K σ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum polyradiusTateAlgebra₂.valHom f s

theorem a_smul_inj {p : ℕ} (hp : p ≠ 0) {I I' : σ →₀ ℕ} (h : p • I = p • I') : I = I' := by
  ext i
  have := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) this

theorem a_fin (f : MvPowerSeries σ K) (hf : IsInUnitTateAlgebra f) {ep : ℝ} (hep : 0 < ep) :
    {I : σ →₀ ℕ | ep < ‖coeff I f‖}.Finite := by
  have h := Filter.eventually_cofinite.mp (((isInUnitTateAlgebra_iff_tendsto f).mp hf).eventually_lt_const hep)
  refine h.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  exact not_lt.mpr hI.le

variable (p : ℕ) [Fact p.Prime] {g : ℕ}

open Classical in
def largeCoeffExponents (w : TA K (Fin g)) (ep : ℝ) : Finset (Fin g →₀ ℕ) :=
  if h : {I : Fin g →₀ ℕ | ep < ‖coeff (p • I) w.val‖}.Finite then h.toFinset else ∅

theorem a_mem_J (w : TA K (Fin g)) {ep : ℝ} (hep : 0 < ep) (I : Fin g →₀ ℕ) :
    I ∈ largeCoeffExponents p w ep ↔ ep < ‖coeff (p • I) w.val‖ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hfin : {I : Fin g →₀ ℕ | ep < ‖coeff (p • I) w.val‖}.Finite :=
    Set.Finite.preimage (f := fun I : Fin g →₀ ℕ => p • I)
      (fun _ _ _ _ h => a_smul_inj hp0 h) (a_fin w.val w.restricted hep)
  unfold largeCoeffExponents
  rw [dif_pos hfin, Set.Finite.mem_toFinset]
  rfl

variable [IsAlgClosed K]

def chosenPthRoot (x : K) : K := Classical.choose (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos)

theorem chosenPthRoot_pow (x : K) : chosenPthRoot p x ^ p = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos)

def coeffPthRoot (w : TA K (Fin g)) (I : Fin g →₀ ℕ) : K := chosenPthRoot p (coeff (p • I) w.val)

theorem coeffPthRoot_pow (w : TA K (Fin g)) (I : Fin g →₀ ℕ) : coeffPthRoot p w I ^ p = coeff (p • I) w.val :=
  chosenPthRoot_pow p _

def a_m (w : TA K (Fin g)) (I : Fin g →₀ ℕ) : TA K (Fin g) :=
  polyradiusTateAlgebra₂.mk (monomial I (coeffPthRoot p w I)) (isInUnitTateAlgebra_monomial I _)

theorem a_m_val (w : TA K (Fin g)) (I : Fin g →₀ ℕ) :
    (a_m p w I).val = monomial I (coeffPthRoot p w I) := rfl

def a_b (w : TA K (Fin g)) (ep : ℝ) : TA K (Fin g) := ∑ I ∈ largeCoeffExponents p w ep, a_m p w I

theorem a_coeff_b (w : TA K (Fin g)) (ep : ℝ) (I : Fin g →₀ ℕ) :
    coeff I (a_b p w ep).val = if I ∈ largeCoeffExponents p w ep then coeffPthRoot p w I else 0 := by
  unfold a_b
  rw [a_val_sum, map_sum]
  simp only [a_m_val, coeff_monomial]
  exact Finset.sum_ite_eq _ _ _

theorem a_norm_m_le (w : TA K (Fin g)) (I : Fin g →₀ ℕ) : ‖a_m p w I‖ ≤ ‖coeffPthRoot p w I‖ := by
  refine a_norm_le _ (norm_nonneg _) fun I' => ?_
  simp only [a_m_val, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem a_m_le_b (w : TA K (Fin g)) (ep : ℝ) {I : Fin g →₀ ℕ} (hI : I ∈ largeCoeffExponents p w ep) :
    ‖a_m p w I‖ ≤ ‖a_b p w ep‖ := by
  refine (a_norm_m_le p w I).trans ?_
  have := a_coeff_le (a_b p w ep) I
  rwa [a_coeff_b, if_pos hI] at this

theorem a_b_pow_le (w : TA K (Fin g)) (ep : ℝ) : ‖a_b p w ep‖ ^ p ≤ ‖w‖ := by
  obtain ⟨I, hI⟩ := a_attained (a_b p w ep)
  rw [← hI, a_coeff_b]
  split_ifs
  · rw [← norm_pow, coeffPthRoot_pow]; exact a_coeff_le w _
  · rw [norm_zero, zero_pow (Fact.out : p.Prime).ne_zero]; exact norm_nonneg _

theorem a_b_const (w : TA K (Fin g)) {ep : ℝ} (hep : 0 < ep) (hw : constantCoeff w.val = 0) :
    constantCoeff (a_b p w ep).val = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, a_coeff_b, if_neg]
  rw [a_mem_J p w hep, smul_zero, coeff_zero_eq_constantCoeff_apply, hw, norm_zero]
  exact not_lt.mpr hep.le

theorem a_m_pow_val (w : TA K (Fin g)) (I : Fin g →₀ ℕ) :
    ((a_m p w I) ^ p).val = monomial (p • I) (coeff (p • I) w.val) := by
  rw [a_val_pow, a_m_val, monomial_pow, coeffPthRoot_pow]

def largePDivisiblePart (w : TA K (Fin g)) (ep : ℝ) : TA K (Fin g) := ∑ I ∈ largeCoeffExponents p w ep, (a_m p w I) ^ p

theorem coeff_smul_largePDivisiblePart (w : TA K (Fin g)) (ep : ℝ) (L : Fin g →₀ ℕ) :
    coeff (p • L) (largePDivisiblePart p w ep).val = if L ∈ largeCoeffExponents p w ep then coeff (p • L) w.val else 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  unfold largePDivisiblePart
  rw [a_val_sum, map_sum]
  simp only [a_m_pow_val, coeff_monomial]
  have e : ∀ I : Fin g →₀ ℕ, (p • L = p • I) ↔ (L = I) :=
    fun I => ⟨a_smul_inj hp0, fun h => h ▸ rfl⟩
  simp only [e]
  rw [Finset.sum_ite_eq]

theorem coeff_largePDivisiblePart_eq_zero (w : TA K (Fin g)) (ep : ℝ) {I' : Fin g →₀ ℕ}
    (hI : ∀ L : Fin g →₀ ℕ, I' ≠ p • L) : coeff I' (largePDivisiblePart p w ep).val = 0 := by
  unfold largePDivisiblePart
  rw [a_val_sum, map_sum]
  simp only [a_m_pow_val, coeff_monomial]
  exact Finset.sum_eq_zero fun I _ => if_neg (hI I)

end

end AbsoluteGrothendieck.UltrametricPolydiscs

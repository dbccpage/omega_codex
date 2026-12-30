import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.EmbeddingCount
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding

theorem mem_Ol' {l : ℕ} [Fact l.Prime] {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem placeOf_comp_complexConj {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] [IsCMField E] (τ : E →+* Ql p) :
    DefiniteUnitaryGroup.placeOfEmbedding₄ (τ.comp (IsCMField.complexConj E).toRingEquiv.toRingHom) = conjPlace E (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) := by
  apply HeightOneSpectrum.ext
  ext a
  show a ∈ DefiniteUnitaryGroup.nI _ ↔ _
  rw [DefiniteUnitaryGroup.mem_embeddingIdeal_iff]
  unfold conjPlace
  show _ ↔ (IsCMField.ringOfIntegersComplexConj E) a ∈ DefiniteUnitaryGroup.nI τ
  rw [DefiniteUnitaryGroup.mem_embeddingIdeal_iff]
  rfl

section invT
variable {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
def invTransposeHom₂ : GL n R →* GL n R where
  toFun g := ⟨(g⁻¹ : GL n R).val.transpose, g.val.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by ext : 1; simp
  map_mul' g h := by ext : 1; simp [Matrix.transpose_mul]

theorem invTransposeHom_val (g : GL n R) : (invTransposeHom₂ g).val = (g⁻¹ : GL n R).val.transpose := rfl
theorem invTransposeHom_inv_val (g : GL n R) : ((invTransposeHom₂ g)⁻¹ : GL n R).val = g.val.transpose := rfl

theorem map_invTransposeHom {S : Type} [CommRing S] (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (invTransposeHom₂ g) = invTransposeHom₂ (Matrix.GeneralLinearGroup.map f g) := by
  ext i j
  rw [invTransposeHom_val, ← map_inv]
  rfl
end invT

theorem mul_entry_le {ι : Type} [Fintype ι] {K : Type} [NormedField K] [IsUltrametricDist K]
    {A B : Matrix ι ι K} {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖B i j‖ ≤ b) (i j : ι) : ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha0 hb0) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ha0

theorem zpow_sum'' {I : Type} [Fintype I] {x : ℝ} (h : x ≠ 0) (a : I → ℤ) : ∏ i, x ^ a i = x ^ ∑ i, a i := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ h]

theorem norm_ext_unif {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    (h1 : (p : 𝓞 E) ∈ w.asIdeal) (h2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2) (ext : w.adicCompletion E →+* Ql p)
    (hext : ∀ x, Valued.v x ≤ 1 ↔ ‖ext x‖ ≤ 1) : ‖ext (SymplecticTransfer.unif w).val‖ = (p : ℝ)⁻¹ := by
  have hu : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1) :=
    (GT.Loc.unif_iff' _).1 ((GT.Loc.unif_iff _).2 (SymplecticTransfer.norm_unif w))
  have hpv : Valued.v (p : w.adicCompletion E) = WithZero.exp (-1) := by
    have h : Valued.v (algebraMap E (w.adicCompletion E) (p : E)) = WithZero.exp (-1) := by
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (p : E)
      rw [val_p w h1 h2] at this
      exact this
    rwa [map_natCast] at h
  have P0 : (p : w.adicCompletion E) ≠ 0 := fun h => by
    have h' := hpv
    rw [h, map_zero] at h'
    exact WithZero.exp_ne_zero h'.symm
  set u := (SymplecticTransfer.unif w).val * (p : w.adicCompletion E)⁻¹ with hudef
  have hv1 : Valued.v u = 1 := by rw [hudef, map_mul, map_inv₀, hu, hpv, mul_inv_cancel₀ (by simp)]
  have hv2 : Valued.v u⁻¹ = 1 := by rw [map_inv₀, hv1, inv_one]
  have n1 := (hext u).1 hv1.le
  have n2 := (hext u⁻¹).1 hv2.le
  have u0 : ext u ≠ 0 := (map_ne_zero ext).2 fun h => by rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have nu : ‖ext u‖ = 1 := by
    rw [map_inv₀, norm_inv] at n2
    exact le_antisymm n1 ((inv_le_one₀ (norm_pos_iff.2 u0)).1 n2)
  have e : (SymplecticTransfer.unif w).val = (p : w.adicCompletion E) * u := by
    rw [hudef, mul_comm, mul_assoc, inv_mul_cancel₀ P0, mul_one]
  rw [e, map_mul, norm_mul, nu, mul_one, map_natCast, ← map_natCast (algebraMap ℚ_[p] (Ql p)),
    PadicAlgCl.norm_extends, Padic.norm_p]

theorem sum_two (b k : ℕ) : 2 * ∑ r ∈ Finset.range k, ((b : ℤ) - r) = k * (2 * b + 1 - k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_a (κ b k : ℕ) (hκ : 0 < κ) (hk : k ≤ 2 * b + 1) :
    ∑ r : Fin (2 * b + 1), (if (r : ℕ) < k then (1 : ℤ) else 0) * (((κ : ℤ) - 1) * ((b : ℤ) - (r : ℕ))) =
      (((κ - 1) * k * (2 * b + 1 - k) / 2 : ℕ) : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (if r < k then (1 : ℤ) else 0) * (((κ : ℤ) - 1) * ((b : ℤ) - r)))]
  have e1 : ∑ r ∈ Finset.range (2 * b + 1), (if r < k then (1 : ℤ) else 0) * (((κ : ℤ) - 1) * ((b : ℤ) - r)) =
      ((κ : ℤ) - 1) * ∑ r ∈ Finset.range k, ((b : ℤ) - r) := by
    rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hk]
    rw [Finset.sum_eq_zero (s := Finset.Ico k (2 * b + 1)) fun r hr => by
      rw [if_neg (by simp at hr; omega), zero_mul], add_zero]
    exact Finset.sum_congr rfl fun r hr => by rw [if_pos (by simpa using hr), one_mul]
  rw [e1]
  have hZ : (((κ - 1) * k * (2 * b + 1 - k) : ℕ) : ℤ) = 2 * (((κ : ℤ) - 1) * ∑ r ∈ Finset.range k, ((b : ℤ) - r)) := by
    rw [mul_left_comm, sum_two]; push_cast [Nat.one_le_iff_ne_zero.2 hκ.ne', hk]; ring
  rw [Int.natCast_div, hZ]
  simp

end ArtinGaloisProofs.CoefficientPlaceEmbedding

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.EigensectionDescent

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {La : Matrix (Fin m) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

def subfieldCoeffSeries₂ (K : Subfield CC) : Subring (PowerSeries CC) where
  carrier := {f | ∀ n, PowerSeries.coeff n f ∈ K}
  mul_mem' := fun {a b} ha hb n => by
    rw [PowerSeries.coeff_mul]; exact sum_mem fun i _ => mul_mem (ha _) (hb _)
  one_mem' := fun n => by rw [PowerSeries.coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  add_mem' := fun {a b} ha hb n => by rw [map_add]; exact add_mem (ha _) (hb _)
  zero_mem' := fun n => by rw [map_zero]; exact zero_mem _
  neg_mem' := fun {a} ha n => by rw [map_neg]; exact neg_mem (ha _)

theorem X_mem_subfieldCoeffSeries₂ (K : Subfield CC) : s ∈ subfieldCoeffSeries₂ K := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]
theorem derivative_mem_subfieldCoeffSeries (K : Subfield CC) {f : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries₂ K) : ∂ f ∈ subfieldCoeffSeries₂ K := fun n => by
  rw [PowerSeries.coeff_derivative]; exact mul_mem (hf _) (add_mem (natCast_mem _ _) (one_mem _))

def isSubfieldDerivation₃ (K : Subfield CC) (D : CC → CC) : Prop :=
  (∀ a ∈ K, ∀ b ∈ K, D (a + b) = D a + D b) ∧ ∀ a ∈ K, ∀ b ∈ K, D (a * b) = a * D b + b * D a

variable {K : Subfield CC} {D : CC → CC}
theorem isSubfieldDerivation_map_zero₂ (hD : isSubfieldDerivation₃ K D) : D 0 = 0 := by
  have := hD.1 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem isSubfieldDerivation_map_one₂ (hD : isSubfieldDerivation₃ K D) : D 1 = 0 := by
  have := hD.2 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, one_mul] at this
  exact left_eq_add.1 this
theorem isSubfieldDerivation_map_natCast (hD : isSubfieldDerivation₃ K D) (n : ℕ) : D n = 0 := by
  induction n with
  | zero => simpa using isSubfieldDerivation_map_zero₂ hD
  | succ n ih => rw [Nat.cast_succ, hD.1 _ (natCast_mem _ _) _ (one_mem _), ih, isSubfieldDerivation_map_one₂ hD, add_zero]
theorem coeffDerivation_add_of_mem (hD : isSubfieldDerivation₃ K D) : ∀ a ∈ subfieldCoeffSeries₂ K, ∀ b ∈ subfieldCoeffSeries₂ K, CoefficientwiseDerivation₂ D (a + b) = CoefficientwiseDerivation₂ D a + CoefficientwiseDerivation₂ D b := by
  intro a ha b hb
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_add, hD.1 _ (ha n) _ (hb n)]
theorem coeffDerivation_mul_of_mem (hD : isSubfieldDerivation₃ K D) : ∀ a ∈ subfieldCoeffSeries₂ K, ∀ b ∈ subfieldCoeffSeries₂ K, CoefficientwiseDerivation₂ D (a * b) = a * CoefficientwiseDerivation₂ D b + b * CoefficientwiseDerivation₂ D a := by
  intro a ha b hb
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_add, mul_comm b, PowerSeries.coeff_mul]
  rw [derivation_finset_sum₂ K.toSubring D (isSubfieldDerivation_map_zero₂ hD) hD.1 _ (fun i => mul_mem (ha _) (hb _)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hD.2 _ (ha _) _ (hb _), mul_comm (PowerSeries.coeff _ b)]
theorem coeffDerivation_zero (hD : isSubfieldDerivation₃ K D) : CoefficientwiseDerivation₂ D 0 = 0 := by ext n; simp [CoefficientwiseDerivation₂, isSubfieldDerivation_map_zero₂ hD]
theorem coeffDerivation_one (hD : isSubfieldDerivation₃ K D) : CoefficientwiseDerivation₂ D 1 = 0 := by
  ext n; simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs; exacts [isSubfieldDerivation_map_one₂ hD, isSubfieldDerivation_map_zero₂ hD]
theorem coeffDerivation_variable (hD : isSubfieldDerivation₃ K D) : CoefficientwiseDerivation₂ D s = 0 := by
  ext n; simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs; exacts [isSubfieldDerivation_map_one₂ hD, isSubfieldDerivation_map_zero₂ hD]
theorem coeffDerivation_neg_one (hD : isSubfieldDerivation₃ K D) : CoefficientwiseDerivation₂ D (-1) = 0 := by
  have := coeffDerivation_add_of_mem hD 1 (one_mem _) (-1) (neg_mem (one_mem _))
  rw [add_neg_cancel, coeffDerivation_zero hD, coeffDerivation_one hD, zero_add] at this
  exact this.symm
theorem coeffDerivation_derivative_comm (hD : isSubfieldDerivation₃ K D) {f : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries₂ K) : CoefficientwiseDerivation₂ D (∂ f) = ∂ (CoefficientwiseDerivation₂ D f) := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_derivative]
  rw [← Nat.cast_succ, hD.2 _ (hf _) _ (natCast_mem _ _), isSubfieldDerivation_map_natCast hD, mul_zero, zero_add, mul_comm]

theorem subspace_mulVec_injective (hS : Sub p β T E La g Γ) {a b : Fin m → PowerSeries CC} (hab : E.mulVec a = E.mulVec b) : a = b := by
  have := congrArg La.mulVec hab
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS.2.2.2.2.2.1, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.one_mulVec] at this
  exact smul_right_injective _ hS.1 this

theorem eigensection_coordinates_equation (hS : Sub p β T E La g Γ) {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSubspace p β T E La g x w)
    (f : Fin m → PowerSeries CC) (hf : La.mulVec w = es x • f) :
    (g * s) • (fun j => ∂ (f j)) + s • Γ.mulVec f = (s * ∂ g) • f + g • f := by
  have h1 := smul_Th_mulVec_eq hS (La.mulVec w)
  have h2 : ThetaConnection T w = (1 + PowerSeries.C x * s) • w := funext fun i => hw.1.2 i
  rw [← hw.2, Th_smul_leibniz, h2, smul_add, smul_comm g _ w, smul_comm g _ w, smul_comm g _ (g • w), hw.2,
    ← Matrix.mulVec_smul E, ← Matrix.mulVec_smul E, ← Matrix.mulVec_smul E, ← Matrix.mulVec_add, hf] at h1
  have h3 := subspace_mulVec_injective hS h1
  funext i
  have h4 := congrFun h3 i
  apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one (expSeries_neg_mul_expSeries x))
  simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_expSeries_eq] at h4 ⊢
  linear_combination -h4

theorem exists_derived_eigensection (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : Sub p β T E La g Γ) (hD : isSubfieldDerivation₃ K D)
    (hΓ : ∀ i j, Γ i j ∈ subfieldCoeffSeries₂ K) (hg : g ∈ subfieldCoeffSeries₂ K) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEigensectionInSubspace p β T E La g x w) (f : Fin m → PowerSeries CC) (hf : La.mulVec w = es x • f) (hfS : ∀ i, f i ∈ subfieldCoeffSeries₂ K)
    (C : Matrix (Fin m) (Fin m) (PowerSeries CC))
    (hc : g • Γ.map (CoefficientwiseDerivation₂ D) - CoefficientwiseDerivation₂ D g • Γ + s • (C * Γ - Γ * C) - (g • (s • C).map ∂ - (∂ g * s) • C) = 0)
    (Ξ : Fin m → PowerSeries CC) (hΞ : Ξ = g • (fun j => CoefficientwiseDerivation₂ D (f j)) - CoefficientwiseDerivation₂ D g • f + s • C.mulVec f)
    (hH : ∀ i, Hol β (es x * Ξ i)) : ∃ w', IsEigensectionInSubspace p β T E La g x w' ∧ es x • Ξ = g • La.mulVec w' := by
  have e1 := eigensection_coordinates_equation hS hw f hf
  have e2 : (CoefficientwiseDerivation₂ D g * s) • (fun j => ∂ (f j)) + (g * s) • (fun j => ∂ (CoefficientwiseDerivation₂ D (f j))) + s • (Γ.map (CoefficientwiseDerivation₂ D)).mulVec f +
      s • Γ.mulVec (fun j => CoefficientwiseDerivation₂ D (f j)) = (s * ∂ (CoefficientwiseDerivation₂ D g)) • f + (s * ∂ g) • (fun j => CoefficientwiseDerivation₂ D (f j)) +
      CoefficientwiseDerivation₂ D g • f + g • fun j => CoefficientwiseDerivation₂ D (f j) := by
    funext i
    have h1 := congrArg (CoefficientwiseDerivation₂ D) (congrFun e1 i)
    have hs := X_mem_subfieldCoeffSeries₂ K
    have hm : ∑ j, Γ i j * f j ∈ subfieldCoeffSeries₂ K := sum_mem fun j _ => mul_mem (hΓ i j) (hfS j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at h1 ⊢
    rw [coeffDerivation_add_of_mem hD _ (mul_mem (mul_mem hg hs) (derivative_mem_subfieldCoeffSeries K (hfS i))) _ (mul_mem hs hm),
      coeffDerivation_add_of_mem hD _ (mul_mem (mul_mem hs (derivative_mem_subfieldCoeffSeries K hg)) (hfS i)) _ (mul_mem hg (hfS i)),
      coeffDerivation_mul_of_mem hD _ (mul_mem hg hs) _ (derivative_mem_subfieldCoeffSeries K (hfS i)), coeffDerivation_mul_of_mem hD _ hg _ hs, coeffDerivation_mul_of_mem hD _ hs _ hm,
      coeffDerivation_mul_of_mem hD _ (mul_mem hs (derivative_mem_subfieldCoeffSeries K hg)) _ (hfS i), coeffDerivation_mul_of_mem hD _ hs _ (derivative_mem_subfieldCoeffSeries K hg),
      coeffDerivation_mul_of_mem hD _ hg _ (hfS i), coeffDerivation_variable hD, coeffDerivation_derivative_comm hD hg, coeffDerivation_derivative_comm hD (hfS i),
      derivation_finset_sum₂ (subfieldCoeffSeries₂ K) (CoefficientwiseDerivation₂ D) (coeffDerivation_zero hD) (coeffDerivation_add_of_mem hD) _ fun j => mul_mem (hΓ i j) (hfS j)] at h1
    simp only [fun j => coeffDerivation_mul_of_mem hD _ (hΓ i j) _ (hfS j), Finset.sum_add_distrib, mul_comm (f _)] at h1
    linear_combination h1
  have e4 := derivedSection_connection_equation s g (∂ g) (CoefficientwiseDerivation₂ D g) (∂ (CoefficientwiseDerivation₂ D g)) f _ _ _ Γ _ C _ e1 e2 hc
  rw [← hΞ] at e4
  have e5 : (fun j => ∂ (Ξ j)) = ∂ g • (fun j => CoefficientwiseDerivation₂ D (f j)) + g • (fun j => ∂ (CoefficientwiseDerivation₂ D (f j))) - ∂ (CoefficientwiseDerivation₂ D g) • f -
      CoefficientwiseDerivation₂ D g • (fun j => ∂ (f j)) + ((s • C).map ∂).mulVec f + s • C.mulVec fun j => ∂ (f j) := by
    funext i
    simp only [hΞ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.smul_apply, map_add, map_sub, map_sum, Derivation.leibniz, PowerSeries.derivative_X,
      Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_add, mul_one, mul_comm (f _), mul_assoc]
    ring
  rw [← e5] at e4
  have h6 := smul_Th_mulVec_eq hS (es x • Ξ)
  have h7 : (g * s) • (fun j => ∂ ((es x • Ξ) j)) + s • Γ.mulVec (es x • Ξ) =
      (2 * s * ∂ g + g + g * s * PowerSeries.C x) • es x • Ξ := by
    funext i
    have := congrFun e4 i
    simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_expSeries_eq] at this ⊢
    linear_combination es x * this
  rw [h7, Matrix.mulVec_smul E (2 * s * ∂ g + g + g * s * PowerSeries.C x)] at h6
  obtain ⟨c, -, h8, h9⟩ := eigensection_key H hB x (E.mulVec (es x • Ξ)) (g * g) (hol_mulVec_of_closure H hS.2.2.1 hH)
    (H.mul hS.2.1 hS.2.1) (mul_ne_zero hS.1 hS.1) (by
      funext r
      have := congrFun h6 r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz] at this ⊢
      linear_combination g * this)
  have h10 := smul_eq_mulVec_of_saturated hS (mul_ne_zero hS.1 hS.1) h9.symm
  refine ⟨_, ⟨h8, h10⟩, subspace_mulVec_injective hS ?_⟩
  rw [Matrix.mulVec_smul E g, ← h10, ← mul_smul, ← h9]

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace

import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.OrthogonalityStatement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
open MumfordTateTateForms.N (mx)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ι κ μ ν : ExponentialSizeIndexSets c.b} {e e' e'' : BoxSides c.b c.V} {s s' s'' : ℕ → ℕ} {h h' : c.IntegralMapPair}
abbrev MatrixSequence (κ ι : ExponentialSizeIndexSets c.b) := Mat (fun _ => K) κ ι
theorem operator_laws : c.S.Laws := moduleSystemLawsStatement_holds _ _ _ c.S
theorem opc {θ θ' : MatrixSequence κ ι} (q : c.S.AsymptoticMatrixCondition θ) (a : ∀ᶠ j in c.UU, θ j = θ' j) : c.S.op θ = c.S.op θ' := c.g.K.S.op_congr q a
theorem quasiInvertible_of_isUnit {θ : MatrixSequence ι ι} (a : ∀ᶠ j in c.UU, IsUnit (θ j)) : c.S.AsymptoticMatrixCondition θ := PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit a
theorem q1 : c.S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun _ => 1 := quasiInvertible_of_isUnit (.of_forall fun _ => isUnit_one)
theorem qk {θ : MatrixSequence κ ι} (q : c.S.AsymptoticMatrixCondition θ) (ν : ExponentialSizeIndexSets c.b) : c.S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) K) := operator_laws.quasiIso_kronecker _ _ q q1
theorem op_op_eq_of_mul_eq {a : MatrixSequence μ κ} {b : MatrixSequence κ ι} {a' : MatrixSequence μ ν} {b' : MatrixSequence ν ι} (p : c.S.AsymptoticMatrixCondition a) (q : c.S.AsymptoticMatrixCondition b) (p' : c.S.AsymptoticMatrixCondition a') (q' : c.S.AsymptoticMatrixCondition b')
    (r : ∀ᶠ j in c.UU, a j * b j = a' j * b' j) (x) : c.S.op a (c.S.op b x) = c.S.op a' (c.S.op b' x) :=
  (operator_laws.op_mul _ _ p q x).symm.trans ((congrFun (opc (operator_laws.qi_mul _ _ p q) r) x).trans (operator_laws.op_mul _ _ p' q' x))
theorem operator_on_copy_one {θ : MatrixSequence κ ι} (q : c.S.AsymptoticMatrixCondition θ) (x) : o₁ c.S ν θ (c.S.cp 1 x) = c.S.cp 1 (c.S.op θ x) :=
  operator_laws.copies_operator_compat 1 1 θ _ q q1 (.of_forall fun _ _ _ _ => rfl) x
theorem swap_matrix_quasiIsometry : c.S.AsymptoticMatrixCondition (ι := ι.mul κ) (κ := κ.mul ι) fun _ => mx _ Prod.swap := operator_laws.quasiIso_of_unit _ (fun _ => mx _ Prod.swap) (.of_forall fun _ => by
  constructor <;> (rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; exact MumfordTateTateForms.N.functionMatrix_id))
theorem op_ind (a : ∀ j, c.AffineMapsAtLevel j) {t : MatrixSequence κ ι} (q : c.S.AsymptoticMatrixCondition t) (w) : c.S.op (ι := c.Fx.mul ι) (κ := c.Fx.mul κ) (fun j => c.pm K (a j) ⊗ₖ t j) (ind c.S w) =
    ind c.S (c.S.op t (c.S.ren (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (a j))⁻¹) w)) := by
  have p : c.S.AsymptoticMatrixCondition (ι := c.Fx) (κ := c.Fx) fun j => c.pm K (a j) := quasiInvertible_of_isUnit (.of_forall fun _ => isUnit_permutationMatrix _)
  refine (op_op_eq_of_mul_eq (operator_laws.quasiIso_kronecker _ _ p q) swap_matrix_quasiIsometry swap_matrix_quasiIsometry (operator_laws.quasiIso_kronecker _ _ q p) (.of_forall fun j => ?_) _).trans (congrArg _ ?_)
  · refine (MumfordTateTateForms.N.mul_functionMatrix _ _).trans (.trans ?_ (MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix (Equiv.prodComm _ _) _).symm)
    ext y x; exact mul_comm _ _
  refine (operator_laws.copies_operator_compat _ (fun j x => c.π j (c.eF j x) * c.π j (PeriodBoundGradedLattices.unitOrOne₂ (a j))⁻¹) t _ q p (.of_forall fun j x' x r => ?_) w).trans
    ((c.g.K.S.copy_rename₂ _ _ _).symm.trans (congrArg _ (operator_laws.rename_operator_comm _ _ q w)))
  obtain rfl : x' = _ := by_contra fun z => r (if_neg z)
  rw [Equiv.apply_symm_apply, ← map_mul, mul_inv_cancel_right]
theorem lin_unit {R C I : Type} [CommRing R] [Fintype I] [DecidableEq I] {t : Matrix I I ℤ} (u : IsUnit t) : IsUnit (Aff.lin (t.map (↑)) : Aff I C R) :=
  (u.map (Int.castRingHom R).mapMatrix).map Aff.lin
theorem lin_mul {R C I : Type} [CommRing R] [Fintype I] [DecidableEq I] (t t' : Matrix I I ℤ) :
    (Aff.lin ((t * t').map (↑)) : Aff I C R) = .lin (t.map (↑)) * .lin (t'.map (↑)) := by
  rw [← map_mul]; exact congrArg _ (Matrix.map_mul (f := Int.castRingHom R))
theorem quasiInvertible_of_unit_family (u : IntegralMapPairCondition h) : c.S.AsymptoticMatrixCondition (ι := P v) (κ := P v) fun j => tq v j (.lin ((h false j).map (↑))) := quasiInvertible_of_isUnit (u.mono fun _ a => isUnit_affineActionMatrix (lin_unit (a _).1))
theorem q_both (u : IntegralMapPairCondition h) : c.S.AsymptoticMatrixCondition (both v K h) := operator_laws.quasiIso_kronecker (ι := c.Fx) (κ := c.Fx) _ _ (quasiInvertible_of_isUnit (.of_forall fun _ => isUnit_permutationMatrix _)) (quasiInvertible_of_unit_family u)
theorem transport_congr (u : IntegralMapPairCondition h) (a : ∀ᶠ j in c.UU, ∀ t, h t j = h' t j) : Tm v e h = Tm v e h' :=
  opc (qk (qk (q_both u) _) _) (a.mono fun j a => by simp only [both, a])
theorem transport_mul (u : IntegralMapPairCondition h) (u' : IntegralMapPairCondition h') (y) : Tm v e (h * h') y = Tm v e h' (Tm v e h y) := by
  have q := qk (qk (q_both (v := v) u) c.β) e.ix
  have q' := qk (qk (q_both (v := v) u') c.β) e.ix
  refine ((operator_laws.op_mul _ _ q' q y).symm.trans (congrFun (opc (operator_laws.qi_mul _ _ q' q) ?_) y)).symm
  filter_upwards [u, u'] with j a a'
  simp only [both, ← mul_kronecker_mul, Matrix.mul_one, Pi.mul_apply, lin_mul, affineActionMatrix_mul, permutationMatrix_mul_of_isUnit (lin_unit (a _).1) (lin_unit (a' _).1)]
theorem transport_one₂ (u : IntegralMapPairCondition h) (a : ∀ᶠ j in c.UU, ∀ t, h t j = 1) (y) : Tm v e h y = y :=
  (congrFun (opc (qk (qk (q_both u) _) _) (a.mono fun j a => by
    simp only [both, a, Matrix.map_one _ Int.cast_zero Int.cast_one, map_one, pm_one, affineActionMatrix_one, one_kronecker_one])) y).trans (operator_laws.op_one y)
theorem both_map (j) : (both v K h j).map (algebraMap K ℂ) = both v ℂ h j := by
  have : Aff.map (algebraMap K ℂ) (.lin ((h false j).map (↑)) : c.LevelAffineMap j K) = .lin ((h false j).map (↑)) :=
    Aff.ext (Matrix.ext fun _ _ => map_intCast (algebraMap K ℂ) _) (Matrix.ext fun _ _ => map_zero (algebraMap K ℂ))
  rw [both, both, ← this, ← affineActionMatrix_map, ← permutationMatrix_map (algebraMap K ℂ)]; exact Matrix.ext fun _ _ => map_mul (algebraMap K ℂ) _ _
theorem induced_isometry : Iso (ind (M := P v) c.S) ∧ ∀ w ∈ K₁ v, ind c.S w ∈ c.BoundedElements₂ (fun j => c.wt (Rc.pw v 1) j * c.τ j ^ 2) _ :=
  ⟨(operator_laws.op_iso _ swap_matrix_quasiIsometry).1.comp (operator_laws.cp_iso _), fun w m => (c.g.toGlobalLocalConeSystem.indexEmbedding_matrix_mem (c.heightBound_admissible _) swap_matrix_quasiIsometry _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) w m)⟩
theorem exists_coefficient_ringEquiv : ∃ (o : c.CommutativeCoefficients₂ fun _ => K) (f : ∀ j, K ≃+* o.𝔞 j), ∀ (h : ∀ j, c.LevelAffineMap j K) w, (∀ᶠ j in c.UU, IsUnit (h j)) → IsQuasiIsomorphism₂ (ι := P v) (κ := P v) (fun j => tq v j (h j)) ∧
    c.S.op (o.on (M := P v) fun j => tq v j (Aff.map (f j).toRingHom (h j))) (c.S.cp 1 w) = c.S.cp 1 (c.S.op (ι := P v) (κ := P v) (fun j => tq v j (h j)) w) :=
  ⟨{ ν := S.one c.b, 𝔞 := fun _ => K, r := fun _ => scalar Unit }, fun _ => .refl K, fun a w u =>
    have q : c.S.AsymptoticMatrixCondition (ι := P v) (κ := P v) fun j => tq v j (a j) := quasiInvertible_of_isUnit (u.mono fun _ => isUnit_affineActionMatrix)
    ⟨q, (congrFun (opc (qk q _) (.of_forall fun j => (S.blockSubst_scalar_eq_kronecker _).symm)) _).symm.trans (operator_on_copy_one q w)⟩⟩
theorem mv_bij {t : Mat c.cov.S κ ι} (r : ∃ θ, Rep e t θ) : Function.Bijective (mv e t) :=
  let a := operator_laws.op_iso _ (epsilon_spec r).2.1; ⟨a.1.1.injective, a.2⟩
theorem conjugate_move_property {M D} {m m' : SignedMove} {y} (T : SideOperationFacts v e s M) (o : m.IsAdmissibleMove δ) (o' : m'.IsAdmissibleMove δ) (a : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·)) (b : Le' (c := c) 4 (D ·) (s ·))
    (z : Cen h) (f : Fam e y) (r : ∀ᶠ j in c.UU, ∀ B μ t, m.nil B μ * h t j = h t j * m'.nil B μ) (x : IsFixedByMove₂ v e m D y) : IsFixedByMove₂ v e m' D (Tm v e h y) := by
  rintro _ ⟨d, p, rfl⟩
  have i := (T.hat m D o a b).1
  have i₀ := i 0 fun _ _ => Nat.zero_le _
  have x := x _ ⟨d, p, rfl⟩
  have q : mv e (moveMonomialMatrix v m (c.τ * D) d) y = mv e (moveMonomialMatrix v m (c.τ * D) 0) y := (@Function.invFun_eq _ _ ⟨0⟩ _ _ ((mv_bij i₀).2 _)).symm.trans (congrArg _ x)
  have t := (T.cen h z).2.2.2.2 m m' (c.τ * D)
  rw [Function.comp, ← t d y f r (i d p), q, t 0 y f r i₀]
  exact @Function.leftInverse_invFun _ _ ⟨0⟩ _ (mv_bij ((T.hat m' D o' a b).1 0 fun _ _ => Nat.zero_le _)).1 _

end TranscendenceDegreeOne.E.Ca

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.PermutedTateAlgebra

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i) [Fact (∀ i, 0 < ρ i)]
  [Fact (∀ i, 0 < τ i)] {n m : ℕ}

local notation "Φ" => tateRenameEquiv (C' := C') σ ρ τ h

def renameOperator (U : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) :
    (Fin n → polyradiusTateAlgebra C' g τ) →+ (Fin n → polyradiusTateAlgebra C' g τ) where
  toFun w := fun l => Φ (U (fun l' => (Φ).symm (w l')) l)
  map_zero' := by
    funext l
    have : (fun l' => (Φ).symm ((0 : Fin n → polyradiusTateAlgebra C' g τ) l')) = 0 := by funext l'; simp
    simp only [this]
    simp
  map_add' v w := by
    have : (fun l' => (Φ).symm ((v + w) l')) = (fun l' => (Φ).symm (v l')) + (fun l' => (Φ).symm (w l')) := by
      funext l'; simp
    funext l
    change Φ (U (fun l' => (Φ).symm ((v + w) l')) l) =
      Φ (U (fun l' => (Φ).symm (v l')) l) + Φ (U (fun l' => (Φ).symm (w l')) l)
    rw [this, map_add, Pi.add_apply, map_add]

theorem renameOperator_comp (U : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ))
    (w : Fin n → polyradiusTateAlgebra C' g ρ) :
    renameOperator σ ρ τ h U (fun l => Φ (w l)) = fun l => Φ (U w l) := by
  funext l
  change Φ (U (fun l' => (Φ).symm (Φ (w l'))) l) = _
  simp

theorem renameOperator_iter (U : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) (k : ℕ)
    (w : Fin n → polyradiusTateAlgebra C' g ρ) :
    (renameOperator σ ρ τ h U)^[k] (fun l => Φ (w l)) = fun l => Φ ((U^[k] w) l) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, renameOperator_comp, Function.iterate_succ_apply']

theorem map_mulVec_tateAlgebra (M : Matrix (Fin n) (Fin n) (polyradiusTateAlgebra C' g ρ)) (v : Fin n → polyradiusTateAlgebra C' g ρ) :
    (M.map Φ).mulVec (fun l => Φ (v l)) = fun l => Φ (M.mulVec v l) := by
  funext l
  exact (RingHom.map_mulVec (Φ : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra C' g τ) M v l).symm

def renameData (Z : gaussPointOperatorData (C' := C') ρ n m) : gaussPointOperatorData (C' := C') τ n m where
  e := Z.e.map Φ
  e_idem := by rw [← Matrix.map_mul, Z.e_idem]
  e_tr := by
    change ∑ i, Φ (Z.e i i) = _
    rw [← map_sum]
    change Φ Z.e.trace = _
    rw [Z.e_tr, map_natCast]
  D :=
    { toFun := fun a => Φ (Z.D ((Φ).symm a))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  D_leib a b := by
    change Φ (Z.D ((Φ).symm (a * b))) = Φ (Z.D ((Φ).symm a)) * b + a * Φ (Z.D ((Φ).symm b))
    rw [map_mul, Z.D_leib, map_add, map_mul, map_mul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  ε0 := Z.ε0
  ε0_nn := Z.ε0_nn
  ε0_le := Z.ε0_le
  D_le a := by
    change polyradiusGaussNorm τ (Φ (Z.D ((Φ).symm a)) : MvPowerSeries (Fin g) C') ≤
      Z.ε0 * polyradiusGaussNorm τ (a : MvPowerSeries (Fin g) C')
    rw [tateRenameEquiv_gauss]
    conv_rhs => rw [← RingEquiv.apply_symm_apply (Φ) a, tateRenameEquiv_gauss]
    exact Z.D_le _
  U := renameOperator σ ρ τ h Z.U
  U_mem w hw := by
    have hw' : w = fun l => Φ ((fun l' => (Φ).symm (w l')) l) := by funext l; simp
    rw [hw'] at hw ⊢
    rw [map_mulVec_tateAlgebra] at hw
    have h1 : Z.e.mulVec (fun l' => (Φ).symm (w l')) = fun l' => (Φ).symm (w l') := by
      funext l
      have := congrFun hw l
      simpa using congrArg (Φ).symm this
    rw [renameOperator_comp, map_mulVec_tateAlgebra, Z.U_mem _ h1]
  U_leib f w hw := by
    have hw' : w = fun l => Φ ((fun l' => (Φ).symm (w l')) l) := by funext l; simp
    have h1 : Z.e.mulVec (fun l' => (Φ).symm (w l')) = fun l' => (Φ).symm (w l') := by
      rw [hw', map_mulVec_tateAlgebra] at hw
      funext l
      have := congrFun hw l
      simpa using congrArg (Φ).symm this
    have hfw : f • w = fun l => Φ (((Φ).symm f • fun l' => (Φ).symm (w l')) l) := by
      funext l; simp
    rw [hfw, renameOperator_comp, Z.U_leib _ _ h1]
    conv_rhs => rw [hw', renameOperator_comp]
    funext l
    simp
  n0 := Z.n0
  decay j i := by
    have hc : (fun l => (Z.e.map Φ) l j) = fun l => Φ (Z.col j l) := rfl
    rw [hc, renameOperator_iter]
    rw [tateRenameEquiv_gauss]
    exact Z.decay j i

theorem renameData_e (Z : gaussPointOperatorData (C' := C') ρ n m) (l j : Fin n) :
    ((renameData σ ρ τ h Z).e l j : MvPowerSeries (Fin g) C') = renameEquiv C' σ (Z.e l j) := rfl

theorem renameData_D (Z : gaussPointOperatorData (C' := C') ρ n m) (a : polyradiusTateAlgebra C' g ρ) :
    (renameData σ ρ τ h Z).D (Φ a) = Φ (Z.D a) := by
  change Φ (Z.D ((Φ).symm (Φ a))) = _
  simp

theorem renameData_operatorColumn (Z : gaussPointOperatorData (C' := C') ρ n m) (j l : Fin n) :
    ((renameData σ ρ τ h Z).U ((renameData σ ρ τ h Z).col j) l : MvPowerSeries (Fin g) C') =
      renameEquiv C' σ (Z.U (Z.col j) l) := by
  have : (renameData σ ρ τ h Z).col j = fun l => Φ (Z.col j l) := rfl
  rw [this]
  change ((renameOperator σ ρ τ h Z.U (fun l => Φ (Z.col j l))) l : MvPowerSeries (Fin g) C') = _
  rw [renameOperator_comp]
  rfl

theorem renameData_ε (Z : gaussPointOperatorData (C' := C') ρ n m) : (renameData σ ρ τ h Z).ε0 = Z.ε0 := rfl

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange

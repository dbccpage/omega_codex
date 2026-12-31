import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.HodgeTateWeights
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

theorem dualNumberMap_inl (E : PadicHodge.PadicCoeffField p) (x : PadicHodge.OE E) :
    κE E (TrivSqZeroExt.inl x) = TrivSqZeroExt.inl (PadicHodge.G.toE E x) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [κE_fst, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl]
  · rw [κE_snd, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inl, map_zero]

theorem κE_eps (E : PadicHodge.PadicCoeffField p) : κE E DualNumber.eps = DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [κE_fst, DualNumber.fst_eps, DualNumber.fst_eps, map_zero]
  · rw [κE_snd, DualNumber.snd_eps, DualNumber.snd_eps, map_one]

theorem inr_eq {E : PadicHodge.PadicCoeffField p} (t : E) :
    (TrivSqZeroExt.inr t : DualNumber E) = DualNumber.eps * TrivSqZeroExt.inl t := by
  rw [DualNumber.eps, TrivSqZeroExt.inr_mul_inl, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]

def firstOrderLiftMatrix (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (γ : PadicHodge.Γ p) : Matrix (Fin p) (Fin p) (DualNumber (PadicHodge.OE E)) := (rZ E j r₀ z γ).val

def lD (E : Cf p) (X : Matrix (Fin p) (Fin p) (PadicHodge.OE E)) : Matrix (Fin p) (Fin p) (DualNumber (PadicHodge.OE E)) :=
  X.map TrivSqZeroExt.inl

set_option maxHeartbeats 800000 in
theorem firstOrderLift_eq_cocycle_mul (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (γ : PadicHodge.Γ p) :
    (firstOrderLiftMatrix E j r₀ z γ).map (κE E) =
      (1 + (z (PadicHodge.res j γ)).map fun o => TrivSqZeroExt.inr (toE E o)) *
        (r₀ (PadicHodge.res j γ)).val.map fun o => algebraMap E (DualNumber E) (toE E o) := by
  set Z := z (PadicHodge.res j γ)
  set R := (r₀ (PadicHodge.res j γ)).val
  have e1 : ∀ X : Matrix (Fin p) (Fin p) (OE E),
      (lD E (X.map (eO E))).map (κE E) = X.map fun o => algebraMap E (DualNumber E) (toE E o) := fun X => by
    refine Matrix.ext fun a b => ?_
    exact dualNumberMap_inl E _
  have e2 : (Z.map fun o => (TrivSqZeroExt.inr (toE E o) : DualNumber E)) =
      (DualNumber.eps : DualNumber E) • Z.map fun o => algebraMap E (DualNumber E) (toE E o) := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, inr_eq]
    rfl
  have e3 : (Z.map (eO E) * R.map (eO E)) = (Z * R).map (eO E) := (Matrix.map_mul).symm
  have e4 : firstOrderLiftMatrix E j r₀ z γ = lD E (R.map (eO E)) +
      (DualNumber.eps : DualNumber (PadicHodge.OE E)) • lD E ((Z * R).map (eO E)) := by
    show DualNumberDeformationMatrix (Z.map (eO E)) (R.map (eO E)) = _
    rw [DualNumberDeformationMatrix, e3]
    rfl
  have e5 : ((Z.map fun o => algebraMap E (DualNumber E) (toE E o)) *
      R.map fun o => algebraMap E (DualNumber E) (toE E o)) =
      (Z * R).map fun o => algebraMap E (DualNumber E) (toE E o) :=
    (Matrix.map_mul (f := (algebraMap E (DualNumber E)).comp (toE E))).symm
  have e6 : ∀ (A : Type) [CommRing A] (e : A) (X Y V : Matrix (Fin p) (Fin p) A), X * Y = V →
      Y + e • V = Y + (e • X) * Y := fun A _ e X Y V h => by rw [Matrix.smul_mul, h]
  rw [e4, Matrix.map_add _ (fun a b => (κE E).map_add a b),
    Matrix.map_smul' (κE E) _ _ (fun a b => (κE E).map_mul a b), κE_eps, e1, e1, e2, add_mul,
    Matrix.one_mul]
  exact e6 (DualNumber E) DualNumber.eps _ _ _ e5

set_option maxHeartbeats 800000 in
theorem crys_r1 (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) [FiniteDimensional ℚ F]
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P)
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (hz : ArtinGalois.Sel.IsCrystallineCocycle E r₀ F P z) :
    PadicHodge.Crys K.fixingSubgroup (PadicHodge.toL (r1 E j r₀ z)) := by
  obtain ⟨ρE, hcr, hρE⟩ := hz
  obtain ⟨m, bb, σ, cσ, hσ⟩ := hcr j hj
  have hm : m = 2 := by
    have := Fintype.card_congr (bb.indexEquiv (dB E))
    simpa using this
  subst hm
  have hop : IsOpen (K.fixingSubgroup : Set (PadicHodge.Γ p)) := by rw [eK]; exact LarsenPink.isOpen_localGaloisSubgroup hj F
  let ι : (E : Type) →+* PadicHodge.Qp p := (IntermediateField.val E).toRingHom
  let C := (dB E).toMatrix bb
  let C' := bb.toMatrix (dB E)
  have hCC : C * C' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hC'C : C' * C = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  let X : GL (Fin (p * 2)) (PadicHodge.Qp p) := ⟨(constBlockDiagonal p C).map ι, (constBlockDiagonal p C').map ι,
    by rw [← Matrix.map_mul, constBlockDiagonal_mul, hCC, constBlockDiagonal_one, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, constBlockDiagonal_mul, hC'C, constBlockDiagonal_one, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have cσ' : PadicHodge.Crys K.fixingSubgroup σ := by rw [eK]; exact cσ
  refine ((PadicHodge.local_admissibility_laws p).res (p * 2) K.fixingSubgroup K.fixingSubgroup σ (PadicHodge.toL (r1 E j r₀ z)) X 1 hop
    (fun g hg => by simpa using hg) (fun g hg => ?_)).1 cσ'
  simp only [inv_one, one_mul, mul_one]
  have hg' : g ∈ PadicHodge.localGaloisComap j F P := eK ▸ hg
  have hσg : (σ g).val = (regularRepBlock p bb (ρE (PadicHodge.res j g)).val).map ι := by
    refine Matrix.ext fun I J => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
    obtain ⟨⟨k, c⟩, rfl⟩ := finProdFinEquiv.surjective J
    rw [hσ g hg' i k a c, Matrix.map_apply, regularRepBlock_apply]
    rfl
  have hrel : (ρE (PadicHodge.res j g)).val = (firstOrderLiftMatrix E j r₀ z g).map (κE E) := by
    rw [firstOrderLift_eq_cocycle_mul]; exact hρE _ hg'
  have hL : (PadicHodge.toL (r1 E j r₀ z) g).val = (regularRepBlock p (dB E) ((firstOrderLiftMatrix E j r₀ z g).map (κE E))).map ι := by
    rw [regularRepBlock_map_dualNumber, Matrix.map_map]; rfl
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hL, ← hrel, regularRepBlock_basis_change p bb (dB E), Matrix.map_mul, Matrix.map_mul, ← hσg]
  rfl

end ArtinGaloisProofs.CrystallineCocycleBound

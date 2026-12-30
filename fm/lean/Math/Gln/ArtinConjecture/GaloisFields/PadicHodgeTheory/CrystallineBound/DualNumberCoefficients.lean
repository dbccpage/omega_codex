import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.BlockMatrices
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

def κE (E : PadicHodge.PadicCoeffField p) : DualNumber (PadicHodge.OE E) →+* DualNumber E where
  toFun x := TrivSqZeroExt.inl (PadicHodge.G.toE E x.fst) + TrivSqZeroExt.inr (PadicHodge.G.toE E x.snd)
  map_one' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.fst_mul]
    · simp [TrivSqZeroExt.snd_mul, mul_comm]
  map_zero' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' x y := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp

theorem κE_fst (E : PadicHodge.PadicCoeffField p) (x : DualNumber (PadicHodge.OE E)) : (κE E x).fst = PadicHodge.G.toE E x.fst := by
  simp [κE]
theorem κE_snd (E : PadicHodge.PadicCoeffField p) (x : DualNumber (PadicHodge.OE E)) : (κE E x).snd = PadicHodge.G.toE E x.snd := by
  simp [κE]

theorem L_κE (E : PadicHodge.PadicCoeffField p) (x : DualNumber (PadicHodge.OE E)) :
    Algebra.leftMulMatrix (dB E) (κE E x) = (Algebra.leftMulMatrix (dB (PadicHodge.OE E)) x).map (PadicHodge.G.toE E) := by
  ext a c
  rw [Matrix.map_apply, leftMulMatrix_dB, leftMulMatrix_dB]
  fin_cases a <;> fin_cases c <;> simp [κE_fst, κE_snd]

theorem regularRepBlock_map_dualNumber (E : PadicHodge.PadicCoeffField p) {n : ℕ} (X : Matrix (Fin n) (Fin n) (DualNumber (PadicHodge.OE E))) :
    regularRepBlock n (dB E) (X.map (κE E)) = (regularRepBlock n (dB (PadicHodge.OE E)) X).map (PadicHodge.G.toE E) := by
  ext I J
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective J
  rw [Matrix.map_apply, regularRepBlock_apply, regularRepBlock_apply, Matrix.map_apply, L_κE, Matrix.map_apply]

def e3 (n : ℕ) : Fin (n * 2) ≃ Fin (n + n) :=
  finProdFinEquiv.symm.trans ((⟨fun x => if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1,
    Sum.elim (fun i => (i, 0)) (fun i => (i, 1)), fun x => by
      obtain ⟨i, c⟩ := x; fin_cases c <;> rfl, fun x => by cases x <;> rfl⟩ : Fin n × Fin 2 ≃ Fin n ⊕ Fin n).trans
    finSumFinEquiv)

theorem e3_symm_inl (n : ℕ) (i : Fin n) : (e3 n).symm (finSumFinEquiv (Sum.inl i)) = finProdFinEquiv (i, 0) := by
  simp only [e3, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
theorem e3_symm_inr (n : ℕ) (i : Fin n) : (e3 n).symm (finSumFinEquiv (Sum.inr i)) = finProdFinEquiv (i, 1) := by
  simp only [e3, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl

end ArtinGaloisProofs.CrystallineCocycleBound

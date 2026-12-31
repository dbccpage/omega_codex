import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.IntertwiningDerivative
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {N n : ℕ}

theorem exp_reindex (h : N = n + 1) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.reindex (finCongr h) (finCongr h) (NormedSpace.exp X) =
      NormedSpace.exp (Matrix.reindex (finCongr h) (finCongr h) X) := by
  subst h
  simp

def dh (n : ℕ) : (Fin n → ℂˣ) →* GL (Fin n) ℂ :=
  (Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom).comp (MulEquiv.piUnits (M := fun _ : Fin n => ℂ)).symm.toMonoidHom

theorem dh_val_eq_diagonal {n : ℕ} (c : Fin n → ℂˣ) : (dh n c).val = Matrix.diagonal fun a => (c a : ℂ) := rfl

def eu (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

theorem matrixExp_diagonal {n : ℕ} (d : Fin n → ℂ) (t : ℝ) :
    AutomorphicRepresentationsGL.matrixExpGL (Matrix.diagonal d) t = dh n (fun a => eu (t * d a)) := by
  refine Units.ext ?_
  rw [AutomorphicRepresentationsGL.Loc.expG_val, dh_val_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext a
  rw [NormedSpace.exp_def, eu, Units.val_mk0, Complex.exp_eq_exp_ℂ, ← NormedSpace.exp_def]
  exact (Pi.coe_exp _ _)

theorem herm_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) :
    ∃ (U : GL (Fin n) ℂ) (d : Fin n → ℝ), H = U.val * Matrix.diagonal (fun a => (d a : ℂ)) * (U⁻¹).val ∧
      ((∑ a, d a : ℝ) : ℂ) = H.trace := by
  have hA : H.IsHermitian := hH
  let U : GL (Fin n) ℂ := ⟨hA.eigenvectorUnitary.1, star hA.eigenvectorUnitary.1,
    Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have e : H = U.val * Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) * (U⁻¹).val := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨U, hA.eigenvalues, e, ?_⟩
  conv_rhs => rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast; rfl

def swapPermutationMatrixGL {n : ℕ} (a b : Fin n) : GL (Fin n) ℂ where
  val := (Equiv.swap a b).toPEquiv.toMatrix
  inv := (Equiv.swap a b).toPEquiv.toMatrix
  val_inv := by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i k
    simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]
  inv_val := by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i k
    simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]

theorem swapMatrix_conj_diagonalUnit_mulSingle {n : ℕ} (a b : Fin n) (z : ℂˣ) :
    swapPermutationMatrixGL a b * dh n (Pi.mulSingle a z) * (swapPermutationMatrixGL a b)⁻¹ = dh n (Pi.mulSingle b z) := by
  refine Units.ext ?_
  simp only [Units.val_mul, dh_val_eq_diagonal]
  show (Equiv.swap a b).toPEquiv.toMatrix * _ * (Equiv.swap a b).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i k
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_swap, Matrix.diagonal_apply, (Equiv.swap a b).injective.eq_iff]
  by_cases h : i = k
  · subst h
    simp only [if_true]
    congr 1
    by_cases h1 : i = b
    · subst h1; simp
    · by_cases h2 : i = a
      · subst h2; simp [h1, Ne.symm h1]
      · simp [Equiv.swap_apply_of_ne_of_ne h2 h1, h1, h2]
  · simp [h]

section curve
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}

def bl (p : AutomorphicRepresentationsGL.CP D.K) : GL (Fin (M.n + 1)) ℂ →* ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n :=
  MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) p

theorem bl_apply_self (p : AutomorphicRepresentationsGL.CP D.K) (g : GL (Fin (M.n + 1)) ℂ) : (bl (M := M) p g) p = g :=
  Pi.mulSingle_eq_same (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) p g

theorem bl_apply_of_ne {p q : AutomorphicRepresentationsGL.CP D.K} (h : q ≠ p) (g : GL (Fin (M.n + 1)) ℂ) : (bl (M := M) p g) q = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) h g

theorem matrixExp_map_conj {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (AutomorphicRepresentationsGL.matrixExpGL X t) = AutomorphicRepresentationsGL.matrixExpGL (X.map (starRingEnd ℂ)) t := by
  refine Units.ext ?_
  show (AutomorphicRepresentationsGL.matrixExpGL X t).val.map (starRingEnd ℂ) = _
  rw [AutomorphicRepresentationsGL.Loc.expG_val, AutomorphicRepresentationsGL.Loc.expG_val]
  have e : ∀ Y : Matrix (Fin m) (Fin m) ℂ, Y.map (starRingEnd ℂ) = Yᴴᵀ := fun Y => by ext a b; simp
  rw [e (NormedSpace.exp _), ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ← e]
  congr 1
  ext a b
  simp

theorem curve (hI : IsStandardIdentification j M ι) (p : AutomorphicRepresentationsGL.CP D.K) (X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) :
    ∃ Y : RealLieAlgebraCoordinates D j, (∀ t : ℝ, ι (bl p (AutomorphicRepresentationsGL.matrixExpGL X t), 1) = ex D j (t • Y)) ∧
      (X = 1 → ∀ τ (h : Phi D j τ), Matrix.of (Y ⟨τ, h⟩) = if plQ τ = p then 1 else 0) ∧
      (Xᴴ = X → ∀ τ (h : Phi D j τ), (Matrix.of (Y ⟨τ, h⟩))ᴴ = Matrix.of (Y ⟨τ, h⟩)) := by
  obtain ⟨sg, hsg⟩ := hI.inf
  let e := finCongr M.hN
  let Z : (D.K →+* ℂ) → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ := fun τ =>
    if plQ τ = p then (if sg τ then X else X.map (starRingEnd ℂ)) else 0
  refine ⟨fun τ a b => Z τ.1 (e a) (e b), fun t => iota_ex hI _ _ fun τ hp => ?_, ?_, ?_⟩
  · have h1 := hsg (bl p (AutomorphicRepresentationsGL.matrixExpGL X t)) τ hp
    have h2 : (if sg τ then bl p (AutomorphicRepresentationsGL.matrixExpGL X t) (plQ τ) else
        Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (bl p (AutomorphicRepresentationsGL.matrixExpGL X t) (plQ τ))) = AutomorphicRepresentationsGL.matrixExpGL (Z τ) t := by
      by_cases hq : plQ τ = p
      · subst hq
        simp only [bl_apply_self, Z, if_true]
        split_ifs
        · rfl
        · exact matrixExp_map_conj X t
      · simp only [bl_apply_of_ne hq, map_one, ite_self, Z, if_neg hq]
        exact Units.ext (by simp [AutomorphicRepresentationsGL.Loc.expG_val])
    refine Units.ext ((Matrix.reindex (finCongr M.hN) (finCongr M.hN)).injective ?_)
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, exp_reindex]
    refine (congrArg Units.val (h1.trans h2)).trans ?_
    rw [AutomorphicRepresentationsGL.Loc.expG_val, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hp]
    congr 1
  · intro hX τ hp
    subst hX
    ext a b
    simp only [Matrix.of_apply, Z]
    split_ifs <;> simp [Matrix.one_apply, e]
  · intro hX τ hp
    ext a b
    have hs : ∀ c d, starRingEnd ℂ (X c d) = X d c := fun c d => (congrFun (congrFun hX d) c)
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Z]
    split_ifs <;> simp [hs]

end curve
end ArtinGaloisProofs.DeterminantTwistForms
end

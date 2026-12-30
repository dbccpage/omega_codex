import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.OuterTensorDecompositionStatement
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.ProductDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DenseCommutation
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker ComplexConjugate
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.RationalRepDecomposition₂
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsLemmas.ProductGLRepDecomposition

theorem unit_pair {T1 T2 : Type} [Fintype T1] [Fintype T2] {a b d : ℕ}
    (R1 : (T1 → GL (Fin a) ℂ) →* WeilDeligneTheory.Mat d ℂ) (R2 : (T2 → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ)
    (p1 : IsRationalProductRep R1) (p2 : IsRationalProductRep R2) (hc : ∀ x y, R1 x * R2 y = R2 y * R1 x) :
    ∃ (R : (T1 → GL (Fin a) ℂ) × (T2 → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ) (C C' : WeilDeligneTheory.Mat d ℂ),
      C * C' = 1 ∧ C' * C = 1 ∧ (∀ z, R z = C * (R1 z.1 * R2 z.2) * C') ∧ Ok st R ∧
      ∀ τ, UnitaryTraceComparison.Wt.Alg ((R.comp (MonoidHom.inr _ _)).comp (sg τ)) := by
  let R3 : (T1 → GL (Fin a) ℂ) × (T2 → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ :=
    MonoidHom.noncommCoprod R1 R2 hc
  have e3 : ∀ z, R3 z = R1 z.1 * R2 z.2 := fun z => rfl
  let ρ : (T1 → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ a) × (T2 → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ b) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun k => R3 (fun τ => (k.1 τ).1, fun τ => (k.2 τ).1)
      map_one' := map_one R3
      map_mul' := fun x y => by rw [← map_mul]; rfl }
  have ct : ∀ i j, Continuous fun k => ρ k i j := fun i j => by
    show Continuous fun k : (T1 → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ a) × (T2 → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ b) =>
      (R1 (fun τ => (k.1 τ).1) * R2 (fun τ => (k.2 τ).1)) i j
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun c _ =>
      ((continuous_rationalRep_on_compact p1 i c).comp continuous_fst).mul ((continuous_rationalRep_on_compact p2 c j).comp continuous_snd)
  obtain ⟨C, C', h1, h2, hu⟩ := AutomorphicCohomology.WeylUnitaryTrick.ex_P (ρ := ρ) ct
  let R := conjugateRepresentation₂ R3 h1 h2
  have eR : ∀ z, R z = C * (R1 z.1 * R2 z.2) * C' := fun z => rfl
  have a1 : ∀ τ, UnitaryTraceComparison.Wt.Alg ((R.comp (MonoidHom.inl _ _)).comp (sg τ)) := fun τ =>
    alg_cmp (ξ := R1.comp (sg τ)) (ξ' := (R.comp (MonoidHom.inl _ _)).comp (sg τ)) C C' (fun g => by
      show R (sg τ g, 1) = _
      rw [eR, map_one, Matrix.mul_one]; rfl) (algebraic_comp_singleFactor p1 τ)
  have a2 : ∀ τ, UnitaryTraceComparison.Wt.Alg ((R.comp (MonoidHom.inr _ _)).comp (sg τ)) := fun τ =>
    alg_cmp (ξ := R2.comp (sg τ)) (ξ' := (R.comp (MonoidHom.inr _ _)).comp (sg τ)) C C' (fun g => by
      show R (1, sg τ g) = _
      rw [eR, map_one, Matrix.one_mul]; rfl) (algebraic_comp_singleFactor p2 τ)
  have u1 : ∀ τ, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin a), (R (sg τ k, 1))ᴴ * R (sg τ k, 1) = 1 := fun τ k hk => by
    have := hu (Pi.mulSingle τ ⟨k, hk⟩, 1)
    have e : ρ (Pi.mulSingle τ ⟨k, hk⟩, 1) = R3 (sg τ k, 1) := by
      show R3 _ = R3 _
      refine congrArg R3 (Prod.ext (funext fun t => ?_) (funext fun t => rfl))
      by_cases ht : t = τ
      · subst ht; simp [singleFactor_same]
      · simp [factorEmbedding_apply_of_ne ht, ht]
    rwa [e] at this
  have u2 : ∀ τ, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin b), (R (1, sg τ k))ᴴ * R (1, sg τ k) = 1 := fun τ k hk => by
    have := hu (1, Pi.mulSingle τ ⟨k, hk⟩)
    have e : ρ (1, Pi.mulSingle τ ⟨k, hk⟩) = R3 (1, sg τ k) := by
      show R3 _ = R3 _
      refine congrArg R3 (Prod.ext (funext fun t => rfl) (funext fun t => ?_))
      by_cases ht : t = τ
      · subst ht; simp [singleFactor_same]
      · simp [factorEmbedding_apply_of_ne ht, ht]
    rwa [e] at this
  have s1 : ∀ x, R (st x, 1) = (R (x, 1))ᴴ := fun x =>
    st_all (R := R.comp (MonoidHom.inl _ _)) (fun τ g =>
      AutomorphicCohomology.UnitaryStarCompatibility.star_of_unit (ξ := (R.comp (MonoidHom.inl _ _)).comp (sg τ)) (a1 τ) (u1 τ) g) x
  have s2 : ∀ y, R (1, st y) = (R (1, y))ᴴ := fun y =>
    st_all (R := R.comp (MonoidHom.inr _ _)) (fun τ g =>
      AutomorphicCohomology.UnitaryStarCompatibility.star_of_unit (ξ := (R.comp (MonoidHom.inr _ _)).comp (sg τ)) (a2 τ) (u2 τ) g) y
  refine ⟨R, C, C', h1, h2, eR, ⟨a1, fun z => ?_⟩, a2⟩
  have e : z = ((1 : T1 → GL (Fin a) ℂ), z.2) * (z.1, 1) := by simp
  calc R (st2 st z) = R (st z.1, 1) * R (1, st z.2) := by rw [← map_mul]; simp [st2]
    _ = (R (z.1, 1))ᴴ * (R (1, z.2))ᴴ := by rw [s1, s2]
    _ = (R z)ᴴ := by rw [← conjTranspose_mul, ← map_mul, ← e]

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]

theorem ent_pt {N : ℕ} (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) (γ : GLq E N) :
    Matrix.of ((ArtinGaloisProofs.TotallyComplexHighestWeight.wOf X).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      (tt X (Equiv.refl _) (ArtinGaloisProofs.TotallyComplexHighestWeight.pt γ)).submatrix (ArtinGaloisProofs.TotallyComplexHighestWeight.eta X).symm (ArtinGaloisProofs.TotallyComplexHighestWeight.eta X).symm := by
  ext a b
  have := ArtinGaloisProofs.TotallyComplexHighestWeight.tt_ent X (Equiv.refl _) (ArtinGaloisProofs.TotallyComplexHighestWeight.pt γ) (ArtinGaloisProofs.TotallyComplexHighestWeight.pt_r γ)
    ((ArtinGaloisProofs.TotallyComplexHighestWeight.eta X).symm a) ((ArtinGaloisProofs.TotallyComplexHighestWeight.eta X).symm b)
  simp only [Equiv.refl_apply, Equiv.apply_symm_apply] at this
  exact this.symm

theorem main (a b : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E a × GLq E b →* Matrix δ δ ℂ)
    (hA : ArtinGalois.RCt.IsAlgebraicRepresentationGL (W.comp (MonoidHom.inl _ _))) (hB : ArtinGalois.RCt.IsAlgebraicRepresentationGL (W.comp (MonoidHom.inr _ _))) :
    ∃ (r : ℕ) (l₁ : Fin r → ArtinGalois.RCt.WeightWithModels E a) (l₂ : Fin r → ArtinGalois.RCt.WeightWithModels E b)
      (p : ∀ j, Matrix ((l₁ j).δ × (l₂ j).δ) δ ℂ) (s : ∀ j, Matrix δ ((l₁ j).δ × (l₂ j).δ) ℂ),
      ∑ j, s j * p j = 1 ∧ (∀ j, p j * s j = 1) ∧
      ∀ j (g : GLq E a × GLq E b),
        p j * W g = Matrix.kroneckerMap (· * ·)
          (Matrix.of ((l₁ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of ((l₂ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) * p j ∧
        W g * s j = s j * Matrix.kroneckerMap (· * ·)
          (Matrix.of ((l₁ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of ((l₂ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) := by
  obtain ⟨A0, m, P, hP, hWA⟩ := hA
  obtain ⟨B0, m', P', hP', hWB⟩ := hB
  replace hWA : ∀ γ, W.comp (MonoidHom.inl _ _) γ = A0 (emb γ) := hWA
  replace hWB : ∀ γ, W.comp (MonoidHom.inr _ _) γ = B0 (emb γ) := hWB
  have c1 : ∀ γ γ', A0 (emb γ) * B0 (emb γ') = B0 (emb γ') * A0 (emb γ) := fun γ γ' => by
    rw [← hWA, ← hWB]
    show W (γ, 1) * W (1, γ') = W (1, γ') * W (γ, 1)
    rw [← map_mul, ← map_mul]
    simp
  have c2 : ∀ x γ', A0 x * B0 (emb γ') = B0 (emb γ') * A0 x := fun x γ' =>
    comm_all A0 m P hP _ (fun γ => c1 γ γ') x
  have c3 : ∀ x y, A0 x * B0 y = B0 y * A0 x := fun x y =>
    (comm_all B0 m' P' hP' _ (fun γ' => (c2 x γ').symm) y).symm
  letI : DecidableEq (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E) := Classical.decEq _
  let ν := Fintype.equivFin δ
  obtain ⟨R1, p1, e1, w1⟩ := pol ν A0 m P hP hWA
  obtain ⟨R2, p2, e2, w2⟩ := pol ν B0 m' P' hP' hWB
  obtain ⟨R, C, C', h1, h2, eR, hR, hR2⟩ := unit_pair R1 R2 p1 p2 fun x y => by
    rw [e1, e2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, c3]
  let P0 := fun g : GLq E a × GLq E b => (ArtinGaloisProofs.TotallyComplexHighestWeight.pt g.1, ArtinGaloisProofs.TotallyComplexHighestWeight.pt g.2)
  have hW : ∀ g, W g = (C' * R (P0 g) * C).submatrix ν ν := fun g => by
    have e : C' * R (P0 g) * C = R1 (ArtinGaloisProofs.TotallyComplexHighestWeight.pt g.1) * R2 (ArtinGaloisProofs.TotallyComplexHighestWeight.pt g.2) := by
      rw [eR, ← Matrix.mul_assoc C', ← Matrix.mul_assoc C', h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [e, ← Matrix.submatrix_mul_equiv _ _ _ ν _, ← w1, ← w2]
    show W g = W (g.1, 1) * W (1, g.2)
    rw [← map_mul]
    simp
  let GoalSet : Set (Matrix δ δ ℂ) := {M | ∃ (l1 : ArtinGalois.RCt.WeightWithModels E a) (l2 : ArtinGalois.RCt.WeightWithModels E b)
    (p : Matrix (l1.δ × l2.δ) δ ℂ) (s : Matrix δ (l1.δ × l2.δ) ℂ), s * p = M ∧ p * s = 1 ∧
      ∀ g : GLq E a × GLq E b,
        p * W g = Matrix.kroneckerMap (· * ·)
          (Matrix.of (l1.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of (l2.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) * p ∧
        W g * s = s * Matrix.kroneckerMap (· * ·)
          (Matrix.of (l1.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of (l2.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2))}
  have piece : ∀ (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel a) (Y : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel b)
      (Z : Matrix (Fin (Fintype.card δ)) ((∀ t, Fin (X t).e) × (∀ t, Fin (Y t).e)) ℂ),
      Zᴴ * Z = 1 → (∀ z, R z * Z = Z * (tt X (Equiv.refl _) z.1 ⊗ₖ tt Y (Equiv.refl _) z.2)) →
      (∀ z, Zᴴ * R z = (tt X (Equiv.refl _) z.1 ⊗ₖ tt Y (Equiv.refl _) z.2) * Zᴴ) →
      (C' * (Z * Zᴴ) * C).submatrix ν ν ∈ GoalSet := by
    intro X Y Z q hr hl
    let ε := (ArtinGaloisProofs.TotallyComplexHighestWeight.eta X).prodCongr (ArtinGaloisProofs.TotallyComplexHighestWeight.eta Y)
    have te : ∀ g : GLq E a × GLq E b, Matrix.kroneckerMap (· * ·)
        (Matrix.of ((ArtinGaloisProofs.TotallyComplexHighestWeight.wOf X).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
        (Matrix.of ((ArtinGaloisProofs.TotallyComplexHighestWeight.wOf Y).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) =
        (tt X (Equiv.refl _) (P0 g).1 ⊗ₖ tt Y (Equiv.refl _) (P0 g).2).submatrix ε.symm ε.symm := fun g => by
      rw [ent_pt, ent_pt]
      rfl
    refine ⟨ArtinGaloisProofs.TotallyComplexHighestWeight.wOf X, ArtinGaloisProofs.TotallyComplexHighestWeight.wOf Y, (Zᴴ * C).submatrix ε.symm ν, (C' * Z).submatrix ν ε.symm, ?_, ?_,
      fun g => ⟨?_, ?_⟩⟩
    · rw [Matrix.submatrix_mul_equiv]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc C, h1, Matrix.one_mul, q,
        Matrix.submatrix_one_equiv]
    · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Zᴴ, h1, Matrix.mul_one, hl, Matrix.mul_assoc]
    · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h1, Matrix.one_mul, Matrix.mul_assoc, hr, ← Matrix.mul_assoc]
  let φ : WeilDeligneTheory.Mat (Fintype.card δ) ℂ →+ Matrix δ δ ℂ :=
    { toFun := fun M => (C' * M * C).submatrix ν ν
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.submatrix_add] }
  have φ1 : φ 1 = 1 := by
    show (C' * 1 * C).submatrix ν ν = 1
    rw [Matrix.mul_one, h2, Matrix.submatrix_one_equiv]
  have key : (1 : Matrix δ δ ℂ) ∈ AddSubmonoid.closure GoalSet := by
    rw [← φ1]
    refine cl_map φ ?_ (one_mem_tensor_decomposition _ _ _ R hR)
    rintro M ⟨X, k, S, Q, q, hr, hl, rfl⟩
    let c0 : ∀ t, Fin (X t).e := fun t => ⟨0, (X t).hw.2.1.1⟩
    let A : Matrix (Fin k) (Fin (Fintype.card δ)) ℂ := Qᴴ.submatrix (fun i => (c0, i)) id
    have eS : ∀ y, S y = A * R (1, y) * Aᴴ := fun y => by
      have e : Qᴴ * R (1, y) * Q = TensorProductModelMatrix X S (1, y) := by rw [hl, Matrix.mul_assoc, q, Matrix.mul_one]
      ext i j
      have t := congrFun (congrFun e (c0, i)) (c0, j)
      simp only [TensorProductModelMatrix, kroneckerMap_apply, tt, of_apply, Equiv.refl_apply, Pi.one_apply, map_one, Matrix.one_apply_eq,
        Finset.prod_const_one, one_mul] at t
      rw [← t]
      simp [A, Matrix.mul_apply]
    let S2 : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin b) ℂ) × Unit →* WeilDeligneTheory.Mat k ℂ := S.comp (MonoidHom.fst _ _)
    have gS : Ok id S2 := ⟨fun τ => alg_cmp (ξ := (R.comp (MonoidHom.inr _ _)).comp (sg τ))
      (ξ' := (S2.comp (MonoidHom.inl _ _)).comp (sg τ)) A Aᴴ (fun g => eS _) (hR2 τ), fun z => by
        show S (st z.1) = (S z.1)ᴴ
        have e : R (1, st z.1) = (R (1, z.1))ᴴ := by
          rw [← hR.2]
          exact congrArg R (Prod.ext (funext fun t => conjTransposeInv_one.symm) rfl)
        rw [eS, eS, e]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]⟩
    let f : WeilDeligneTheory.Mat k ℂ →+ WeilDeligneTheory.Mat (Fintype.card δ) ℂ :=
      { toFun := fun M => Q * ((1 : Matrix (∀ t, Fin (X t).e) (∀ t, Fin (X t).e) ℂ) ⊗ₖ M) * Qᴴ
        map_zero' := by simp
        map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add] }
    have f1 : f 1 = Q * Qᴴ := by
      show Q * ((1 : Matrix (∀ t, Fin (X t).e) (∀ t, Fin (X t).e) ℂ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Qᴴ = _
      rw [one_kronecker_one, Matrix.mul_one]
    rw [← f1]
    refine cl_map (φ.comp f) ?_ (one_mem_tensor_decomposition _ _ _ S2 gS)
    rintro N ⟨Y, k', S', Q', q', hr', hl', rfl⟩
    let col : Fin k' → Matrix (Fin k) (∀ t, Fin (Y t).e) ℂ := fun i => Q'.submatrix id fun u => (u, i)
    have eN : Q' * Q'ᴴ = ∑ i, col i * (col i)ᴴ := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, col, submatrix_apply, conjTranspose_apply,
        id_eq]
      exact Finset.sum_comm
    rw [eN, map_sum]
    refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ?_
    have kp : ∀ y, TensorProductModelMatrix Y S' (y, ()) = tt Y (Equiv.refl _) y ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ) := fun y => by
      simp only [TensorProductModelMatrix]
      rw [show (() : Unit) = 1 from rfl, map_one]
    have cr : ∀ y, S y * col i = col i * tt Y (Equiv.refl _) y := fun y => by
      ext u v
      have t := congrFun (congrFun (hr' (y, ())) u) (v, i)
      rw [kp] at t
      simpa [S2, col, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using t
    have cl : ∀ y, (col i)ᴴ * S y = tt Y (Equiv.refl _) y * (col i)ᴴ := fun y => by
      ext v u
      have t := congrFun (congrFun (hl' (y, ())) (v, i)) u
      rw [kp] at t
      simpa [S2, col, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using t
    have cq : (col i)ᴴ * col i = 1 := by
      ext u v
      have t := congrFun (congrFun q' (u, i)) (v, i)
      simpa [col, Matrix.mul_apply, Matrix.one_apply] using t
    let Z := Q * ((1 : Matrix (∀ t, Fin (X t).e) (∀ t, Fin (X t).e) ℂ) ⊗ₖ col i)
    have eZ : Z * Zᴴ = f (col i * (col i)ᴴ) := by
      show _ = Q * ((1 : Matrix (∀ t, Fin (X t).e) (∀ t, Fin (X t).e) ℂ) ⊗ₖ (col i * (col i)ᴴ)) * Qᴴ
      simp only [Z, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Q, ← mul_kronecker_mul, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply, ← eZ]
    refine piece X Y Z ?_ (fun z => ?_) fun z => ?_
    · simp only [Z, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, q, Matrix.one_mul, ← mul_kronecker_mul, cq, Matrix.one_mul,
        one_kronecker_one]
    · simp only [Z]
      rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, Matrix.mul_assoc, TensorProductModelMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, cr,
        Matrix.one_mul, Matrix.mul_one]
    · simp only [Z, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, TensorProductModelMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul,
        cl, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨L, hL, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure key
  have hj : ∀ j : Fin L.length, L.get j ∈ GoalSet := fun j => hL _ (List.get_mem _ _)
  choose l1 l2 p s hsp hps hint using hj
  refine ⟨L.length, l1, l2, p, s, ?_, hps, hint⟩
  simp only [hsp]
  rw [← List.sum_ofFn, List.ofFn_get, hsum]

end ArtinAllFieldsLemmas.ProductGLRepDecomposition

theorem ArtinAllFieldsProofs.P3_11.algRepSumOuterTensor_holds : ArtinAllFieldsProofs.P3_11.AlgRepSumOuterTensor := by
  unfold ArtinAllFieldsProofs.P3_11.AlgRepSumOuterTensor
  intro E _ _ a b δ _ _ W hA hB
  exact ArtinAllFieldsLemmas.ProductGLRepDecomposition.main a b δ W hA hB

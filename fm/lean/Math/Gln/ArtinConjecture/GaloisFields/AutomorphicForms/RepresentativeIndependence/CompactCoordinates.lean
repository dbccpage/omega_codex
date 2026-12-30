import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.LieAlgebraDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem expand {ι' L W : Type} [Fintype ι'] [LinearOrder ι'] [AddCommGroup L] [Module ℂ L] [AddCommGroup W]
    [Module ℂ W] {k : ℕ} (f : L [⋀^Fin k]→ₗ[ℂ] W) (v : ι' → L) (c : Fin k → ι' → ℂ) :
    f (fun m => ∑ i, c m i • v i) = ∑ P : {P : Finset ι' // P.card = k},
      (Matrix.of fun l m => c m (P.1.orderEmbOfFin P.2 l)).det • f (fun m => v (P.1.orderEmbOfFin P.2 m)) := by
  change f.toMultilinearMap (fun m => ∑ i, c m i • v i) = _
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, Matrix.det_apply', Finset.sum_smul]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : {P : Finset ι' // P.card = k} × Equiv.Perm (Fin k) =>
    fun m => p.1.1.orderEmbOfFin p.1.2 (p.2 m)) ?_ _ _ ?_ ?_
  · rintro ⟨⟨P, hP⟩, p⟩ ⟨⟨Q, hQ⟩, q⟩ h
    have hPQ : P = Q := by
      rw [← Finset.coe_inj, ← Finset.range_orderEmbOfFin P hP, ← Finset.range_orderEmbOfFin Q hQ]
      ext x; constructor
      · rintro ⟨a, rfl⟩
        exact ⟨q (p.symm a), by simpa using (congrFun h (p.symm a)).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨p (q.symm a), by simpa using congrFun h (q.symm a)⟩
    subst hPQ
    exact Prod.ext rfl (Equiv.ext fun m => (P.orderEmbOfFin hP).injective (congrFun h m))
  · intro s hs
    refine smul_eq_zero_of_right _ ?_
    by_contra hne
    have hinj : Function.Injective s := fun a b e => by
      by_contra hab
      exact hne (f.map_eq_zero_of_eq _ (congrArg v e) hab)
    have hP : (Finset.univ.image s).card = k := by simp [Finset.card_image_of_injective _ hinj]
    refine hs ?_
    have hm : ∀ m, ∃ l, (Finset.univ.image s).orderEmbOfFin hP l = s m := fun m => by
      have : s m ∈ Set.range ((Finset.univ.image s).orderEmbOfFin hP) := by
        rw [Finset.range_orderEmbOfFin]; simp
      exact this
    choose p hp using hm
    have pinj : Function.Injective p := fun a b e => hinj (by rw [← hp a, ← hp b, e])
    exact ⟨⟨⟨_, hP⟩, Equiv.ofBijective p (Finite.injective_iff_bijective.1 pinj)⟩, funext hp⟩
  · rintro ⟨⟨P, hP⟩, p⟩
    have hp := f.map_perm (fun m => v (P.orderEmbOfFin hP m)) p
    change _ = (∏ m, c m (P.orderEmbOfFin hP (p m))) • f (fun m => v (P.orderEmbOfFin hP (p m)))
    rw [show (fun m => v (P.orderEmbOfFin hP (p m))) = (fun m => v (P.orderEmbOfFin hP m)) ∘ p from rfl, hp]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simp [e]

section geo
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

def MatrixInEmbeddingCoordinate (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (b : Bool) (X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ :=
  (if b then X else X.map (starRingEnd ℂ)).submatrix (finCongr M.hN) (finCongr M.hN)

theorem Yf_apply_eq_ite_of_sign (hY : IsBasisVectorTransport j M ι Yf) (sg : (D.K →+* ℂ) → Bool)
    (hsg : ∀ g (ι' : D.K →+* ℂ), Phi D j ι' → ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j ι' (ι (g, 1))) =
      if sg ι' then g (plQ ι') else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g (plQ ι')))
    (l : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) (a : Sy.ιP (M.n + 1)) (ι' : D.K →+* ℂ) (hp : Phi D j ι') :
    Yf (toLex ⟨l, a⟩) ι' = if plQ (D := D) ι' = l then MatrixInEmbeddingCoordinate M (sg ι') (Sy.HermitianBasisMatrix₂ a) else 0 := by
  let r : Matrix (Fin D.N) (Fin D.N) ℂ ≃ₐ[ℂ] Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN)
  let H : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ := if plQ (D := D) ι' = l then
    (if sg ι' then Sy.HermitianBasisMatrix₂ a else (Sy.HermitianBasisMatrix₂ a).map (starRingEnd ℂ)) else 0
  have key : r (Yf (toLex ⟨l, a⟩) ι') = H := by
    refine ArtinGaloisProofs.CartanDecompositionInjectivity.exp_inj fun t => ?_
    have h1 := hsg ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t) ι' hp
    rw [(hY (toLex ⟨l, a⟩) t).1] at h1
    have h2 := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => (u : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)) h1
    have hs := (Classical.epsilon_spec (ArtinGaloisProofs.CochainHeckeDifferential.ex_exists D j (t • Y1 D j (Yf (toLex ⟨l, a⟩))))).2 ι'
    change r (twistedInfiniteCoordinate D j ι' (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at h2
    change (twistedInfiniteCoordinate D j ι' (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at hs
    replace hs := hs.trans (congrArg NormedSpace.exp (ArtinGaloisProofs.CartanDecompositionInjectivity.rl_smul_Y1_Yf_eq_smul_Yf hY (toLex ⟨l, a⟩) t hp))
    rw [hs] at h2
    have hc : Continuous r := r.toLinearMap.continuous_of_finiteDimensional
    have hm : r (NormedSpace.exp (t • Yf (toLex ⟨l, a⟩) ι')) = NormedSpace.exp (t • r (Yf (toLex ⟨l, a⟩) ι')) := by
      refine (NormedSpace.map_exp r hc _).trans (congrArg NormedSpace.exp ?_)
      exact r.toLinearMap.map_smul_of_tower t _
    rw [← hm, h2]
    erw [ArtinGaloisProofs.DeterminantTwistForms.exp_basisVector_eq_mulSingle_matrixExp]
    simp only [H]
    by_cases hl : plQ (D := D) ι' = l
    · subst hl
      simp only [if_true]
      rw [show (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) (plQ (D := D) ι')) (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ a) t) (plQ (D := D) ι') = AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ a) t from
        Pi.mulSingle_eq_same (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) _ _]
      cases sg ι'
      · simp only [Bool.false_eq_true, if_false, if_true]
        rw [ArtinGaloisProofs.DeterminantTwistForms.matrixExp_map_conj, AutomorphicRepresentationsGL.Loc.expG_val]
        rfl
      · simp only [if_true]
        rw [AutomorphicRepresentationsGL.Loc.expG_val]
        rfl
    · rw [show (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) (l : AutomorphicRepresentationsGL.CP D.K)) (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ a) t) (plQ (D := D) ι') = 1 from
        Pi.mulSingle_eq_of_ne (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (M.n + 1)) ℂ) hl _]
      simp [hl, NormedSpace.exp_zero]
  have e : Yf (toLex ⟨l, a⟩) ι' = H.submatrix (finCongr M.hN) (finCongr M.hN) := by
    rw [← key]; ext x y; simp [r, Matrix.reindexAlgEquiv, Matrix.reindex_apply]
  rw [e]
  simp only [H, MatrixInEmbeddingCoordinate]
  split_ifs <;> simp

theorem Lp_mul (b : Bool) (X Y : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : MatrixInEmbeddingCoordinate M b (X * Y) = MatrixInEmbeddingCoordinate M b X * MatrixInEmbeddingCoordinate M b Y := by
  unfold MatrixInEmbeddingCoordinate
  rw [Matrix.submatrix_mul_equiv]
  cases b <;> simp [Matrix.map_mul]

theorem Lp_one (b : Bool) : MatrixInEmbeddingCoordinate M b 1 = 1 := by
  unfold MatrixInEmbeddingCoordinate
  cases b <;> simp

theorem Lp_star (b : Bool) (X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : MatrixInEmbeddingCoordinate M b Xᴴ = (MatrixInEmbeddingCoordinate M b X)ᴴ := by
  unfold MatrixInEmbeddingCoordinate
  cases b <;> ext x y <;> simp

theorem Lp_add (b : Bool) (X Y : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : MatrixInEmbeddingCoordinate M b (X + Y) = MatrixInEmbeddingCoordinate M b X + MatrixInEmbeddingCoordinate M b Y := by
  unfold MatrixInEmbeddingCoordinate
  cases b <;> ext x y <;> simp

theorem Lp_smul (b : Bool) (r : ℝ) (X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) : MatrixInEmbeddingCoordinate M b (r • X) = r • MatrixInEmbeddingCoordinate M b X := by
  unfold MatrixInEmbeddingCoordinate
  cases b <;> ext x y <;> simp [Complex.real_smul, mul_comm]

theorem Lp_sum {α : Type} (b : Bool) (s : Finset α) (F : α → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) :
    MatrixInEmbeddingCoordinate M b (∑ i ∈ s, F i) = ∑ i ∈ s, MatrixInEmbeddingCoordinate M b (F i) := by
  induction s using Finset.induction_on with
  | empty => ext x y; cases b <;> simp [MatrixInEmbeddingCoordinate]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Lp_add, ih]

theorem cG_symm_val (g : GL (Fin D.N) ℂ) (G' : GL (Fin (M.n + 1)) ℂ) (h : ArtinGalois.HarmonicCochainModel.cG M.hN ℂ g = G') :
    (g : Matrix (Fin D.N) (Fin D.N) ℂ) = (G' : Matrix _ _ ℂ).submatrix (finCongr M.hN) (finCongr M.hN) := by
  subst h
  ext x y
  simp [ArtinGalois.HarmonicCochainModel.cG, Matrix.reindexAlgEquiv, Matrix.reindex_apply]

theorem kap_spec (hI : IsStandardIdentification j M ι) (hY : IsBasisVectorTransport j M ι Yf) {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n}
    (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    InUnitaryCompactSubgroup D (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k) ∧ ∀ i, ad D (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k) (Yf i) =
      ∑ l, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k l i : ℝ) : ℂ) • Yf l := by
  obtain ⟨sg, hsg⟩ := hI.inf
  set κ := ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k with hκ
  let kq : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := k
  have hkp : ∀ p : AutomorphicRepresentationsGL.CP D.K, kq p ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (M.n + 1)) := fun p =>
    (UnitaryBaseChange.SP.mem_productMaximalCompact (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => complexGLSymmetricSpace (M.n + 1))).1 hk p
  have hu : ∀ p, (kq p).val * ((kq p).val)ᴴ = 1 := fun p => by
    rw [← UnitaryBaseChange.Sy.inv_val_eq_conjTranspose_of_unitary (hkp p)]; exact (kq p).mul_inv
  have hv : ∀ τ, Phi D j τ → (κ τ).val = MatrixInEmbeddingCoordinate M (sg τ) (kq (plQ τ)).val := fun τ hp => by
    refine (cG_symm_val _ _ (hsg k τ hp)).trans ?_
    rw [MatrixInEmbeddingCoordinate]
    cases sg τ <;> rfl
  have hvu : ∀ τ, Phi D j τ → (κ τ).val * ((κ τ).val)ᴴ = 1 := fun τ hp => by
    rw [hv τ hp, ← Lp_star, ← Lp_mul, hu, Lp_one]
  have hiv : ∀ τ, Phi D j τ → ((κ τ)⁻¹).val = ((κ τ).val)ᴴ := fun τ hp =>
    (Matrix.inv_eq_right_inv (hvu τ hp) ▸ (Matrix.coe_units_inv (κ τ)))
  have hcj : ∀ τ, Phi D j τ → κ (cj D τ) = κ τ := fun τ hp => by
    show twistedInfiniteCoordinate D j (cj D τ) _ = twistedInfiniteCoordinate D j τ _
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_cj_eq_thGL_map_conj D j τ _ rfl hp, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom]
    refine Units.ext ?_
    show ((((Matrix.GeneralLinearGroup.map (starRingEnd ℂ)) (κ τ))⁻¹ : GL (Fin D.N) ℂ) : Matrix _ _ ℂ)ᵀ = (κ τ).val
    rw [← map_inv]
    show (((κ τ)⁻¹).val.map (starRingEnd ℂ))ᵀ = _
    rw [hiv τ hp]
    ext x y; simp
  have hcc := ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution D
  have hall : ∀ τ, κ (cj D τ) = κ τ ∧ ((κ τ).val)ᴴ * (κ τ).val = 1 := by
    intro τ
    by_cases hp : Phi D j τ
    · exact ⟨hcj τ hp, mul_eq_one_comm.1 (hvu τ hp)⟩
    · have hq := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hp
      have e := hcj _ hq
      rw [hcc] at e
      exact ⟨e.symm, by rw [e]; exact mul_eq_one_comm.1 (hvu _ hq)⟩
  refine ⟨fun τ => ⟨(hall τ).1, ?_⟩, fun i => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']; exact (hall τ).2
  obtain ⟨p, a, rfl⟩ : ∃ p a, i = toLex ⟨p, a⟩ := ⟨(ofLex i).1, (ofLex i).2, rfl⟩
  have main : ∀ τ, Phi D j τ → (κ τ).val * Yf (toLex ⟨p, a⟩) τ * ((κ τ).val)ᴴ =
      ∑ l, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k l (toLex ⟨p, a⟩) : ℝ) : ℂ) • Yf l τ := by
    intro τ hp
    rw [← (toLex : _ ≃ ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n).sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single p
      (fun q hq => Finset.sum_eq_zero fun b _ => smul_eq_zero_of_left (by
        rw [Complex.ofReal_eq_zero]
        exact Matrix.blockDiagonal'_apply_ne (fun i => (complexGLSymmetricSpace (M.n + 1)).adp (k i)) b a hq) _)]
    simp only [Yf_apply_eq_ite_of_sign hY sg hsg _ _ τ hp]
    by_cases hl : plQ (D := D) τ = p
    · subst hl
      simp only [if_true]
      rw [hv τ hp, ← Lp_star, ← Lp_mul, ← Lp_mul, ← UnitaryBaseChange.Sy.inv_val_eq_conjTranspose_of_unitary (hkp _)]
      have e : (kq (plQ τ)).val * Sy.HermitianBasisMatrix₂ a * ((kq (plQ τ))⁻¹).val = ∑ b, Sy.adp (kq (plQ τ)) b a • Sy.HermitianBasisMatrix₂ b := by
        have e1 := UnitaryBaseChange.Sy.mul_hermitianBasis_eq_adjoint (hkp (plQ (D := D) τ)) a
        rw [e1, mul_assoc, Units.mul_inv, mul_one]
      refine (congrArg (MatrixInEmbeddingCoordinate M (sg τ)) e).trans ?_
      rw [Lp_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Lp_smul, ← Complex.coe_smul]
      congr 2
      exact (Matrix.blockDiagonal'_apply_eq (fun i => (complexGLSymmetricSpace (M.n + 1)).adp (k i)) (plQ (D := D) τ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) b a).symm
    · simp [hl]
  funext τ
  show (κ τ).val * Yf (toLex ⟨p, a⟩) τ * ((κ τ)⁻¹).val = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  by_cases hp : Phi D j τ
  · rw [hiv τ hp]; exact main τ hp
  · have hq := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hp
    have hy : ∀ l, Yf l τ = -(Yf l (cj D τ))ᴴ := fun l => by
      have h := ArtinGaloisProofs.CartanDecompositionInjectivity.conjTranspose_Yf_conj_eq_neg hY l hq
      rw [hcc] at h
      rw [← neg_eq_iff_eq_neg.2 h, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    have e := hcj _ hq
    rw [hcc] at e
    rw [e, hiv _ hq, hy, Matrix.mul_neg, Matrix.neg_mul]
    have hm := congrArg Matrix.conjTranspose (main _ hq)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← mul_assoc] at hm
    rw [hm, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hy l, smul_neg, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

end geo
end ArtinGaloisProofs.WedgeCentralDirection

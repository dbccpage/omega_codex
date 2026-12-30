import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.CharacterDerivative
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section det
variable {B : Base} {D : Datum B} {n : ℕ}

theorem exp_basisVector_eq_mulSingle_matrixExp (p : AutomorphicRepresentationsGL.CP D.K) (q : Sy.ιP (n + 1)) (t : ℝ) :
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).Y (toLex ⟨p, q⟩)) t =
      MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) := by
  refine (Sym.pi_ex_Y _ _ _ _ _ _ _).trans ?_
  funext i
  by_cases h : i = p
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact (Pi.mulSingle_eq_same (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) i _).symm
  · rw [Pi.mulSingle_eq_of_ne h]
    exact (Pi.mulSingle_eq_of_ne (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) h _).symm

theorem ideleNorm_mul₂ (a b : AutomorphicRepresentationsGL.IdeleGroup₃ D.K) : AutomorphicRepresentationsGL.abI (a * b) = AutomorphicRepresentationsGL.abI a * AutomorphicRepresentationsGL.abI b := AutomorphicRepresentationsGL.ideleNorm_mul₃ a b

theorem norm_det_matrixExp_of_isHermitian {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : Hᴴ = H) (t : ℝ) :
    ‖(AutomorphicRepresentationsGL.matrixExpGL H t).val.det‖ = Real.exp (t * H.trace.re) := by
  obtain ⟨U, d, eH, etr⟩ := herm_diag hH
  rw [← etr, Complex.ofReal_re, eH, AutomorphicRepresentationsGL.Loc.expG_conj, matrixExp_diagonal]
  simp only [Units.val_mul, Matrix.det_mul, dh_val_eq_diagonal, Matrix.det_diagonal, eu, Units.val_mk0]
  rw [mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul, norm_prod, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun a _ => by simp [Complex.norm_exp]

theorem norm_det_sw (i : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K n).I) (g : GL (Fin (n + 1)) ℂ) :
    ‖(ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 D.K n) i g).val.det‖ = ‖g.val.det‖ := by
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  split_ifs
  · rfl
  · show ‖(g.val.map (starRingEnd ℂ)).det‖ = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.norm_conj]

theorem ideleNorm_det_mulSingle_matrixExp (p : AutomorphicRepresentationsGL.CP D.K) {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hH : Hᴴ = H) (t : ℝ) :
    AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K n).symm (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t), 1))) =
      Real.exp (2 * (t * H.trace.re)) := by
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  have e2 : (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K n).symm (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t), 1))).2 = 1 := by
    show Matrix.GeneralLinearGroup.det (UnitaryTraceFormula.e0 D.K (n + 1) 1) = 1
    rw [map_one, map_one]
  rw [e2, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one,
    Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)), one_mul]
  let A := ArtinGalois.ArchimedeanStandardDatum.A0 D.K n
  refine (Finset.prod_eq_single (ArtinGalois.ArchimedeanStandardDatum.wI A p) (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · show ‖(ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A (ArtinGalois.ArchimedeanStandardDatum.ix A w) ((1 : GL (Fin (n + 1)) ℂ)⁻¹ *
      (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t)) (ArtinGalois.ArchimedeanStandardDatum.ix A w) * 1)).val.det‖ ^ 2 = 1
    have : ArtinGalois.ArchimedeanStandardDatum.ix A w ≠ p := fun h => hw (h ▸ (ArtinGalois.ArchimedeanStandardDatum.indexedPlace_placeIndex A w).symm)
    rw [norm_det_sw, inv_one, one_mul, mul_one,
      show (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t)) (ArtinGalois.ArchimedeanStandardDatum.ix A w) = 1 from
        Pi.mulSingle_eq_of_ne (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) this _]
    simp
  · show ‖(ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A (ArtinGalois.ArchimedeanStandardDatum.ix A (ArtinGalois.ArchimedeanStandardDatum.wI A p)) ((1 : GL (Fin (n + 1)) ℂ)⁻¹ *
      (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t)) (ArtinGalois.ArchimedeanStandardDatum.ix A (ArtinGalois.ArchimedeanStandardDatum.wI A p)) * 1)).val.det‖ ^ 2 = _
    have hk : (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t))
        (ArtinGalois.ArchimedeanStandardDatum.ix A (ArtinGalois.ArchimedeanStandardDatum.wI A p)) = AutomorphicRepresentationsGL.matrixExpGL H t :=
      (congrArg (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL H t)) (ArtinGalois.ArchimedeanStandardDatum.placeIndex_indexedPlace A p)).trans
        (Pi.mulSingle_eq_same (M := fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p _)
    rw [norm_det_sw, inv_one, one_mul, mul_one, hk, norm_det_matrixExp_of_isHermitian hH, ← Real.exp_nat_mul]
    norm_num

def determinantNormTwist₃ (s : ℝ) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K n × AutomorphicCohomology.GfN D.K n) : ℂ :=
  (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K n).symm x))) ^ s : ℝ) : ℂ)

theorem tw_deriv (s : ℝ) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K n × AutomorphicCohomology.GfN D.K n) (p : AutomorphicRepresentationsGL.CP D.K) (q : Sy.ιP (n + 1)) :
    HasDerivAt (fun t : ℝ => determinantNormTwist₃ s (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).Y (toLex ⟨p, q⟩)) t, x.2))
      (((2 * s : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace * determinantNormTwist₃ s x) 0 := by
  have hH := Sy.hermitian_conjTranspose_Yv q
  set τr := (Sy.HermitianBasisMatrix₂ q).trace.re with hτ
  have hτ' : (Sy.HermitianBasisMatrix₂ q).trace = (τr : ℂ) := by
    obtain ⟨U, d, -, etr⟩ := herm_diag hH
    rw [hτ, ← etr]; simp
  have e : ∀ t : ℝ, determinantNormTwist₃ s (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).Y (toLex ⟨p, q⟩)) t, x.2) =
      (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K n).symm x))) ^ s * Real.exp (2 * s * τr * t) : ℝ) : ℂ) := by
    intro t
    have : (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K n).Y (toLex ⟨p, q⟩)) t, x.2) =
        x * (((MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP D.K => GL (Fin (n + 1)) ℂ) p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K n), (1 : AutomorphicCohomology.GfN D.K n)) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K n × AutomorphicCohomology.GfN D.K n) := by
      rw [exp_basisVector_eq_mulSingle_matrixExp]; exact Prod.ext rfl (mul_one x.2).symm
    rw [this, determinantNormTwist₃, map_mul, AutomorphicRepresentationsGL.adelicDet_mul, ideleNorm_mul₂, ideleNorm_det_mulSingle_matrixExp p hH, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (Real.exp_pos _).le,
      ← Real.exp_mul, ← hτ]
    congr 3; ring
  rw [funext e]
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * s * τr)).exp).const_mul
    ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K n).symm x))) ^ s)).ofReal_comp
  simp only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] at h
  refine h.congr_deriv ?_
  rw [hτ', determinantNormTwist₃]; push_cast; ring

end det

section geo
variable {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ}

theorem anti (Z : ComplexLieAlgebraCoordinates D) (h2 : Y2 D j Z = 0) (hh : ∀ τ (h : Phi D j τ), (Matrix.of (Y1 D j Z ⟨τ, h⟩))ᴴ = Matrix.of (Y1 D j Z ⟨τ, h⟩)) :
    (fun τ => rl D j (Y1 D j Z) τ) = Z ∧ ∀ τ, Z (cj D τ) = -(Z τ) := by
  have hz : (fun τ => rl D j (Y1 D j Z) τ) = Z := by
    have := ArtinGaloisProofs.DeRhamAugmentation₂.real_add_I_smul_imag_eq D j Z
    rw [h2] at this
    have h0 : (fun τ => rl D j (0 : RealLieAlgebraCoordinates D j) τ) = 0 := funext fun τ => ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_zero D j τ
    rw [h0, smul_zero, add_zero] at this
    exact this
  refine ⟨hz, fun τ => ?_⟩
  rw [← hz]
  by_cases h : Phi D j τ
  · have hn : ¬ Phi D j (cj D τ) := fun h' => ArtinGaloisProofs.DeRhamAugmentation₂.not_both D j τ h h'
    have key : ∀ (c : D.K →+* ℂ) (hc : Phi D j c), c = τ → Matrix.of (Y1 D j Z ⟨c, hc⟩) = Matrix.of (Y1 D j Z ⟨τ, h⟩) := by
      intro c hc e; subst e; rfl
    show rl D j _ (cj D τ) = -(rl D j _ τ)
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rl_of_not_phi_eq_neg_conjTranspose D j _ _ hn, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ _ h, key _ _ (ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution D τ), hh]
  · show rl D j _ (cj D τ) = -(rl D j _ τ)
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rl_of_not_phi_eq_neg_conjTranspose D j _ _ h, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ _ (ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ h), hh, neg_neg]

theorem pair_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) (ω : Om D j ρi U k)
    (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (hX : ∀ m τ, X m (cj D τ) = -(X m τ)) (x : RamanujanSelberg.G D.K D.N) :
    chevalleyEilenbergPairTerm D k (ω : Alt D V k) X x = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs
    · rw [ω.2.1 _ ⟨0, fun τ => ?_⟩]
      · simp
      · simp only [Fin.cons_zero, complexLieBracket, hX, neg_mul, mul_neg, neg_neg]
    · rfl

theorem ex_inj (Y Y' : RealLieAlgebraCoordinates D j) (h : ∀ t : ℝ, ex D j (t • Y) = ex D j (t • Y')) : Y = Y' := by
  funext τ a b
  have e : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • Matrix.of (Y τ)) = NormedSpace.exp ((t : ℂ) • Matrix.of (Y' τ)) := by
    intro t
    have := congrArg (fun g => (ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom D j τ.1 g).val) (h t)
    simp only [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ _ τ.2] at this
    have hs : ∀ Z : RealLieAlgebraCoordinates D j, Matrix.of ((t • Z) τ) = (t : ℂ) • Matrix.of (Z τ) := fun Z => by
      ext c d
      simp [Complex.real_smul]
    rw [← hs, ← hs]
    exact this
  have d : ∀ A : Matrix (Fin D.N) (Fin D.N) ℂ, HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • A) a b) (A a b) 0 := by
    intro A
    have h1 := AutomorphicRepresentationsGL.Loc.exp_deriv A 0 a b
    rw [AutomorphicRepresentationsGL.Loc.expG_zero, Units.val_one, one_mul] at h1
    exact h1
  exact (d (Matrix.of (Y τ))).unique ((d (Matrix.of (Y' τ))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrFun (congrFun (e t) a) b))

end geo
end ArtinGaloisProofs.DeterminantTwistForms
end

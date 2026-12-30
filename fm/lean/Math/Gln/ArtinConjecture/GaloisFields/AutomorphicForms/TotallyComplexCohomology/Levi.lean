import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.LeviLemmas
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_step
open AutomorphicCohomology
section sat
open AutomorphicCohomology.HeckeIdealAction
theorem leviSatakeAction_of (hI : LocalSatakeStatements.CosetAlgebraInjective) (hL : LocSatG) : LeviSatakeCompatible := by
  intro E _ S m a b φ A B p hm hp hφ hA hBl hBr
  classical
  let ι := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype
  let π := MonoidAlgebra.mapDomainAlgHom ℂ ℂ p
  let P : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a → Prop := fun h => ∀ w ∈ S, localComponentGL w h.1 = 1
  have hPm : ∀ x y, P x → P y → P (x * y) := fun x y hx hy w hw => by
    simp only [Subgroup.coe_mul, map_mul, hx w hw, hy w hw, mul_one]
  have key : ∀ {u v w : MonoidAlgebra ℂ (GLa E a × GLa E b)},
      u - w ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal →
      v - w ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal →
      u - v ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal :=
    fun h1 h2 => by simpa using sub_mem h1 h2
  have gen : ∀ n : {v : Pl E // v ∉ S} × Fin (a + b), ∃ x : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a),
      (∀ h, x.coeff h ≠ 0 → P h) ∧ ι x - A.op (MvPolynomial.X n) ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
      π x - B.op (φ (MvPolynomial.X n)) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
    rintro ⟨v, k⟩
    obtain ⟨x, hs, hd, hsat⟩ := hL E v.1 m a b k (hm v.1 v.2)
    refine ⟨x, fun h hh w hw => hs h hh w (fun e => v.2 (e ▸ hw)), ?_, ?_⟩
    · have h2 := hA (v, k)
      have e : ι x - A.op (MvPolynomial.X (v, k)) = (MonoidAlgebra.mapDomain (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype x -
          ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (a + b))) (UnitaryTraceFormula.tk v.1 (a + b) (k.val + 1))) -
          (A.op (MvPolynomial.X (v, k)) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (a + b))) (UnitaryTraceFormula.tk v.1 (a + b) (k.val + 1))) := by
        simp [ι]
      rw [e]; exact sub_mem hd h2
    · have h3 := hsat p hp
      rw [hφ v k]
      refine key h3 (act_sum B _ _ _ fun q hq => ?_)
      rw [← MvPolynomial.algebraMap_eq]
      refine act_smul B _ (act_mul B ?_ ?_)
      · by_cases hc : 1 ≤ q.1 ∧ q.1 ≤ a
        · rw [dif_pos hc, if_pos hc]
          have := hBl v ⟨q.1 - 1, by omega⟩
          simp only [Nat.sub_add_cancel hc.1] at this
          exact this
        · rw [dif_neg hc, if_neg hc]; exact act_one B
      · by_cases hc : 1 ≤ q.2 ∧ q.2 ≤ b
        · rw [dif_pos hc, if_pos hc]
          have := hBr v ⟨q.2 - 1, by omega⟩
          simp only [Nat.sub_add_cancel hc.1] at this
          exact this
        · rw [dif_neg hc, if_neg hc]; exact act_one B
  have ex : ∀ s, ∃ y : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a),
      (∀ h, y.coeff h ≠ 0 → P h) ∧ ι y - A.op s ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
      π y - B.op (φ s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap ℂ _ c, ?_, ?_, ?_⟩
      · intro h hh w hw
        have : h = 1 := by
          by_contra hne
          apply hh
          simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single, Ne.symm hne]
        simp [this]
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq]
        simpa using (principalLevel₂ (E := E) (a + b) m).ideal.neg_mem (A.alg c)
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simpa using (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal.neg_mem (B.alg c)
    | add s t hs ht =>
      obtain ⟨y, h1, h2, h3⟩ := hs
      obtain ⟨z, k1, k2, k3⟩ := ht
      refine ⟨y + z, ?_, ?_, ?_⟩
      · intro h hh
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hh
        by_cases hy : y.coeff h = 0
        · rw [hy, zero_add] at hh; exact k1 h hh
        · exact h1 h hy
      · rw [map_add]
        have e : ι y + ι z - A.op (s + t) = (ι y - A.op s) + (ι z - A.op t) + -(A.op (s + t) - (A.op s + A.op t)) := by abel
        rw [e]; exact add_mem (add_mem h2 k2) (neg_mem (A.add s t))
      · rw [map_add, map_add]
        have e : π y + π z - B.op (φ s + φ t) = (π y - B.op (φ s)) + (π z - B.op (φ t)) +
          -(B.op (φ s + φ t) - (B.op (φ s) + B.op (φ t))) := by abel
        rw [e]; exact add_mem (add_mem h3 k3) (neg_mem (B.add _ _))
    | mul_X s n hs =>
      obtain ⟨y, h1, h2, h3⟩ := hs
      obtain ⟨x, g1, g2, g3⟩ := gen n
      refine ⟨y * x, suppMul P hPm y x h1 g1, ?_, ?_⟩
      · rw [map_mul]
        have e : ι y * ι x - A.op (s * MvPolynomial.X n) = -(A.op (s * MvPolynomial.X n) - A.op s * A.op (MvPolynomial.X n)) +
          (ι y * ι x - A.op s * A.op (MvPolynomial.X n)) := by abel
        rw [e]
        exact add_mem (neg_mem (A.mul _ _)) (cong _ h2 g2 (hecke_of _ g2 (A.mem _)))
      · rw [map_mul, map_mul]
        have e : π y * π x - B.op (φ s * φ (MvPolynomial.X n)) = -(B.op (φ s * φ (MvPolynomial.X n)) -
          B.op (φ s) * B.op (φ (MvPolynomial.X n))) + (π y * π x - B.op (φ s) * B.op (φ (MvPolynomial.X n))) := by abel
        rw [e]
        exact add_mem (neg_mem (B.mul _ _)) (cong _ h3 g3 (hecke_of _ g3 (B.mem _)))
  choose y hy using ex
  have inj : ∀ z, ι z ∈ (principalLevel₂ (E := E) (a + b) m).ideal → z ∈ (Level.triv ℂ (ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m)).ideal :=
    fun z hz => hI _ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (principalLevel₂ (E := E) (a + b) m).K z hz
  have mapQ : ∀ z, z ∈ (Level.triv ℂ (ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m)).ideal → ι z ∈ (principalLevel₂ (E := E) (a + b) m).ideal :=
    fun z hz => mapDomainAlgHom_mem_trivLevel_ideal _ _ (principalLevel₂ (E := E) (a + b) m).K (fun k hk => hk) hz
  have heck : ∀ s, ι (y s) ∈ (principalLevel₂ (E := E) (a + b) m).hecke := fun s => hecke_of _ (hy s).2.1 (A.mem s)
  refine ⟨{ op := y, mem := ?_, add := ?_, mul := ?_, alg := ?_ }, ?_, ?_⟩
  · intro s
    rw [mem_hecke]
    intro z hz
    apply inj
    rw [map_mul]
    exact mem_hecke.1 (heck s) _ (mapQ z hz)
  · intro s t
    apply inj
    rw [map_sub, map_add]
    have e : ι (y (s + t)) - (ι (y s) + ι (y t)) = (ι (y (s + t)) - A.op (s + t)) + (A.op (s + t) - (A.op s + A.op t)) -
      (ι (y s) - A.op s) - (ι (y t) - A.op t) := by abel
    rw [e]
    exact sub_mem (sub_mem (add_mem (hy _).2.1 (A.add s t)) (hy s).2.1) (hy t).2.1
  · intro s t
    apply inj
    rw [map_sub, map_mul]
    have e : ι (y (s * t)) - ι (y s) * ι (y t) = (ι (y (s * t)) - A.op (s * t)) + (A.op (s * t) - A.op s * A.op t) -
      (ι (y s) * ι (y t) - A.op s * A.op t) := by abel
    rw [e]
    exact sub_mem (add_mem (hy _).2.1 (A.mul s t)) (cong _ (hy s).2.1 (hy t).2.1 (heck t))
  · intro c
    apply inj
    rw [map_sub, AlgHom.commutes]
    have e : ι (y (algebraMap ℂ _ c)) - algebraMap ℂ _ c = (ι (y (algebraMap ℂ _ c)) - A.op (algebraMap ℂ _ c)) +
      (A.op (algebraMap ℂ _ c) - algebraMap ℂ _ c) := by abel
    rw [e]
    exact add_mem (hy _).2.1 (A.alg c)
  · intro s
    refine ⟨y s, by simp, ?_, fun h hh w hw => (hy s).1 h hh w hw⟩
    simpa [ι] using (principalLevel₂ (E := E) (a + b) m).ideal.neg_mem (hy s).2.1
  · intro s
    simpa [π] using (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal.neg_mem (hy s).2.2
end sat
section str
open AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.BlockCoordinateBases AutomorphicCohomology.BlockAdjointAction AutomorphicCohomology.UnipotentCoordinateConjugation AutomorphicCohomology.UnipotentPolynomialAction AutomorphicCohomology.AdelicUnipotentLattice AutomorphicCohomology.UnipotentRadicalAssembly
theorem unipotentTranslationsFiniteSupport_of (hL : UnipotentRadicalStructureProof.BoundedSubgroupIsLattice) (hA : LeviAdjointLevel) (hG : UnipotentRadicalStructureProof.AlgebraicInEachFactor) : LeviStratumFinite := by
  intro E _ a b σ m δ _ _ W ι p hm hW hι hp
  letI : DecidableEq (E →+* ℂ) := Classical.decEq _
  obtain rfl := p_eq p hp
  obtain ⟨R, e₀, P, hR, hWR⟩ := hW
  obtain ⟨V', hV1, hV2⟩ := exists_inverse_Vm E
  obtain ⟨hA1, hS, hO⟩ := hA E
  let d := Fintype.card ((Fin a × Fin b) × I0 E)
  let e : Fin d ≃ (Fin a × Fin b) × I0 E := (Fintype.equivFin _).symm
  have h1 := Pn_mul_Pm e hV1
  have h2 := Pm_mul_Pn e hV2
  obtain ⟨⟨e₁, P₁, hP₁⟩, e₂, P₂, hP₂⟩ := hG (E →+* ℂ) (Fin d) δ a b R e₀ P (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 hR
  have hWs : ∀ x : GL (Fin a) E × standardParabolic E b σ, W (parabolicLeviSection x).1 = R fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ) := by
    intro x
    rw [hWR, parabolicLeviSection_val]
    congr 1
    funext τ
    exact map_blockDiagonalGL τ _ _
  refine ⟨Fin d, inferInstance, inferInstance, piQ, parabolicLeviSection, (adF e).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype),
    fun n k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ), UnipotentTranslation e R, (LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp ((embeddingPointsGL a).prodMap (embeddingPointsGL b)), ?_, ?_, ?_, ?_⟩
  · exact
    { sec := leviQuotient_parabolicLeviSection
      cmp := fun q => by
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.castAdd b i) (Fin.castAdd b j) = _
          rw [hι]
          rfl
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.natAdd a i) (Fin.natAdd a j) = _
          rw [hι]
          rfl
      surj := fun z => ⟨⟨blockDiagonalGL a b z, blockDiagonalGL_mem_maximalParabolic z.1 z.2⟩, leviProjection_blockDiagonalGL _ z.1 z.2 rfl⟩
      add := fun n n' => by
        funext k
        simp only [Xof_mul, map_add, Pi.add_apply, Rat.cast_add]
      inj := fun n n' h => Xof_inj ((MatrixRationalCoordinates e).injective (funext fun k => Rat.cast_injective (α := ℝ) (congrFun h k)))
      cj := fun q n n' h => by
        have := adF_vec e ((piQ q).1, (piQ q).2.1) (Xof n)
        change (fun k => ((MatrixRationalCoordinates e (Xof n') k : ℚ) : ℝ)) = adF e ((piQ q).1, (piQ q).2.1) *ᵥ (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [this, Xof_conj q n n' h]
        rfl
      lat := fun g => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact lat_of e hL m ι hι g N N' hN hN' hO hh
      dense := fun g x hx => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact dense_of m ι hι g N hN hS (fun Y => (hh Y).1) x hx
      act := fun n => by
        change W n.1.1 = UnipotentTranslation e R (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [hWR, ker_eq n, UnipotentTranslation]
        congr 1
        funext τ
        rw [map_unipotentBlock, Zy_Ph_eq_map]
      hom := Uy_add_eq_mul e R
      eqv := fun x y => by
        change W (parabolicLeviSection x).1 * _ = UnipotentTranslation e R (adF e (x.1, x.2.1) *ᵥ y) * W (parabolicLeviSection x).1
        rw [hWs]
        exact blkD_mul_Uy_eq_Uy_adF_mulVec_mul e R (x.1, x.2.1) y
      pol := exists_mvPolynomial_eval_eq_Uy_entry e R e₀ P hR }
  · intro x
    have hc : UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose = LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose) := by
      have h3 := cAd_eq e h2 (x.1⁻¹, x.2.1⁻¹)
      simp only [map_inv] at h3
      rw [h3, ← Matrix.transpose_map]
      exact (UnitaryBaseChange.Lam_map Complex.ofRealHom _).symm
    change Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose) (R fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ)) =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose)) (W (parabolicLeviSection x).1)
    rw [hWs, hc]
  · refine ⟨(LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inl _ _), e₁, P₁, hP₁, fun γ => ?_⟩
    change LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, embeddingPointsGL b 1) = LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, 1)
    rw [map_one]
  · refine ⟨(LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inr _ _), e₂, P₂, hP₂, fun γ => ?_⟩
    change LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a 1, embeddingPointsGL b γ) = LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (1, embeddingPointsGL b γ)
    rw [map_one]
end str
section lev
open AutomorphicCohomology.ParabolicLevelStatements
theorem levi_of (hR : ResAct) (h1 : LeviProjectionExists) (h2 : LeviEmbeddingExists) (h3 : LeviCohomologyIso) (h4 : LeviSatakeCompatible) (h5 : LeviProjectionLevelImage) (h6 : LeviStratumFinite) : LeviG := by
  intro hC hP E _ S m a b σ φ A B δ _ _ W hm hS hA hW hBl hBr
  obtain ⟨p, hp⟩ := h1 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b
  obtain ⟨ι, hι⟩ := h2 E a b σ
  obtain ⟨a₁, hy, hsat⟩ := h4 E S m a b φ A B p hm hp hS hA hBl hBr
  obtain ⟨κ, _, _, π, sec, ad, u, U, W', hab, hW', hl, hr⟩ := h6 E a b σ m δ W ι p (S.finite_toSet.subset fun v hv => by by_contra h; exact hv (hm v h)) hW hι hp
  refine ⟨Finset κ × δ, inferInstance, inferInstance, W', hl, hr, fun t n hkill x => ?_⟩
  have hPol := hP (TS S (a + b)) (RefinedParabolic E a b σ) (GLq E a × standardParabolic E b σ) (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (GLa E a × GLa E b) κ δ ι
    ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U
    (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)) a₁
  rw [h5 E a b m p hp] at hPol
  have hk : ∀ x : coefficientCohomology a₁ (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ι n, t ^ (n + 1) • x = 0 := by
    refine hPol (actComp B φ) t n hab hW' (fun s => hsat s) ?_
    intro k hk y
    obtain ⟨e, he⟩ := hR ℂ (TS S (a + b)) (MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) _ _ _ _
      (actComp B φ) B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) k
    apply e.injective
    rw [he t (φ t) (by simp [actComp]) y, map_zero]
    exact hkill k hk (e y)
  exact h3 hC E S m a b σ A a₁ ι δ W hm hι hy (t ^ (n + 1)) n hk x
end lev
theorem levi : LeviG :=
  levi_of resAct_holds RationalParabolicEmbedding.lvProj lvIota lvCoh (leviSatakeAction_of RetractionInjectivity.cosetAlgebraInjective_holds locSat) leviLevelImage_holds₂
    (unipotentTranslationsFiniteSupport_of RationalSubgroupLattice.lvLat leviAdjointLevel_holds FactorwiseAlgebraicity.algebraicInEachFactor_holds)
end ArtinGaloisProofs.t5_step

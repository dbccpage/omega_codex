import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.TwistedActionContinuity

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def senConnectionAddHom (Y : leafFunctionData S L) {R : ℕ} (T C C' : Matrix (Fin R) (Fin R) S.PS) :
    (Fin (R + R) → S.PS) →+ (Fin (R + R) → S.PS) where
  toFun := senBlockConnection (⇑Y.ds) Y.sF T C C'
  map_zero' := by
    have h : (fun i => Y.ds ((0 : Fin (R + R) → S.PS) i)) = 0 := by
      funext i; simp
    simp only [senBlockConnection, h, Matrix.mulVec_zero, add_zero]
  map_add' := by
    intro v w
    have h : (fun i => Y.ds ((v + w) i)) = (fun i => Y.ds (v i)) + (fun i => Y.ds (w i)) := by
      funext i; simp
    simp only [senBlockConnection, h, Matrix.mulVec_add]
    abel

def twistedActionAddHom (D : senModuleData S L Y)
    (hadd : ∀ (σ : G) (f g : S.PS), Y.act σ (f + g) = Y.act σ f + Y.act σ g) (σ : G) :
    (Fin (D.R + D.R) → S.PS) →+ (Fin (D.R + D.R) → S.PS) where
  toFun := senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ)
  map_zero' := by
    have h0 : Y.act σ 0 = 0 := (addMonoidHomOfAdditive (Y.act σ) (hadd σ)).map_zero
    have h : (fun i => Y.act σ ((0 : Fin (D.R + D.R) → S.PS) i)) = 0 := by
      funext i; simp [h0]
    simp only [senBlockSemilinearAction, h, Matrix.mulVec_zero]
  map_add' := by
    intro v w
    have h : (fun i => Y.act σ ((v + w) i)) =
        (fun i => Y.act σ (v i)) + (fun i => Y.act σ (w i)) := by
      funext i; simp [hadd]
    simp only [senBlockSemilinearAction, h, Matrix.mulVec_add]

def senLeafBundle (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (hCC' : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hIC : senQuadraticRelation Y.sF D.T C) (hIIC : senDerivativeRelation Y.sF (⇑Y.ds) D.T C C')
    (hidem : senBlockIdempotent Y.sF D.T C * senBlockIdempotent Y.sF D.T C = senBlockIdempotent Y.sF D.T C)
    (htr : (senBlockIdempotent Y.sF D.T C).trace = (D.R : S.PS))
    (hGa : connectionPreservesSections Y) (hrho : twistedCocycleProperties D) (hA : isGaussBoundedSeriesAction Y) (hDs : leafDerivationBounded Y)
    (la0 : ℝ) (hla : ∀ la : ℝ, la0 < la → ∀ r ∈ admissibleNormRadii Cp p,
      ∀ w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r, ∃ K : ℝ, ∀ k : ℕ,
        vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] w) ≤ K * la ^ k) :
    leafBundle S L Y where
  H := D.H
  H_open := D.H_open
  B :=
    { n := D.R + D.R
      m := D.R
      e := fun _ => senBlockIdempotent Y.sF D.T C
      e_mem := fun r hr i j =>
        reindex_fromBlocks_entry_mem_subring _ _ _ _ _ (D.T_mem r hr)
          (fun a b => by
            rw [Matrix.smul_apply, smul_eq_mul]
            exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (Y.leafCoord_mem r hr) (one_matrix_entry_mem_subring _ a b))
          (fun a b => (hCC' r hr a b).1)
          (fun a b => by
            rw [Matrix.sub_apply]
            exact (tateAlgebraEqualRadius Cp S.g r).sub_mem (one_matrix_entry_mem_subring _ a b) (D.T_mem r hr a b)) i j
      e_idem := fun _ _ => hidem
      e_rank := fun _ _ => htr
      idempotent_compat := fun _ _ _ _ _ => ⟨hidem, hidem⟩
      na := senConnectionAddHom Y D.T C C'
      connectionMem := fun r hr w hw =>
        hGa D.R D.T C C' (fun r hr i j => ⟨D.T_mem r hr i j, (hCC' r hr i j).1, (hCC' r hr i j).2⟩)
          hIC hIIC r hr w hw
      nabla_leibniz := fun r hr f hf w hw => by
        have hw2 : (senBlockIdempotent Y.sF D.T C).mulVec w = w := hw.2
        show senBlockConnection (⇑Y.ds) Y.sF D.T C C' (f • w) = Y.ds f • w + f • senBlockConnection (⇑Y.ds) Y.sF D.T C C' w
        have hd : (fun i => Y.ds ((f • w) i)) = Y.ds f • w + f • (fun i => Y.ds (w i)) := by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Derivation.leibniz]
          ring
        simp only [senBlockConnection]
        rw [hd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hw2,
          smul_add]
        abel
      ρ := fun σ => twistedActionAddHom D hA.1 σ
      ρ_mem := fun r hr σ w hw =>
        ((hrho C C' hCC' hIC hIIC).2.2 r hr σ σ.2 w hw).1
      ρ_one := fun r hr w hw => by
        show senBlockSemilinearAction (Y.act ((1 : D.H) : G)) (twistedCocycleMatrix D ((1 : D.H) : G)) w = w
        rw [OneMemClass.coe_one, (hrho C C' hCC' hIC hIIC).1, senBlockSemilinearAction, Matrix.one_mulVec]
        funext i
        exact hA.2.2.1 (w i)
      ρ_mul := fun r hr σ τ w hw => by
        show senBlockSemilinearAction (Y.act ((σ * τ : D.H) : G)) (twistedCocycleMatrix D ((σ * τ : D.H) : G)) w =
          senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) (senBlockSemilinearAction (Y.act τ) (twistedCocycleMatrix D τ) w)
        rw [Subgroup.coe_mul, (hrho C C' hCC' hIC hIIC).2.1 σ σ.2 τ τ.2]
        simp only [senBlockSemilinearAction]
        rw [map_mulVec_of_map_add_of_map_mul (Y.act σ) (hA.1 σ) (hA.2.1 σ), Matrix.mulVec_mulVec]
        congr 1
        funext i
        exact hA.2.2.2.1 σ τ (w i)
      ρ_semi := fun r hr σ f hf w hw => by
        show senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) (f • w) =
          Y.act σ f • senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w
        have h : (fun i => Y.act σ ((f • w) i)) = Y.act σ f • (fun i => Y.act σ (w i)) := by
          funext i
          simp [hA.2.1]
        simp only [senBlockSemilinearAction]
        rw [h, Matrix.mulVec_smul]
      ρ_bdd := fun r hr σ => by
        have hr0 := (radii_pos' hr).1
        obtain ⟨c, hc0, hc⟩ := exists_bound_polyradiusGaussNorm_entry r (twistedCocycleMatrix D σ)
        refine ⟨c, fun w hw => ?_⟩
        have hx : ∀ i, Y.act σ (w i) ∈ tateAlgebraEqualRadius Cp S.g r :=
          fun i => (hA.2.2.2.2.1 r hr σ (w i) (hw.1 i)).1
        have hxV : vectorGaussNorm r (fun i => Y.act σ (w i)) ≤ vectorGaussNorm r w :=
          vectorGaussNorm_le_of_forall_le₄ (vectorGaussNorm_nonneg₄ r w) fun i =>
            (hA.2.2.2.2.1 r hr σ (w i) (hw.1 i)).2.trans (gauss_le_vnorm r w i)
        show vectorGaussNorm r (senBlockSemilinearAction (Y.act σ) (twistedCocycleMatrix D σ) w) ≤ c * vectorGaussNorm r w
        exact (vnorm_mulVec_le hr0 (twistedCocycleMatrix_mem_tateAlgebra D hDs hr σ.2) hc0 hc hx).trans
          (mul_le_mul_of_nonneg_left hxV hc0)
      ρ_cont := fun r hr w hw ε hε => by
        have h := eventually_vectorGaussNorm_twistedAction_sub_le D hA hDs hr hw.1 hε
        have ht : Tendsto (fun σ : D.H => (σ : G)) (𝓝 1) (𝓝 1) := by
          simpa using (continuous_subtype_val (p := fun σ : G => σ ∈ D.H)).tendsto (1 : D.H)
        filter_upwards [ht.eventually h] with σ hσ
        exact hσ σ.2
      v := fun σ => chiInvScalar S σ
      rho_nabla := fun r hr σ w hw => ((hrho C C' hCC' hIC hIIC).2.2 r hr σ σ.2 w hw).2 }
  v_eq := fun _ => rfl
  la0 := la0
  bound := fun la hl r hr w hw => hla la hl r hr w hw

theorem senLeafBundle_realizes (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (hCC' : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r)
    (hIC : senQuadraticRelation Y.sF D.T C) (hIIC : senDerivativeRelation Y.sF (⇑Y.ds) D.T C C')
    (hidem : senBlockIdempotent Y.sF D.T C * senBlockIdempotent Y.sF D.T C = senBlockIdempotent Y.sF D.T C)
    (htr : (senBlockIdempotent Y.sF D.T C).trace = (D.R : S.PS))
    (hGa : connectionPreservesSections Y) (hrho : twistedCocycleProperties D) (hA : isGaussBoundedSeriesAction Y) (hDs : leafDerivationBounded Y)
    (la0 : ℝ) (hla : ∀ la : ℝ, la0 < la → ∀ r ∈ admissibleNormRadii Cp p,
      ∀ w ∈ idempotentBundleSections (senBlockIdempotent Y.sF D.T C) r, ∃ K : ℝ, ∀ k : ℕ,
        vectorGaussNorm r ((senBlockConnection (⇑Y.ds) Y.sF D.T C C')^[k] w) ≤ K * la ^ k) :
    leafBundleRealizesSenData D C C'
      (senLeafBundle D C C' hCC' hIC hIIC hidem htr hGa hrho hA hDs la0 hla) :=
  ⟨rfl, rfl, Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem exists_leafBundle_realizesSenData (D : senModuleData S L Y) (hW : W4Norm S) (hI : firstQuotientExists D)
    (hII : secondQuotientExists D) (heA : idempotentTraceIdentities) (hGa : connectionPreservesSections Y) (hrho : twistedCocycleProperties D)
    (hbd : connectionIterateBound D) (hA : isGaussBoundedSeriesAction Y) (hDs : leafDerivationBounded Y) :
    ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS,
      (∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      senQuadraticRelation Y.sF D.T C ∧ senDerivativeRelation Y.sF (⇑Y.ds) D.T C C' ∧
      ∃ N : leafBundle S L Y, leafBundleRealizesSenData D C C' N := by
  obtain ⟨C, hC, hIC⟩ := hI hW
  obtain ⟨C', hC', hIIC⟩ := hII hW C hC hIC
  have hCC' : ∀ r ∈ admissibleNormRadii Cp p, ∀ i j, C i j ∈ tateAlgebraEqualRadius Cp S.g r ∧ C' i j ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun r hr i j => ⟨hC r hr i j, hC' r hr i j⟩
  have hsF : Y.sF ≠ 0 := by
    intro h
    have h1 := Y.leafDeriv_leafCoord
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have : IsDomain S.PS := NoZeroDivisors.to_isDomain _
  obtain ⟨-, hidem, htr⟩ := heA S.PS D.R Y.sF D.T C hsF hIC
  obtain ⟨la0, hla⟩ := hbd hW C C' hCC' hIC hIIC
  exact ⟨C, C', hCC', hIC, hIIC, _,
    senLeafBundle_realizes D C C' hCC' hIC hIIC hidem htr hGa hrho hA hDs la0 hla⟩

end

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

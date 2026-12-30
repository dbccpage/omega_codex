import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.LocalVectors
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN ForallGeneralLinearData VectorStatementTotallyComplex loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicModuleConstituents
attribute [local instance] loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
set_option maxHeartbeats 800000 in
theorem pure_vec (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) {Pi : Cusp E (Fin (n + 1))}
    (z : ∀ w, (Pi.loc w).Y) (hz : ∀ w, z w ≠ 0 ∧ ∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g (z w) = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z w)
    {N} (hN : IsIrreducibleSubrepresentation u.M N) (hLJ : HasLocalIntertwiners u Pi N) :
    ∃ Y ∈ N, Y ≠ 0 ∧ IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y ∧ ∀ w r (s : ℂ), (Pi.loc w).π.asAlgebraHom r (z w) = s • z w →
      u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) r) Y = s • Y := by
  obtain ⟨J, -, hK, hJS⟩ := hL.prod
  obtain ⟨J', -, hJS', hχ⟩ := hL.ker
  have sp := split_of_hasLocalIntertwiners u hN hLJ
  have hs : ∀ w, LocallySymmetricDeRham.LevelFixedVectors.Irr (Pi.loc w).π := fun w => (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1.2.2
  obtain ⟨Y₀, hY₀, Y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  have hU : (e0 E (n + 1)).symm ⁻¹' {h | u.M.π h Y₀ = Y₀} ∈ 𝓝 (1 : SimpleTraceFormula.GF E (n + 1)) :=
    ((u.harm.hm.1 Y₀).preimage (e0 E (n + 1)).symm.continuous).mem_nhds (by simp)
  obtain ⟨S₁, V, hV, hSV⟩ := u.d.hS.nhd _ hU
  let S₀ : Finset (Pl E) := S₁ ∪ S
  have hS₀ : ∀ w, w ∉ S₀ → w ∉ S := fun w h h' => h (Finset.mem_union_right _ h')
  have comm : ∀ a w, a ≠ w → ∀ (g : GLv (Fin (n + 1)) a) (g' : GLv (Fin (n + 1)) w), inc a g * inc w g' = inc w g' * inc a g := fun a w h g g' =>
    ((spl' u.d w).comm g' (inc a g) (cpt_inc_ne h.symm g)).symm
  obtain ⟨Y, YN, h1, h2⟩ := LocallySymmetricDeRham.LevelFixedVectors.tensor (τ := LocA.invariantSubrepresentation₂ u.M N hN.2.1) (j := fun w => inc w) (σ := fun w => (Pi.loc w).π) (u₀ := z)
    comm hs sp (fun w => (hz w).1) S₀ (Y₀ := ⟨Y₀, hY₀⟩) (fun e => Y0 (congrArg Subtype.val e))
  have tail : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → u.M.π x Y.1 = Y.1 := fun x a b => by
    refine congrArg Subtype.val (h2 x (fun w hw g => ((spl' u.d w).comm g x (a w hw)).symm) (Subtype.ext ?_))
    have := hSV (e0 E (n + 1) x) (fun v hv => ?_) fun v _ => b v
    · have h' : u.M.π x Y₀ = Y₀ := by simpa using this
      exact h'
    · show cpt v x ∈ V v
      rw [a v (Finset.mem_union_left _ hv)]
      exact mem_of_mem_nhds (hV v)
  have zfix : ∀ w, w ∉ S₀ → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), (Pi.loc w).π k (z w) = z w := fun w hw k hk => by
    have a1 : localToAdelicGL w k ∈ L.K := by
      rw [hK]; exact loc_mem (J := J) (by rw [hJS w (hS₀ w hw)]; exact hk)
    have a2 : L.χ ⟨localToAdelicGL w k, a1⟩ = 1 := hχ ⟨_, a1⟩ (loc_mem (J := J') (by rw [hJS' w (hS₀ w hw)]; exact hk))
    rw [(hz w).2 k a1, a2]; simp
  have pr : ∀ w, LocallySymmetricDeRham.LevelFixedVectors.IsPureVectorAt (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (fun w => inc w) (fun w => (Pi.loc w).π) z w Y := fun w => by
    by_cases hw : w ∈ S₀
    · exact h1 w hw
    · refine line (sp w) (K := SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (fun k hk => Subtype.ext (tail _ (fun v hv => ?_) fun v => ?_)) fun u' hu' => ?_
      · exact cpt_inc_ne (show v ≠ w from fun e => hw (e ▸ hv)) k
      · by_cases e : v = w
        · subst e; rwa [cpt_inc]
        · rw [cpt_inc_ne e]; exact one_mem _
      · exact UnitaryBaseChange.UQ.sph_line (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1 (z w) u' (hz w).1 (zfix w hw) hu'
  have memF : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fun x a b => by
    have memJ : ∀ J'' : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), (∀ w ∉ S, J'' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → eN E n x ∈ prodGL J'' := fun J'' h =>
      Subgroup.mem_iInf.2 fun v => by
        show cpt v x ∈ J'' v
        by_cases hv : v ∈ S₀
        · rw [a v hv]; exact one_mem _
        · rw [h v (hS₀ v hv)]; exact b v
    have hxK : x ∈ (pulledBackGeneralLinearLevel L).K := by
      show eN E n x ∈ L.K
      rw [hK]; exact memJ J hJS
    refine ⟨hxK, ?_⟩
    have e : (pulledBackGeneralLinearLevel L).χ ⟨x, hxK⟩ = 1 := hχ ⟨eN E n x, hxK⟩ (memJ J' hJS')
    rw [e, tail x a b]; simp
  have lfm : ∀ x, x ∈ (pulledBackGeneralLinearLevel L).K → ∀ v, inc v (cpt v x) ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fun x hx v => by
    have hx' : eN E n x ∈ prodGL J := by
      have h : eN E n x ∈ L.K := hx
      rw [hK] at h; exact h
    have hJv : cpt v x ∈ J v := Subgroup.mem_iInf.1 hx' v
    have hloc : localToAdelicGL v (cpt v x) ∈ L.K := by rw [hK]; exact loc_mem hJv
    refine ⟨inc_mem hloc, ?_⟩
    rw [chi_inc hloc]
    obtain ⟨ψ, a1, b1⟩ := pr v
    have := a1 (cpt v x) (z v)
    rw [(hz v).2 _ hloc, map_smul, b1] at this
    exact (congrArg Subtype.val this).symm
  refine ⟨Y.1, Y.2, fun e => YN (Subtype.ext e), fun x => ?_, fun w r s e => ?_⟩
  · have fin := Filter.eventually_cofinite.1 (u.d.hS.ae (e0 E (n + 1) x.1))
    obtain ⟨h, e⟩ : x.1 ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fix_all _ S₀ memF (S₀ ∪ fin.toFinset) x.1 (fun v _ => lfm x.1 x.2 v) fun v hv => by
      simp only [Finset.mem_union, not_or] at hv
      exact ⟨fun h => (hv.1 h).elim, by simpa using hv.2⟩
    exact e
  · obtain ⟨ψ, a1, b1⟩ := pr w
    have := alg_eqv (τ := u.M.π) (j := inc w) (σ := (Pi.loc w).π) (f := N.subtype ∘ₗ ψ) (fun g x => congrArg Subtype.val (a1 g x)) r (z w)
    rw [e, map_smul] at this
    simp only [LinearMap.comp_apply, b1, Submodule.subtype_apply] at this
    exact this.symm
end ArtinGaloisProofs.HarmonicModuleConstituents

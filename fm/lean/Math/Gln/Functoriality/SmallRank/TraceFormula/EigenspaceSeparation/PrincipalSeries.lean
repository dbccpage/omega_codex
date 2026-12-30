import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.GeneralisedEigenspaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.GeneralisedEigenspaceDimension
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SeC
open AdelicMatching InertHeckeOperators UnitaryBaseChange.UnitaryDescentAscent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem gl_ps {w : Pl E} (hw : w ∉ Z.SB) (x) : Z.gl hw (psH Z hw x) = x := Units.ext ((Z.ψ w hw).apply_symm_apply _)
theorem ps_gl {w : Pl E} (hw : w ∉ Z.SB) (x) : psH Z hw (Z.gl hw x) = x := Units.ext ((Z.ψ w hw).symm_apply_apply _)
theorem level_local_finite_doubleCoset (L : FrameLevel₂ Z) (w : Pl E) : Fin' (L.Jw w) := fun t => doubleCoset_cosets_finite (L.op w).1
  ((Z.K_cpt w).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (L.op w).1) (L.op w).2) t
theorem tyG {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSemisimpleRepresentation₂ M) (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ) (N N' : Submodule ℂ M.Y)
    (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (e : Cl M N' = Cl M N) (h : ∀ w ∈ S, IsSplitLocalComponent₂ M N w (ρ w)) :
    ∀ w ∈ S, IsSplitLocalComponent₂ M N' w (ρ w) := fun w hw => by
  obtain ⟨a, b, j, j0, jN, hj⟩ := h w hw
  obtain ⟨f, q, f0, fN⟩ := exists_equivariant_comp_ne_zero_of_same_class hM hN hN' e j0 jN
  exact ⟨a, b, f ∘ₗ j, f0, fN, fun g hg y => by rw [LinearMap.comp_apply, hj g hg, q]; rfl⟩
theorem tyH {M : Rp (FiniteAdelicUnits₃ E 𝔅)} (hM : IsSemisimpleRepresentation₂ M) (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ) (N N' : Submodule ℂ M.Y)
    (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (e : Cl M N' = Cl M N) (h : ∀ w ∈ S, IsUnitsLocalComponent M N w (ρ w)) :
    ∀ w ∈ S, IsUnitsLocalComponent M N' w (ρ w) := fun w hw => by
  obtain ⟨a, b, j, j0, jN, hj⟩ := h w hw
  obtain ⟨f, q, f0, fN⟩ := exists_equivariant_comp_ne_zero_of_same_class hM hN hN' e j0 jN
  exact ⟨a, b, f ∘ₗ j, f0, fN, fun g hg y => by rw [LinearMap.comp_apply, hj g hg, q]; rfl⟩
theorem good_ps {w : Pl E} (hw : w ∉ Z.SB) {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (h : ρ.Good) : (rs ρ (psH Z hw)).Good :=
  ⟨fun y => (h.1 y).preimage (Continuous.units_map _ (LocC.psi_symm_cont Z w hw)), h.2.1,
    fun X hX => h.2.2 X fun g y hy => ps_gl hw g ▸ hX (Z.gl hw g) y hy⟩
theorem fin_iso {G Γ : Type} [Group G] [Group Γ] {J : Subgroup G} {φ : Γ →* G} {ψ : G →* Γ} (h1 : ∀ x, ψ (φ x) = x)
    (hJ : Fin' J) : Fin' (J.comap φ) := fun g => by
  refine Set.Finite.of_finite_image (f := Quotient.map' φ fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; simpa using h) ((hJ (φ g)).subset ?_) ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨φ u, hu, by rw [← map_mul]; rfl⟩
  · rintro ⟨a⟩ - ⟨b⟩ - h
    have : (φ a)⁻¹ * φ b ∈ J := QuotientGroup.eq.1 h
    exact QuotientGroup.eq.2 (show φ (a⁻¹ * b) ∈ J by simpa using this)
end UnitaryBaseChange.SeC
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators UnitaryBaseChange.SeC
theorem core : SeparationProjectorNonvanishing := by
  intro hS hAM hLM hM hSE sco hP hNZ tri cone E _ _ _ n 𝔅 _ _ _ _ _ A Z hE hn hn' W u c MG MH I a₀ hId huW hu hu' L Λ χ hΛ hχ
    hLu S ρ huS hcS hρ hcu
  obtain ⟨-, hstar, hLGH, hLGG, lgH, lgG, -, hUH, hUG, -⟩ := hS E 𝔅 (2 * n + 1) A (by omega)
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := AdelicMatching.isClosed_unitary_of_continuous_star hstar
  have fG : Fin' L.U := finG hcl
  have fH : Fin' L.J := finite_dc_level
  have oU : IsOpen (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := (level_isOpen_and_isCompact L).1.preimage continuous_subtype_val
  have cU : IsCompact (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (level_isOpen_and_isCompact L).2
  have htG : ∀ x ∈ Λ, ((prW u).comp (UnitarySubgroupOfUnits _).subtype) (nF x) = 1 := fun x hx =>
    mem_trivialAtSplitPlaces_iff.1 (nF_mem_trivialAtSplitPlaces hM hE hn (hΛ.ok hx)) u hu'
  refine ⟨fun a ha => ?_, ⟨?_, stable_genEigenspace_heckeOp (placeFactor_splitUnitary L hu') fG (level_local_finite_doubleCoset L u) htG,
    stable_genEigenspace_heckeOp (placeFactor_localAlgebra L u) fH (level_local_finite_doubleCoset L u) fun x hx => hΛ.spl x hx u hu'⟩, fun N hN ne ty => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hΛ.ne
    obtain ⟨τ, ok, pG, pH⟩ := hP hS hAM hLM hM sco E n 𝔅 A Z hE hn W u c MG MH hId.hG hId.hH huW hu L hLu
      (fun v hv => ⟨_, hΛ.kind x₀ hx₀ v hv⟩) S ρ huS hcS hρ hcu a ha
    let μG : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅) := Measure.haar
    let μH : Measure (FiniteAdelicUnits₃ E 𝔅) := Measure.haar
    have hG : μG.IsHaarMeasure := inferInstance
    have hH : μH.IsHaarMeasure := inferInstance
    have : SimpleTraceFormula.IsTwoSidedHaarMeasure μG := hUG μG hG (hId.uG μG hG)
    have : SimpleTraceFormula.IsTwoSidedHaarMeasure μH := (hUH μH hH (hId.uH μH hH)).1
    have vG : (μG.real L.U : ℂ) ≠ 0 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne oU cU
    have vH : (μH.real L.J : ℂ) ≠ 0 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne (level_isOpen_and_isCompact L).1 (level_isOpen_and_isCompact L).2
    have e := hSE hS hAM hLM hM E n 𝔅 A Z hE hn hn' W u c MG MH I a₀ hId μG μH hG hH L Λ χ hΛ hχ τ ok
    refine ⟨(μG.real L.U : ℂ)⁻¹ • SimpleTraceFormula.opR μG MG τ.f₀, (μH.real L.J : ℂ)⁻¹ • SimpleTraceFormula.opR μH MH τ.φ₀, fun N hN y hy => ?_,
      fun N hN y hy => ?_, ?_⟩
    · rw [LinearMap.smul_apply, pG μG hG (hId.uG μG hG) (iS Z hu' (psH Z hu (SymplecticTransfer.tμ _ u a)))
        (fun w h h' => prW_iS_of_ne Z hu' _ h h') (by rw [prW_iS, gl_ps]) N hN y ⟨hy.1, gen_le fG hy.2⟩, hk_eq fG]
      split_ifs <;> simp [smul_smul, vG, -Complex.coe_smul]
    · rw [LinearMap.smul_apply, pH μH hH (hId.uH μH hH) (Z.inc u (psH Z hu (SymplecticTransfer.tμ _ u a)))
        (fun w h => Z.inc_ne _ _ _ h) (by rw [Z.inc_self, gl_ps]) N hN y ⟨hy.1, gen_le fH hy.2⟩, hk_eq fH]
      split_ifs <;> simp [smul_smul, vH, -Complex.coe_smul]
    · rw [mul_smul_comm, trOn_smul' _ (inv_ne_zero vG), trOn_smul' _ (inv_ne_zero vH)]
      field_simp
      linear_combination e
  · exact gen_tw fH (θM _) θθ (fun g hg => HeckeInvolutiveTwist.J_star L hg) (fun g y => LinearMap.congr_fun (hId.int g) y)
      fun x hx => ⟨hΛ.st x hx, (hχ x hx).2.1⟩
  · have sG := ss lgG hId.hG
    have := finiteDimensional_fx_of_admissible hId.hG.2.1 oU
    obtain ⟨C, σ, m, q1, q2, q3⟩ := gnz (χ := χ) (Q := Rp.Good) (placeFactor_splitUnitary L hu') fG (level_local_finite_doubleCoset L u) htG sG (tyG sG S ρ) (fun N hN => by
      obtain ⟨σ, ⟨a, b, j, j0, jN, hj⟩, ad⟩ := (((loc hS E n 𝔅 A Z hE hn).1 MG N hId.hG hN).1 u hu').1
      refine ⟨σ, ⟨a, b⟩, ⟨b, fun T hT => LocalHarmonicAnalysis.schur_adm ad b T hT⟩, finiteDimensional_fx_of_admissible ad (L.op u).1, j, fun s y => ?_, j0, jN⟩
      have := hj (iS Z hu' s) (fun w h h' => prW_iS_of_ne Z hu' _ h h') y
      rwa [prW_iS] at this) hN ne ty
    have eI : (L.Jw u).comap (psH Z hu) = AutomorphicRepresentationsGL.Iw u _ := by
      ext x; rw [hLu, Subgroup.mem_comap, Subgroup.mem_comap, gl_ps]
    have b := fun c => beta_iso (π := σ c) (gl_ps hu) (ps_gl hu) (level_local_finite_doubleCoset L u) (fin_iso (gl_ps hu) (level_local_finite_doubleCoset L u))
    rw [eI] at b
    obtain ⟨a, ha, nz⟩ := hNZ tri cone E u (2 * n + 1) (by omega) _ C (fun c => rs (σ c) (psH Z hu)) m
      (fun c hc => ⟨good_ps hu (q1 c hc).1, (q1 c hc).2⟩) (q2.imp fun c h => ⟨h.1, h.2.1, (b c).1 ▸ h.2.2⟩)
    refine ⟨a, ha, fun op ho => ?_⟩
    rw [q3 _ op ho]
    simpa only [(b _).2] using nz
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open AdelicMatching InertHeckeOperators UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.SeC
theorem finite_ascent_of_projector (hP : ExistsTypeProjector) (hNZ : IwahoriTraceNonvanishing) (sco : SimpleTraceFormula.SupercuspidalCoefficients) (tri : SimpleTraceFormula.IwahoriDoubleCosetTrace) (cone : SimpleTraceFormula.WeylConeCharacterIndependence) : FiniteLevelAscent := by
  intro hS hAM hLM hM hSE E _ _ _ n 𝔅 _ _ _ _ _ A Z hE hn hn' W u c MG MH I a₀ hId huW hu L Λ χ hΛ hχ hLu N hN ne S ρ huS
    hcS hρ hcu
  have hu' : cP u ≠ u := W_spl huW
  obtain ⟨p1, ⟨sI, -, sH⟩, p3⟩ := core hS hAM hLM hM hSE sco hP hNZ tri cone E n 𝔅 A Z hE hn hn' W u c MG MH I a₀ hId huW hu hu'
    L Λ χ hΛ hχ hLu S ρ huS hcS (fun w hw => ⟨(hρ w hw).1, ⟨(hρ w hw).2.1, (hρ w hw).2.2.1⟩,
      GenEigenspaceDimension.adm_of (((loc hS E n 𝔅 A Z hE hn).1 MG N hId.hG hN).1 w (W_spl (hρ w hw).1)) (hρ w hw).2 (hρ w hw).2.1⟩) hcu
  obtain ⟨a, ha, nz⟩ := p3 N hN ne fun w hw => (hρ w hw).2
  obtain ⟨opG, opH, aG, aH, e⟩ := p1 a ha
  have nH : trOn (gen MH L.J Λ id χ) (I * opH) ≠ 0 := e ▸ mul_ne_zero hId.ne (nz opG aG)
  obtain ⟨-, -, hLGH, hLGG, lgH, -⟩ := hS E 𝔅 (2 * n + 1) A (by omega)
  have fH : Fin' L.J := finite_dc_level
  have sM := ss lgH hId.hH
  have := finiteDimensional_fx_of_admissible hId.hH.2.1 (level_isOpen_and_isCompact L).1
  have : FiniteDimensional ℂ (gen MH L.J Λ id χ) := Submodule.finiteDimensional_of_le (gen_le fH)
  have hI : ∀ g y, I (MH.π g y) = MH.π (θM _ g) (I y) := fun g y => LinearMap.congr_fun (hId.int g) y
  have hII : ∀ y, I (I y) = y := fun y => LinearMap.congr_fun hId.inv y
  obtain ⟨N', hN', n'⟩ := tw_ex sM (fn_gen fH) fH (tyH sM S ρ) (sH _) aH θθ hI hII sI nH
  obtain ⟨t1, t2, t3⟩ := tw_term sM (fn_gen fH) fH (tyH sM S ρ) (sH _) aH θθ hI hII sI hN' n'
  exact ⟨N', hN', t2, t1, t3⟩
end UnitaryBaseChange
end
end

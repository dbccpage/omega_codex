import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.LocalComponentIso
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ConditionalLift
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open UnitaryBaseChange UnitaryBaseChange.DefiniteUnitaryForms₃ in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.UnitaryFormCount.baseChangeMultiplicity_holds : ArtinGalois.UnitaryFormCount.BoundedBaseChangeMultiplicity := by
  unfold ArtinGalois.UnitaryFormCount.BoundedBaseChangeMultiplicity ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l unr ho h1 D hK
  obtain ⟨n, rfl⟩ := ho
  obtain rfl : C = UnitaryLift.cA k := adConj_unique _ _
  have hn : 1 ≤ n := by omega
  have smo := AutomorphicTensorProduct.TensorProductFromCohomology.SP_unitaryIsobaricStrongMultiplicityOne
  have gl := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
  have H : Hy := ⟨abstract_ascent, abstract_descent, inp smo gl, hp' smo gl AutomorphicTensorProduct.TensorProductFromCohomology.rankinSelberg_auxiliary_hypothesis AutomorphicTensorProduct.TensorProductFromCohomology.rankinSelberg_second_hypothesis (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl), gd', ida,
    count soft, landB, exf⟩
  obtain ⟨F', Z, M, ι₀, MH, I, m, s, P⟩ := pack (S := S) H A unr hn D (archWeightOf l D.central D.dim)
  have rz := isFormRealisation_of_injective (M := M) (i := ι₀) P.af.1 P.af.2.2
  refine ⟨⌈‖s.trace‖ / ‖(2 : ℂ) ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I)‖⌉₊, ?_⟩
  intro Pi r π ind hπ
  choose σ hσ using fun j => (hπ j).1
  have hbc : ∀ j, IsUnitaryBaseChangeOf S l.a (π j) Pi := fun j => (hπ j).2
  have hr : ∀ j, π j ≤ LinearMap.range (phiOf M ι₀) := fun j => (algebraicAutomorphicForms_eq_range l P.af) ▸ (hσ j).1.1
  have hN : ∀ j, IsIrreducibleSubrepresentation M ((π j).comap (phiOf M ι₀)) := fun j => irreducible_comap_of_isFormRealisation rz (hr j) (hσ j).1.2
  have ind' : iSupIndep fun j => (π j).comap (phiOf M ι₀) := ArtinGaloisProofs.MultiplicityBound.indep_comap rz.inj ind
  have ty : ∀ j, TyA Z M ((π j).comap (phiOf M ι₀)) := fun j w hw => by
    obtain ⟨ρ, l1, l2⟩ := locG_of_localJacquetLanglandsComponent (n := n) rz (hr j) ((hσ j).2.2.2 w (P.fz.sb ▸ hw))
    exact ⟨ρ, _, l1, l2⟩
  have sp : ∀ j, IsSphericalAtNonsplitPlaces Z M ((π j).comap (phiOf M ι₀)) := fun j => spherical_of_hyperspecial_fixed P.fz rz (hN j) P.hm unr fun w hcw => by
    rw [map_comap (hr j)]
    exact ⟨_, hK w hcw, (hσ j).2.1 w hcw⟩
  have R : ∀ j, IsBaseChangeOfConstituent Z (archWeightOf l D.central D.dim).a M ((π j).comap (phiOf M ι₀)) Pi := fun j => by
    obtain ⟨Pj, Rj⟩ := H.up H.inp k n B (arcOf A D.central D.dim) Z ∅ (archWeightOf l D.central D.dim).a M MH I _ m s unr hn
      P.id P.hp _ (hN j) (fun w hw => by simp at hw)
      (Z.SB.eq_empty_or_nonempty.imp_right fun ⟨w, hw⟩ => ⟨w, hw, ty j w hw⟩)
    suffices e : Pj = Pi by rw [← e]; exact Rj
    refine ArtinGaloisProofs.MultiplicityBound.pi_eq unr (by omega) Pj Pi ?_
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with w hwS hc
    have hwS' : w ∉ S := hwS
    have hwZ : w ∉ Z.SB := P.fz.sb.symm ▸ hwS'
    obtain ⟨σ', c1, l1⟩ := (hbc j).split w hwS' hc (F.ψ w hwS')
    have e1 := (LocalCoefficients.locF_holds k _ Pi w).2.2.1 σ' l1
    have c2 := ArtinGaloisProofs.MultiplicityBound.comp_iso' c1 e1 (LocalCoefficients.locF_holds k _ Pi w).1.1
    rw [← map_comap (hr j)] at c2
    have g1 := ArtinGaloisProofs.MultiplicityBound.localComponent_of_splitComponent rz Z hwZ (LatticeDatumFiniteComponent.good_pull hwZ (LocalCoefficients.locF_holds k _ Pi w).1.1) _ c2
    have g2 := Rj.split w hwZ hc
    exact LatticeDatumFiniteComponent.iso_isoOfPullbackFstId (Up.localComponent_unitary_unique Z P.hm (hN j) hc g2 g1)
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0; exact Nat.zero_le _
  have dn := H.dn H.inp H.up k n B (arcOf A D.central D.dim) Z ∅ (archWeightOf l D.central D.dim).a M MH I _ m s unr hn
    P.id P.hp
  have ltr : s.trace ≠ 0 := dn.1 ⟨_, hN ⟨0, hr0⟩, fun w hw => by simp at hw, ty ⟨0, hr0⟩⟩
  have descentField1 : ∀ w ∈ Z.SB, Algebra.IsCentral (Fv k w) (LocalisedAlgebra B w) := fun w _ => by
    have := D.central
    exact ⟨fun x hx => by
      obtain ⟨c, hc⟩ := DefiniteUnitaryGroup.exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
      exact Algebra.mem_bot.2 ⟨c, hc.symm⟩⟩
  have hdim : ∀ w ∈ Z.SB, Module.finrank (Fv k w) (LocalisedAlgebra B w) = (2 * n + 1) ^ 2 := fun w _ => by
    rw [Module.finrank_baseChange, D.dim]
  have b := ArtinGaloisProofs.MultiplicityBound.down3m H.inp H.up (arcOf A D.central D.dim) Z (archWeightOf l D.central D.dim).a M MH I _ m s unr hn
    P.id P.hp (SimpleTraceFormula.localJacquetLanglandsTransfer_of smo gl) descentField1 hdim Pi _ hN ind' ty sp R ltr
  have pos : 0 < ‖(2 : ℂ) ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I)‖ :=
    norm_pos_iff.2 (pow_ne_zero _ two_ne_zero)
  exact Nat.cast_le.1 (((le_div_iff₀' pos).2 b).trans (Nat.le_ceil _))

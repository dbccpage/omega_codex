import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.effective_pair_entry_bound_of_trace_le
open AutomorphicCohomology AutomorphicCohomology.ConjugateStarOnVectors AutomorphicCohomology.ConjugateStarInnerProduct AutomorphicCohomology.FormInnerProductVanishing AutomorphicCohomology.HarmonicFormExistence AutomorphicCohomology.ConjugateStarHarmonic
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {w : S.CoefficientSystem δ} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem key (hLG : HasCompactOpenSubgroupBasis Gf) (hS : g.SmoothedCuspFormsBounded₃ S) (hH : Harm w g M i) (hh : HarmonicRepresentatives w g i h)
    {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (hA : SmoothedCuspFormRapidDecay g C) (ol : OpenLev L) (hK : L.K ≤ Kf)
    {y : M.Y} {k : ℕ} (fy : Form w (latticeImage g) L (h y)) (dy : HasFormDegree k (h y))
    {e : Frm G Gf ι δ} (fe : Form w (latticeImage g) L e) (ce : HasCompactSupportModLattice (latticeImage g) e) (xe : IsExactForm w (latticeImage g) L e) :
    formInnerProduct g e (h y) = 0 := by
  obtain ⟨EA, FLT, CA, FL, SM, CU, DE, DU, HR, HO⟩ := AutomorphicCohomology.deRhamInputs_holds
  have := g.hG
  obtain ⟨⟨w', hD⟩, -⟩ := FLT G A ι κ Gf δ S w hLG
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds ι
  have hH' := HarmonicFormExistence.harm_ex (g := g) EA hLG w'
  obtain ⟨h', r', -⟩ := HR EA CA SM G A ι κ Gf δ S w' hLG g _ _ hS hH'
  have ev := HarmonicFormExistence.ev_of EA CA SM HR hLG hS hH hh
  have ev' := HarmonicFormExistence.ev_of EA CA SM HR hLG hS hH' r'
  have ol' := openLev_dl ol
  have hD' := dual_symm hD
  have fy2 : Form w (latticeImage g) (dl (dl L)) (h y) := by rw [dualLevel_dualLevel]; exact fy
  obtain ⟨b, eb⟩ := J_harm hD' ev' ev hst.tr ol' fy2
  rw [Matrix.transpose_transpose] at eb
  have fJ : Form w' (latticeImage g) (dl L) (J st (h y)) := J_form hD hst ol.1 fy
  have ib : IsIsotypicVector (dl L) _ b := (ev'.iso (dl L) b).2 (by rw [eb]; exact fJ)
  have db : HasFormDegree (Fintype.card ι - k) (h' b) := by rw [eb]; exact J_phiModuleDegree hst dy
  obtain ⟨c0, fc0, -, dc0, cc0, η, fη, eη⟩ := (AutomorphicCohomology.harmonicCuspFormsInject_holds AutomorphicCohomology.deRhamInputs_holds G A ι κ Gf δ S w' hLG g _ _ hS hH' h' r'
    (dl L) Kf m C hA ol' hK b ib).2 _ db
  have hy : h y = J stᵀ (h' b) := by rw [eb, J_tr hst]
  have key1 : ∀ x, h y x = (-(s : ℂ)) • dCod w (J stᵀ η) x + J stᵀ c0 x := fun x => by
    have e1 : h' b = c0 + dExt w' η := by rw [eη]; abel
    rw [hy, e1, J_cod hD' hst.tr fη.2 x, smul_smul]
    have ss : (-(s : ℂ)) * (-(s : ℂ)) = 1 := by rw [neg_mul_neg]; exact_mod_cast hst.ss
    rw [ss, one_smul]
    show conjStarLinear stᵀ ((c0 + dExt w' η) x) = conjStarLinear stᵀ (dExt w' η x) + conjStarLinear stᵀ (c0 x)
    rw [Pi.add_apply, map_add, add_comm]
  have c0' := CA G A ι κ Gf δ S w hLG (latticeImage g) L
  have adj := (c0'.2.2.2.2 g rfl ol).1
  obtain ⟨β, fβ, eβ⟩ := xe
  have fJc0 : Form w (latticeImage g) L (J stᵀ c0) := by have := J_form hD' hst.tr ol'.1 fc0; rwa [dualLevel_dualLevel] at this
  have fJη : Form w (latticeImage g) L (J stᵀ η) := by have := J_form hD' hst.tr ol'.1 fη; rwa [dualLevel_dualLevel] at this
  have cJc0 : HasCompactSupportModLattice (latticeImage g) (J stᵀ c0) := J_cpt cc0
  have codJc0 : dCod w (J stᵀ c0) = 0 := J_coclosed hD' hst.tr fc0.2 dc0
  have fD : Form w (latticeImage g) L (dCod w (J stᵀ η)) := (c0'.2.1 _ fJη).2.1
  have ee : dExt w e = 0 := by rw [← eβ]; exact (c0'.2.1 _ fβ).2.2.1
  have commutant_e := cont_form CA hLG ol fe
  have commutant_a := cont_form CA hLG ol fJc0
  have ct_b := cont_form CA hLG ol fD
  have p1 : HasBoundedPointwisePairing g (J stᵀ c0) e := pi2_cpt commutant_a commutant_e fJc0.1.inv fe.1.inv (Or.inr ce)
  have p2 : HasBoundedPointwisePairing g (dCod w (J stᵀ η)) e := pi2_cpt ct_b commutant_e fD.1.inv fe.1.inv (Or.inr ce)
  have hyf : h y = (-(s : ℂ)) • dCod w (J stᵀ η) + J stᵀ c0 := funext key1
  have i1 : formInnerProduct g e (dCod w (J stᵀ η)) = 0 := by
    rw [← adj e _ fe fJη (Or.inl ce), ee]; simp [formInnerProduct]
  have i2 : formInnerProduct g (dExt w β) (J stᵀ c0) = 0 := by
    rw [adj β _ fβ fJc0 (Or.inr cJc0), codJc0]; simp [formInnerProduct]
  rw [formInnerProduct_swap_eq_conj, hyf, formInnerProduct_smul_add_left_of_pointwisePairing _ p2 p1, formInnerProduct_swap_eq_conj e, i1, ← eβ, formInnerProduct_swap_eq_conj (dExt w β), i2]
  simp
theorem harm_cpt (hLG : HasCompactOpenSubgroupBasis Gf) (hS : g.SmoothedCuspFormsBounded₃ S) (hH : Harm w g M i) (hh : HarmonicRepresentatives w g i h)
    {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (hA : SmoothedCuspFormRapidDecay g C) (ol : OpenLev L) (hK : L.K ≤ Kf)
    {y : M.Y} {k : ℕ} (fy : Form w (latticeImage g) L (h y)) (dy : HasFormDegree k (h y)) :
    ∃ β₀, Form w (latticeImage g) L β₀ ∧ HasFormDegree k β₀ ∧ HasCompactSupportModLattice (latticeImage g) β₀ ∧ dExt w β₀ = 0 ∧ IsExactForm w (latticeImage g) L (h y - β₀) ∧
      ∀ y', Form w (latticeImage g) L (h y') → formInnerProduct g (h y) (h y') = formInnerProduct g β₀ (h y') := by
  obtain ⟨EA, FLT, CA, FL, SM, CU, DE, DU, HR, HO⟩ := AutomorphicCohomology.deRhamInputs_holds
  have := g.hG
  obtain ⟨EX, ID, SP, _⟩ := id EA
  obtain ⟨h₀, r0, bd, dR, ⟨V, o, kV, fx⟩, dg, iso, _, _⟩ := HR EA CA SM G A ι κ Gf δ S w hLG g M i hS hH
  have e : h = h₀ := LinearMap.ext fun y => by
    funext x P
    exact congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq g (hh.rep y P) (r0.rep y P)) x
  subst e
  obtain ⟨Φ, hΦ, sΦ⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V o kV
  have fix := fx Φ hΦ sΦ y
  obtain ⟨T', hT'⟩ := DE CA FL SM CU G A ι κ Gf δ S w hLG g.μG Φ hΦ (latticeImage g) L Kf m C hK ol 0
  obtain ⟨β₀, γ, fb, db, vb, fγ, bγ, eq⟩ := hT' (h y) k fy dy ((bd y).2 Kf m C hA) fun j x _ => by rw [(r0.cl y).1]; rfl
  rw [Function.iterate_fixed fix m] at eq
  have s0 := SM G A ι κ Gf δ S w hLG g.μG
  have s1 := s0.1 Φ hΦ (latticeImage g) L
  have hf' := (s1.1 γ fγ).1
  have c0 := CA G A ι κ Gf δ S w hLG (latticeImage g) L
  have c1 := c0.2.1 _ hf'
  have e1 : β₀ = (-1 : ℂ) • dExt w (formSmoothing w g.μG Φ γ) + h y := by rw [eq]; simp [sub_eq_add_neg, add_comm]
  have l := c0.1 _ _ (-1) c1.1 fy
  have bd' : IsBoundedForm (dExt w (formSmoothing w g.μG Φ γ)) := by
    obtain ⟨Q, Cn, _, hb⟩ := s1.2
    obtain ⟨B, hB⟩ := bγ
    exact ⟨Cn * B, fun x => (hb γ fγ.2 x B fun q _ => hB _).2⟩
  have cu := ((CU G A ι κ Gf δ S w hLG (latticeImage g) Kf).2.2 m C).2.2 β₀ fb.1.inv
  refine ⟨β₀, fb, db, cu.2 ⟨T', vb⟩, ?_, ⟨formSmoothing w g.μG Φ γ, hf', by rw [eq]; simp⟩, fun y' fy' => ?_⟩
  · rw [e1, l.2.1, c1.2.2.1, (r0.cl y).1]; simp
  · have ct := cont_form CA hLG ol fy
    have ct' := cont_form CA hLG ol fy'
    have cd := cont_form CA hLG ol c1.1
    rw [e1, formInnerProduct_smul_add_left_of_pointwisePairing (-1) (pi2_of_bdd cd ct' bd' (bd y').1) (pi2_of_bdd ct ct' (bd y).1 (bd y').1),
      s0.2.1 Φ hΦ g L rfl ol γ (h y') fγ bγ fy' (bd y').1 (dR y') (r0.cl y').2]
    simp
end main
end ArtinGaloisProofs.effective_pair_entry_bound_of_trace_le

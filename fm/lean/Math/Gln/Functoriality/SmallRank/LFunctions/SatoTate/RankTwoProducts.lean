import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.CMFields.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.SphericalVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.CasimirPositivity
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.FusionRules
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.WeightsAndPlaces
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PoleOrder
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
namespace RankTwoTensorProduct
theorem lift {F : Fld} [NumberField F] (B : AutomorphicTensorProduct.Isob F) (u : AutomorphicTensorProduct.Unit B) :
    ∃ S : Multiset (UC F), S.map TotallyRealFunctoriality.ofUnitaryCusp = B := by
  refine ⟨B.attach.map fun p => ⟨p.1.1, p.1.2, u p.1 p.2⟩, ?_⟩
  exact (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun p _ => rfl).trans (Multiset.attach_map_val B))
theorem isobaricSatake_eq_map_ofUnitaryCusp {F : Fld} [NumberField F] (S : Multiset (UC F)) (v : AutomorphicTensorProduct.Pl F) :
    saI S v = AutomorphicTensorProduct.satI (S.map TotallyRealFunctoriality.ofUnitaryCusp) v := by
  rw [saI, AutomorphicTensorProduct.satI, Multiset.bind_map]; rfl
theorem satI_singleton_ofUnitaryCusp {F : Fld} [NumberField F] (π : UC F) (v : AutomorphicTensorProduct.Pl F) :
    AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sa π v := Multiset.singleton_bind _ _
theorem bind_realParameter_eq_realParameterOfSum {F : Fld} [NumberField F] (S : Multiset (UC F)) (w) :
    (S.bind fun B => B.1.2.parR w) = TotallyRealFunctoriality.realParameterOfSum (S.map TotallyRealFunctoriality.ofUnitaryCusp) w := by
  rw [TotallyRealFunctoriality.realParameterOfSum, Multiset.bind_map]; rfl
end RankTwoTensorProduct
theorem rankTwoTensorTransfer_holds : RankTwoTensorTransfer := by
  intro F _ tF A π h2
  have O : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op3.op2
  obtain ⟨B, -, sp, -⟩ := LocalLanglandsCorrespondence.Top.tensor.1 F {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp A} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A)
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp A} B :=
    ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp v trivial h.1 h.2).2
  obtain ⟨uB, -, rB⟩ := TotallyRealFunctoriality.c2g O.sch O.smF O.t3F O.reX (CMBaseChange.uni O.core.gl) π _ B (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A) w
    (LocalLanglandsCorrespondence.Top.theoremC.c3a F π (by omega))
  obtain ⟨S, rfl⟩ := RankTwoTensorProduct.lift B uB
  refine ⟨S, w.mono fun v e => ?_, fun u => ?_⟩
  · rw [RankTwoTensorProduct.isobaricSatake_eq_map_ofUnitaryCusp, e, RankTwoTensorProduct.satI_singleton_ofUnitaryCusp, RankTwoTensorProduct.satI_singleton_ofUnitaryCusp, AutomorphicTensorProduct.b7_tens_comm]
  · rw [RankTwoTensorProduct.bind_realParameter_eq_realParameterOfSum, rB, TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp]; exact laws_real.tensorComm₂ _ _
end ArtinSatoTate
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology MeasureTheory UpperHalfPlane
noncomputable section
namespace ArtinSatoTate
namespace InfinitePlaceParameters
open AutomorphicTensorProduct SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM MaassForm
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)} (hA : T.HeckeAbs)
theorem map_two {β : SymplecticTransfer.Blocks 2} (inj : Function.Injective β.blk) {X : Type} (a : Fin β.r → X) :
    Finset.univ.val.map a = {a (β.blk 0), a (β.blk 1)} := by
  let e : Fin 2 ≃ Fin β.r := Equiv.ofBijective _ ⟨inj, β.surj⟩
  have : (Finset.univ : Finset (Fin β.r)) = Finset.univ.map e.toEmbedding := (Finset.map_univ_equiv e).symm
  rw [this, Finset.map_val, Multiset.map_map, Fin.univ_val_map]
  rfl
variable [Subsingleton (InfinitePlace F)]
theorem par (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) {lam : ℂ} (h0 : x.Λ ≠ 0) (hw : x.IsWeightZeroVector lam) (w : RP F) :
    ∃ (e e' : Bool) (t t' y y' : ℝ), (C0 o2 hA ρ).parR w = {(.inl (e, t), y), (.inl (e', t'), y')} ∧
      y + y' = 0 ∧ t + t' = 0 ∧ lam = 1 / 4 - ((y : ℂ) + t * Complex.I) ^ 2 := by
  obtain ⟨β, a, ε, hc, -, hp, hM⟩ := (LocalHarmonicAnalysis.parR_iff (C0 o2 hA ρ) w _).2 rfl
  obtain ⟨n, m⟩ := main hA ρ x h0 hw w (isLieKModule_realStandardModule β a ε) hM
  by_cases e : β.blk 0 = β.blk 1
  · refine (n fun f hf => ?_).elim
    have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    · exact std_nofix e ha hf
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
  have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · exact ⟨c, y, rfl⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c y hy using this
  obtain ⟨u, hu, ch⟩ : ∃ u : Fin 2 → ℂ, (∀ i, u i = y i + (c i).2 * Complex.I) ∧
      realInducingCharacter β a ε = fun i => chR (c i).1.toNat (u i) :=
    ⟨fun i => y i + (c i).2 * Complex.I, fun _ => rfl, funext fun i => by simp only [realInducingCharacter, hy]⟩
  have le := std_le β a ε
  rw [ch] at le
  have cs : ∀ f ∈ realStandardModule β a ε, CasimirGL2 f = -(1 / 4 - ((u 0 - u 1) / 2) ^ 2) • f := fun f hf => by
    rw [cas_eq_smul_of_mem_prin (le hf), neg_sub]
  have l := m _ cs
  obtain ⟨p1, p2, p3⟩ := casimir_eigenvalue_pos hA ρ x h0 hw w (isLieKModule_realStandardModule β a ε) hM cs fun f hf => central_derivative_principalSeries (le hf)
  have uu : u 1 = -u 0 := by linear_combination p3
  have s := congrArg Complex.re p3
  have s' := congrArg Complex.im p3
  simp only [hu, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at s s'
  refine ⟨(c 0).1, (c 1).1, (c 0).2, (c 1).2, y 0, y 1, ?_, by linarith, by linarith, ?_⟩
  · rw [hp, map_two inj, hy, hy]
  · rw [l, uu, ← hu 0]; ring
end InfinitePlaceParameters
theorem mBi : MBi := by
  intro S0 ρ φ lam hb h0 hn w
  obtain ⟨x, h1, h2⟩ := MaassForm.exists_hilbertCompletionVector_weightZero (LocalHarmonicAnalysis.symplectic_finite_volume _ _) hb h0 hn
  obtain ⟨e, e', t, t', y, y', hp, s1, s2, hl⟩ := InfinitePlaceParameters.par AutomorphicRepresentationsGL.heckeAbs ρ x h1 h2 w
  have T := LocalLanglandsCorrespondence.Top.theoremC.c3a MaassForm.RatAsTotallyRealField.K
    ⟨⟨2, AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ⟩, by norm_num, ⟨0, rfl, AutomorphicRepresentationsGL.CM.cen_ext _ _ _⟩⟩ (by norm_num)
  have hy : y = 0 := T.2.1 w (.inl (e, t), y) (by
    show _ ∈ (AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ).parR w
    rw [hp]; simp)
  obtain rfl : t' = -t := by linarith
  obtain rfl : y' = 0 := by linarith
  subst hy
  refine ⟨e, e', t, hp, ?_⟩
  rw [hl]
  push_cast
  ring_nf
  simp
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup Filter
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinSatoTate.FinitePlaceParameters₂
section
open MaassForm SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : AdelicSymplecticBasics.Pl F}
theorem sphPar (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (hρ : ρ.Good) {y : ρ.Y} (hy : y ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {c : ℂ} (hc : ∑ i, ρ.π (al _ p hp i) y = c • y) :
    ∃ (s t ω : ℂ), ρ.π (sc _ hp) y = ω • y ∧ cp (p : ℝ)⁻¹ t + p * cp (p : ℝ)⁻¹ s = c ∧
      cp (p : ℝ)⁻¹ s * cp (p : ℝ)⁻¹ t = ω ∧ AutomorphicComparison.Quo ((f2 v).InducedFamilySpace ![s - 1 / 2, t + 1 / 2]) ρ := by
  obtain ⟨ω, hω⟩ := WhittakerFunctionals.schur_gen ρ.π hρ.1 hρ.2 (ρ.π (sc _ hp)) fun g => by
    rw [← map_mul, ← map_mul, sc_comm]
  have ω0 : ω ≠ 0 := by
    rintro rfl
    have : ρ.π ((sc _ hp)⁻¹ * sc _ hp) y = 0 := by rw [map_mul, hω]; simp
    exact hy (by simpa using this)
  obtain ⟨s, t, le, e1, e2⟩ := exists_par hp c ω0
  refine ⟨s, t, ω, by simpa using congrArg (fun T => T y) (hω), e1, e2, ?_⟩
  let e : (f2 v).Y ≃ₗ[ℂ] ℂ := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv
  let u := e.symm 1
  have hu (x : (f2 v).Y) : ∃ a : ℂ, x = a • u := ⟨e x, e.injective (by simp [u])⟩
  have u0 : u ≠ 0 := by simp [u]
  let σ := ((f2 v).isRightInvariantSpace_inducedFamilySpace ![s - 1 / 2, t + 1 / 2]).rep
  have m0 : f0 u s (t - s) ∈ (f2 v).InducedFamilySpace ![s - 1 / 2, t + 1 / 2] := mem_f2.2
    ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => f0_K u s _ hk⟩, f0_cov u s _⟩
  have sm : Smooth σ := fun ξ => by
    convert (show IsOpen _ from Fam.smooth_of_mem_inducedFamilySpace ξ.2) using 2
    exact funext fun g => propext Subtype.ext_iff
  have x0 : (⟨_, m0⟩ : (f2 v).InducedFamilySpace _) ≠ 0 := fun z => u0 (by
    rw [← f0_one (v := v) u s (t - s)]; exact congrFun (congrArg Subtype.val z) 1)
  have xK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), σ k ⟨_, m0⟩ = ⟨_, m0⟩ := fun k hk => Subtype.ext (f0_K u s _ hk)
  obtain ⟨H1, H2⟩ := cov_hecke h hp hv (f0_cov (v := v) u s (t - s)) fun k hk => f0_K u s _ hk
  rw [add_sub_cancel] at H1 H2
  rw [e1] at H1
  rw [e2] at H2
  have xT : ∑ i, σ (al _ p hp i) ⟨_, m0⟩ = c • ⟨_, m0⟩ := Subtype.ext (by
    rw [Submodule.coe_sum]; exact H1)
  have xZ : σ (sc _ hp) ⟨_, m0⟩ = ω • ⟨_, m0⟩ := Subtype.ext H2
  obtain ⟨l, l1, lK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) hρ.1 hy hK
  obtain ⟨m, m1, mK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) sm x0 xK
  have eq := sph_unique h hp hv (φ := fun g => l (ρ.π g y) - m (σ g ⟨_, m0⟩)) (c := c) ω0
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, lK k hk, mK k hk])
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, hK k hk, xK k hk])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, hω, xZ, LinearMap.smul_apply, Module.End.one_apply,
        map_smul, smul_eq_mul, mul_sub])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, Finset.sum_sub_distrib, ← map_sum, hc, xT, map_smul,
        smul_eq_mul, mul_sub])
    (by simp only [map_one, Module.End.one_apply, l1, m1, sub_self])
  have hr : cp p (t - s) ≠ 1 := fun z => by
    have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have := congrArg norm z
    rw [cp, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one] at this
    exact (Real.rpow_lt_one_of_one_lt_of_neg p1 (by simp; linarith)).ne this
  obtain ⟨T, T1, T2⟩ := exists_intertw hρ.2 l1 (fun g => sub_eq_zero.1 (eq g)) fun W hW => by
    let S := Submodule.span ℂ (Set.range fun g => rt g (f0 (v := v) u s (t - s)))
    have hS : IsRightInvariantSpace S := fun g f hf => by
      refine Submodule.span_induction (p := fun f _ => rt g f ∈ S) ?_ S.zero_mem
        (fun _ _ _ _ a b => S.add_mem a b) (fun a _ _ b => S.smul_mem a b) hf
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, (rightTranslate_rightTranslate _ _ _).symm⟩
    have le : S ≤ W.map (Submodule.subtype _) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact ⟨_, hW g, rfl⟩)
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨f', h1, h2⟩ := le (gen_mem h hp hv hr hu hS (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩)
      (mem_f2.1 f.2).1 (mem_f2.1 f.2).2)
    exact Subtype.ext h2 ▸ h1
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend T
  have ev (f) : T' f.1 = T f := LinearMap.congr_fun hT' f
  refine ⟨T', eq_top_iff.2 fun a _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, rfl⟩ : a ∈ LinearMap.range T := T1 ▸ Submodule.mem_top
    exact ⟨f.1, f.2, ev f⟩
  · exact (ev (σ g ⟨f, hf⟩)).trans ((T2 g _).trans (congrArg _ (ev ⟨f, hf⟩).symm))
end
end ArtinSatoTate.FinitePlaceParameters₂
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinSatoTate.FinitePlaceParameters₂
open MaassForm SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {w : InfinitePlace F} {N p : ℕ} {lam : ℂ} {f : ℍ → ℂ}
variable (hp : p.Prime) {v : Pf F S0}
  (ho : ∀ u : Pl F, u ≠ v.1 → ‖(p : Fv F u)‖ = 1) (hN : ‖(N : Fv F v.1)‖ = 1) {δ : SL(2, ℤ)}
  (c : δ 1 0 = N) (d : δ 1 1 = p)
theorem scalarInv_det (hp : p.Prime) (δ : SL(2, ℤ)) : 0 < re w (sc F hp * integralMatrixToGL F δ⁻¹).val.det := by
  rw [Units.val_mul, det_mul, mapGL_det, sc_val]
  have := hp.pos
  simp
  positivity
include ho hN c d
theorem sc_fwd {u : AdelicGLTwo F S0} (hu : u ∈ PositiveLevelSubgroup S0 w {1} N) :
    rationalToAdelicGL₃ (sc F hp * integralMatrixToGL F δ⁻¹)⁻¹ * (u * eV v (sc _ hp)) ∈ PositiveLevelSubgroup S0 w {1} N := by
  refine ⟨?_, fun x => ?_⟩
  · rw [map_mul, map_mul, eV, rR_one_prod_eq_one, mul_one, Units.val_mul, det_mul, det_rR_ratGL, det_inv', map_inv₀]
    exact mul_pos (inv_pos.2 (scalarInv_det hp δ)) hu.1
  · rw [map_mul, map_mul, cmp_rat, map_inv, map_mul, sc_map, mapGL_map]
    by_cases e : x = v.1
    · subst e
      rw [cmp_eV]
      refine Kl_unr hN ?_
      have := mul_mem (inv_mem (mapGL_K (v := v.1) δ⁻¹)) (hu.2 v.1).1
      have e : (sc _ hp * integralMatrixToGL (Fv F v.1) δ⁻¹)⁻¹ * (cmp v.1 u * sc _ hp) = (integralMatrixToGL (Fv F v.1) δ⁻¹)⁻¹ * cmp v.1 u := by
        rw [← sc_comm]; group
      rwa [e]
    · rw [cmp_eV_ne v _ e, mul_one]
      exact mul_mem (inv_mem (scalar_mul_inv_mem_rowCongruenceSubgroup hp (ho x e) c d)) (hu.2 x)
theorem sc_backward {u : AdelicGLTwo F S0} (hu : u ∈ PositiveLevelSubgroup S0 w {1} N) :
    rationalToAdelicGL₃ (sc F hp * integralMatrixToGL F δ⁻¹) * (u * eV v (sc _ hp)⁻¹) ∈ PositiveLevelSubgroup S0 w {1} N := by
  refine ⟨?_, fun x => ?_⟩
  · rw [map_mul, map_mul, eV, rR_one_prod_eq_one, mul_one, Units.val_mul, det_mul, det_rR_ratGL]
    exact mul_pos (scalarInv_det hp δ) hu.1
  · rw [map_mul, map_mul, cmp_rat, map_mul, sc_map, mapGL_map]
    by_cases e : x = v.1
    · subst e
      rw [cmp_eV]
      refine Kl_unr hN ?_
      have := mul_mem (mapGL_K (v := v.1) δ⁻¹) (hu.2 v.1).1
      have e : sc _ hp * integralMatrixToGL (Fv F v.1) δ⁻¹ * (cmp v.1 u * (sc _ hp)⁻¹) = integralMatrixToGL (Fv F v.1) δ⁻¹ * cmp v.1 u := by
        rw [sc_comm, mul_assoc, ← mul_assoc (sc _ hp), sc_comm hp (MaassForm.cmp v.1 u)]; group
      rwa [e]
    · rw [cmp_eV_ne v _ e, mul_one]
      exact mul_mem (scalar_mul_inv_mem_rowCongruenceSubgroup hp (ho x e) c d) (hu.2 x)
theorem sc_act (hpN : ¬ p ∣ N) (hf : IsMaassCuspFormGamma0 N 1 lam f) (z : ℍ) :
    f ((GeneralLinearGroup.map (re w) (sc F hp * integralMatrixToGL F δ⁻¹))⁻¹ • z) = f z := by
  have e1 : (sc ℝ hp)⁻¹ • z = z := by
    have : sc ℝ hp • ((sc ℝ hp)⁻¹ • z) = (sc ℝ hp)⁻¹ • z := glScalar_smul _ _
    rw [smul_inv_smul] at this
    exact this.symm
  rw [map_mul, sc_map, mapGL_map, _root_.mul_inv_rev, mul_smul, e1, ← integralEmbedding_inv, inv_inv]
  have := hf.neb δ (Gamma0_mem.2 (by simp [c])) z
  refine this.trans ?_
  rw [d, Int.cast_natCast, MulChar.one_apply ((ZMod.isUnit_iff_coprime p N).2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)), one_mul]
theorem ad_sc (hF : IsRat F) (h0 : N ≠ 0) (hpN : ¬ p ∣ N) (hf : IsMaassCuspFormGamma0 N 1 lam f) (G : AdelicGLTwo F S0) :
    AD S0 w {1} N f (G * eV v (sc _ hp)) = AD S0 w {1} N f G := by
  have hi := inv_of (S0 := S0) (w := w) stArith hF (lev_one h0) hf.toIsMaass
  by_cases h : ∃ γ ∈ ΓL F S0 (Fin 2), γ * G ∈ PositiveLevelSubgroup S0 w {1} N
  · obtain ⟨γ, hγ, hu⟩ := h
    have k := sc_fwd hp ho hN c d hu
    rw [AD, ← ad_left hi hγ, ← mul_assoc, ad_eq hi (mem_ΓL.2 ⟨_, rfl⟩) k, map_mul, map_mul _ (γ * G),
      rR_ratGL_eq_map, eV, rR_one_prod_eq_one, mul_one, mul_smul, map_inv, ad_eq hi hγ hu]
    exact sc_act hp ho hN c d hpN hf _
  · rw [AD, ad_zero h]
    refine ad_zero fun ⟨γ, hγ, hu⟩ => h ⟨rationalToAdelicGL₃ (sc F hp * integralMatrixToGL F δ⁻¹) * γ, mul_mem (mem_ΓL.2 ⟨_, rfl⟩) hγ, ?_⟩
    have := sc_backward hp ho hN c d hu
    have e : eV v (sc _ hp) * eV v (sc _ hp)⁻¹ = 1 :=
      Prod.ext (one_mul _) ((finitePlaceEmbeddingGL_mul v _ _).symm.trans (by rw [mul_inv_cancel, finitePlaceEmbeddingGL_one]; rfl))
    rwa [mul_assoc γ, mul_assoc G, e, mul_one, ← mul_assoc] at this
end ArtinSatoTate.FinitePlaceParameters₂
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup Filter
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinSatoTate.FinitePlaceParameters₂
open MaassForm SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation AutomorphicRepresentationsGL.CM
theorem cpow_inv_prime {p : ℕ} (hp : p.Prime) (s : ℂ) : cp (p : ℝ)⁻¹ s = ((p : ℝ) : ℂ) ^ (-s) := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [cp, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg h0.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
theorem num {p : ℕ} (hp : p.Prime) {s t a : ℂ}
    (h1 : cp (p : ℝ)⁻¹ t + p * cp (p : ℝ)⁻¹ s = (Real.sqrt p : ℂ) * a)
    (h2 : cp (p : ℝ)⁻¹ s * cp (p : ℝ)⁻¹ t = 1) :
    ((p : ℝ) : ℂ) ^ (-(s - 1 / 2)) ≠ 0 ∧ ((p : ℝ) : ℂ) ^ (-(t + 1 / 2)) = (((p : ℝ) : ℂ) ^ (-(s - 1 / 2)))⁻¹ ∧
    ((p : ℝ) : ℂ) ^ (-(s - 1 / 2)) + (((p : ℝ) : ℂ) ^ (-(s - 1 / 2)))⁻¹ = a := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have c0 : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set r : ℂ := (Real.sqrt p : ℂ) with hr
  have r0 : r ≠ 0 := by rw [hr]; exact_mod_cast (Real.sqrt_pos.2 h0).ne'
  have rr : r * r = p := by rw [hr]; exact_mod_cast Real.mul_self_sqrt h0.le
  have rh : ((p : ℝ) : ℂ) ^ (1 / 2 : ℂ) = r := by
    rw [hr, Real.sqrt_eq_rpow, Complex.ofReal_cpow h0.le]; simp
  rw [cpow_inv_prime hp, cpow_inv_prime hp] at h1 h2
  set X := ((p : ℝ) : ℂ) ^ (-s)
  set Y := ((p : ℝ) : ℂ) ^ (-t)
  have eA : ((p : ℝ) : ℂ) ^ (-(s - 1 / 2)) = r * X := by
    rw [show -(s - 1 / 2) = (1 / 2 : ℂ) + -s by ring, Complex.cpow_add _ _ c0, rh]
  have eB : ((p : ℝ) : ℂ) ^ (-(t + 1 / 2)) = Y * r⁻¹ := by
    rw [show -(t + 1 / 2) = -t + -(1 / 2 : ℂ) by ring, Complex.cpow_add _ _ c0, Complex.cpow_neg _ (1 / 2 : ℂ), rh]
  have X0 : X ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have eI : (r * X)⁻¹ = Y * r⁻¹ := by
    rw [mul_inv, inv_eq_of_mul_eq_one_right h2, mul_comm]
  rw [eA, eB, eI]
  refine ⟨mul_ne_zero r0 X0, rfl, ?_⟩
  have p' : (p : ℂ) = r * r := by rw [rr]
  rw [p'] at h1
  field_simp
  linear_combination h1
set_option maxHeartbeats 600000 in
theorem loc {N p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {lam a : ℂ} {f : ℍ → ℂ} (h0 : N ≠ 0)
    (hf : IsMaassCuspFormGamma0 N 1 lam f) (ha : ∀ z, hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a * f z)
    {v₀ v : Pl RatAsTotallyRealField.K} (hne : v ≠ v₀) (w : InfinitePlace RatAsTotallyRealField.K) (ρ : CuspFin RatAsTotallyRealField.K {v₀} (Fin 2)) (R : GL2HilbertRealisation ρ)
    (hx : R.pr (fun y => AD {v₀} w {1} N f y.1) ≠ 0) (hq : qv v = (p : ℝ))
    (hv : ‖(p : Fv RatAsTotallyRealField.K v)‖ = (p : ℝ)⁻¹) (ho : ∀ u : Pl RatAsTotallyRealField.K, u ≠ v → ‖(p : Fv RatAsTotallyRealField.K u)‖ = 1)
    (hN : ‖(N : Fv RatAsTotallyRealField.K v)‖ = 1) : ∃ α : ℂ, α ≠ 0 ∧
      AutomorphicTensorProduct.sat ((C0 o2 AutomorphicRepresentationsGL.heckeAbs ρ).loc v) = {α, α⁻¹} ∧ α + α⁻¹ = a := by
  have hF := stArith.1
  have flath := LocalHarmonicAnalysis.RestrictedProductFlath.flathGL2_finitePart (F := RatAsTotallyRealField.K) (S0 := {v₀})
  obtain ⟨δ, c, d⟩ := exists_delta hp hpN
  have hi := inv_of (S0 := {v₀}) (w := w) stArith stArith.1 (lev_one h0) hf.toIsMaass
  let v' : Pf RatAsTotallyRealField.K {v₀} := ⟨v, by simpa using hne⟩
  have hφ := cb2 (S0 := {v₀}) (w := w) stArith stCuspQ stArith.1 (lev_one h0) hf.toIsMaass
  set φ : AdelicGL2NormOne RatAsTotallyRealField.K {v₀} → ℂ := fun y => AD {v₀} w {1} N f y.1 with hφd
  have sm : ∀ l ∈ KlA {v₀} {1} N, ∀ y, IsNormOneLift l y → rt y φ = φ := fun l hl y hy =>
    funext fun g => (ad_lift hi hy g.1).trans (ad_right hi (one_prod_mem_positiveLevelSubgroup hl) (by rw [rR_one_prod_eq_one, one_smul]) _)
  have hK : ∀ k ∈ IntegralGLSubgroup v'.1 (Fin 2), localToFiniteAdelicGL₂ v' k ∈ KlA {v₀} {1} N := fun k hk => mem_adelicLevelSubgroup.2 fun u => by
    by_cases e : u = v'
    · subst e; rw [(finitePlaceEmbeddingGL_spec _ k).1]; exact Kl_unr hN hk
    · rw [(finitePlaceEmbeddingGL_spec v' k).2 u e]; exact one_mem _
  have fx : ∀ l ∈ KlA {v₀} {1} N, ∀ y, IsNormOneLift l y → R.B.ρ y (R.pr φ) = R.pr φ := fun l hl y hy => by
    rw [← R.eqv φ y hφ, sm l hl y hy]
  have ls := locallySmooth_of_fixed_by_open R.B _ _ (isOpen_adelicLevelSubgroup h0) fx
  obtain ⟨q, hq0, e1⟩ := R.fin _ hx ls
  obtain ⟨cc, hc⟩ := flath ρ v'
  obtain ⟨q', hq', e2⟩ := hc _ hq0
  have act : ∀ g y, IsNormOneLift (localToFiniteAdelicGL₂ v' g) y → cc.π g (q' (q (R.pr φ))) = q' (q (R.pr (rt y φ))) :=
    fun g y hy => ((congrArg (fun x => q' (q x)) (R.eqv φ y hφ)).trans
      ((congrArg q' (e1 _ _ y ls hy)).trans (e2 g _ _ (finitePlaceEmbeddingGL_spec v' g)))).symm
  have hk : ∀ k ∈ IntegralGLSubgroup v'.1 (Fin 2), cc.π k (q' (q (R.pr φ))) = q' (q (R.pr φ)) := fun k hk => by
    obtain ⟨y, hy⟩ := exists_lift (localToFiniteAdelicGL₂ v' k)
    rw [act k y hy, sm _ (hK k hk) y hy]
  have hT' : ∑ i, cc.π (al _ p hp i) (q' (q (R.pr φ))) = ((Real.sqrt p : ℂ) * a) • q' (q (R.pr φ)) := by
    choose y hy using fun i => exists_lift (localToFiniteAdelicGL₂ v' (al (Fv RatAsTotallyRealField.K v'.1) p hp i))
    have hT : ∑ i, rt (y i) φ = ((Real.sqrt p : ℂ) * a) • φ := funext fun g => by
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun i _ => ad_lift hi (hy i) g.1).trans
        (ad_hecke hp (v := v') hv ho hN c d stArith.1 h0 hf ha g.1)
    have := congrArg (fun f => q' (q (R.pr f))) hT
    simp only [map_sum, map_smul] at this
    exact (Finset.sum_congr rfl fun i _ => act _ _ (hy i)).trans this
  have hS : cc.π (sc _ hp) (q' (q (R.pr φ))) = q' (q (R.pr φ)) := by
    obtain ⟨y, hy⟩ := exists_lift (localToFiniteAdelicGL₂ v' (sc (Fv RatAsTotallyRealField.K v'.1) hp))
    have key : ∀ G, AD {v₀} w {1} N f (G * eV v' (sc _ hp)) = AD {v₀} w {1} N f G :=
      ad_sc hp (v := v') ho hN c d stArith.1 h0 hpN hf
    have : rt y φ = φ := funext fun g => (ad_lift hi hy g.1).trans (key g.1)
    rw [act _ y hy, this]
  obtain ⟨s, t, ω, h1, h2, h3, hQ⟩ := sphPar hF hp hv (AutomorphicComparison.localComponentRep cc) ⟨cc.smooth, cc.irr⟩ hq' hk hT'
  have ω1 : ω = 1 := smul_left_injective ℂ hq' (by
    show ω • _ = (1 : ℂ) • _
    rw [one_smul]; exact h1.symm.trans hS)
  subst ω1
  have H := AutomorphicTensorProduct.hecke_of (ρ := AutomorphicComparison.localComponentRep cc) hQ ⟨_, hq', hk⟩
    ((LocalHarmonicAnalysis.locAll.1 _ _ (C0 o2 AutomorphicRepresentationsGL.heckeAbs ρ) v'.1).2.2.1 _ (C0_loc o2 AutomorphicRepresentationsGL.heckeAbs ρ v' cc))
  have S := AutomorphicTensorProduct.sat_of_hecke H
  rw [AutomorphicTensorProduct.ms2] at S
  obtain ⟨n1, n2, n3⟩ := num hp h2 h3
  refine ⟨_, n1, S.trans ?_, n3⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show qv v'.1 = (p : ℝ) from hq, n2]
end ArtinSatoTate.FinitePlaceParameters₂
end
end
section
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinSatoTate
theorem mBf (h : PlQ) : MBf := by
  intro N lam f a h0 hf ha v₀ w ρ R hx
  obtain ⟨e, he⟩ := h
  have fin : {v | v = v₀ ∨ ((e v : ℕ) ∣ N)}.Finite := by
    refine (Set.finite_singleton v₀).union ?_
    have : Function.Injective fun v => (e v : ℕ) := fun x y z => e.injective (Subtype.ext z)
    exact ((N.divisors.finite_toSet).preimage this.injOn).subset fun v hv =>
      Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨hv, h0⟩)
  refine Filter.mem_cofinite.2 (fin.subset fun v hv => ?_)
  by_contra hc
  have hne : v ≠ v₀ := fun z => hc (Or.inl z)
  have hpN : ¬ (e v : ℕ) ∣ N := fun z => hc (Or.inr z)
  apply hv
  obtain ⟨e1, e2, e3⟩ := he v
  have hp := (e v).2
  obtain ⟨v', u, -, hv', ho, hN⟩ := (MaassForm.stArith.2 _ MaassForm.stArith.1).2.2 _ hp
  have ev : v = v' := by
    by_contra z
    have := ho v z
    rw [e3] at this
    have p1 : (1 : ℝ) < (e v : ℕ) := by exact_mod_cast hp.one_lt
    exact (inv_lt_one_of_one_lt₀ p1).ne this
  subst ev
  show ∃ α : ℂ, α ≠ 0 ∧ AutomorphicTensorProduct.sat ((AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ).loc v) = {α, α⁻¹} ∧ α + α⁻¹ = a (PlaceNorm₂ v)
  rw [e1]
  exact FinitePlaceParameters₂.loc hp hpN h0 hf (ha _ hp hpN) hne w ρ R hx (by rw [e2]) e3 ho (hN N hpN)
end ArtinSatoTate
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
namespace TemperedComponents
theorem temp (π : UC MaassForm.RatAsTotallyRealField.K) (h : π.1.1 ≤ 5) : ∀ᶠ v in cofinite, ∀ a ∈ sa π v, ‖a‖ = 1 := by
  have : IsTotallyReal MaassForm.RatAsTotallyRealField.K := inferInstance
  have S' := TotallyRealFunctoriality.smf (AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have T := LocalLanglandsCorrespondence.Top.theoremC.c3a MaassForm.RatAsTotallyRealField.K π h
  refine (PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).mono fun v hv a ha => ?_
  have := (S'.2 MaassForm.RatAsTotallyRealField.K (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.2 (hv _ (Multiset.mem_singleton_self _)) |>.1 (T.1 v)
  refine this.2 a ?_
  have e : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sa π v := Multiset.singleton_bind _ _
  rw [e]; exact ha
end TemperedComponents
theorem mB (h1 : MBi) (h2 : MBf) : MaassEigenformCuspForm := by
  intro N lam f a hN hf ha
  obtain ⟨-, v₀, -⟩ := (MaassForm.stArith.2 _ MaassForm.stArith.1).2.2 2 Nat.prime_two
  obtain ⟨w⟩ : Nonempty (InfinitePlace MaassForm.RatAsTotallyRealField.K) := inferInstance
  have c := MaassForm.cb2 (S0 := {v₀}) (w := w) MaassForm.stArith MaassForm.stCuspQ MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass
  have w0 := MaassForm.isWeightZeroEigenfunction_adelicLift (S0 := {v₀}) (w := w) MaassForm.stArith MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass
  obtain ⟨ρ, R, hx, ψ, hψ, hn⟩ := AutomorphicTensorProduct.spec' _ c (MaassForm.ad_ne MaassForm.stArith MaassForm.stArith.1 (MaassForm.lev_one hN) hf.toIsMaass)
  let π : UC MaassForm.RatAsTotallyRealField.K := ⟨⟨2, CM.C0 CM.o2 heckeAbs ρ⟩, two_pos, 0, rfl, CM.cen_ext _ _ _⟩
  refine ⟨π, rfl, ?_, h1 {v₀} ρ _ lam c w0 ⟨ψ, hψ, hn⟩⟩
  filter_upwards [h2 N lam f a hN hf ha v₀ w ρ R hx, TemperedComponents.temp π (by norm_num [π])] with v ⟨α, _, e, s⟩ t
  exact ⟨α, t α (by change α ∈ AutomorphicTensorProduct.sat _; rw [e]; simp), e, s⟩
end ArtinSatoTate
end
end
section
namespace ArtinSatoTate
theorem symmetricPowerLFunctions_of (h : Dir) : SymmetricPowerLFunctions₂ := lK (mB mBi (mBf plQ)) rankTwoTensorTransfer_holds wtE (pair poleOrd) fusion_rules_hold h (std plQ) plQ
theorem wiener_ikehara_chebyshev : WienerIkeharaChebyshev := wI lap tauberianTheorem_holds
theorem satoTate_dir (h : Dir) : SatoTate := satoTate_of (symmetricPowerLFunctions_of h) (pNT wiener_ikehara_chebyshev logDer logDerZ) unlog weyl
end ArtinSatoTate
end

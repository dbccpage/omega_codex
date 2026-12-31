import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.BottomRowHeight
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.FockSpaceCalculus
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.BasicForms
section
open scoped Matrix ComplexConjugate
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DeRhamDuality
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap UnfoldingIntegrationByParts
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem compactSupport_smul_add {Γ : Subgroup (G × Gf)} {c c' : Frm G Gf ι} (s : ℂ) (h : HasCompactSupportMod Γ c) (h' : HasCompactSupportMod Γ c') : HasCompactSupportMod Γ (s • c + c') := by
  obtain ⟨Q, hQ, hc⟩ := h
  obtain ⟨Q', hQ', hc'⟩ := h'
  refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
  by_cases h0 : c x = 0
  · have : c' x ≠ 0 := by intro h1; apply hx; simp [h0, h1]
    obtain ⟨γ, hγ, q, hq, e⟩ := hc' x this; exact ⟨γ, hγ, q, Or.inr hq, e⟩
  · obtain ⟨γ, hγ, q, hq, e⟩ := hc x h0; exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem form_zero_Γ (Γ : Subgroup (G × Gf)) : Form S Γ L (0 : Frm G Gf ι) :=
  (FormTranslation.form_iff S L Γ 0).2 ⟨form_zero S L, fun γ _ => rfl⟩
def InvariantCompactForms (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (Γ : Subgroup (G × Gf)) (k : ℕ) : Submodule ℂ (Frm G Gf ι) where
  carrier := {Φ | Form S Γ L Φ ∧ HasDegree₂ k Φ ∧ HasCompactSupportMod Γ Φ}
  add_mem' := fun {a b} ha hb => by
    have := (hC G A ι κ Gf S hl Γ L).1 a b 1 ha.1 hb.1
    simp only [one_smul] at this
    exact ⟨this.1, fun x P hP => by simp [ha.2.1 x P hP, hb.2.1 x P hP], by simpa using compactSupport_smul_add 1 ha.2.2 hb.2.2⟩
  zero_mem' := ⟨form_zero_Γ S L Γ, fun x P _ => rfl, ⟨∅, isCompact_empty, fun x hx => absurd rfl hx⟩⟩
  smul_mem' := fun s a ha => by
    have := (hC G A ι κ Gf S hl Γ L).1 a 0 s ha.1 (form_zero_Γ S L Γ)
    simp only [add_zero] at this
    refine ⟨this.1, fun x P hP => by simp [ha.2.1 x P hP], ?_⟩
    simpa using compactSupport_smul_add s ha.2.2 (⟨∅, isCompact_empty, fun x hx => absurd rfl hx⟩ : HasCompactSupportMod Γ (0 : Frm G Gf ι))
def uPrime (Av : ∀ k, Gf → TestFormsOfDegree S (ι := ι) k → Frm G Gf ι) (C : ℝ) (H : Frm G Gf ι →ₗ[ℂ] ℂ) (j : ℕ)
    (hAv2 : ∀ k y φ ψ (s : ℂ), Av k y (s • φ + ψ) = conj s • Av k y φ + Av k y ψ)
    (hAv5 : ∀ (u : L.K) k y φ, Av k (y * u) φ = conj (L.χ u : ℂ) • Av k y φ) : sp' S L (ι := ι) j :=
  ⟨fun y => { toFun := fun ψ => conj (H (Av j y ψ)) * (C : ℂ)⁻¹
              map_add' := fun φ ψ => by
                have := hAv2 j y φ ψ 1; simp only [one_smul, map_one] at this
                simp [this, add_mul]
              map_smul' := fun s φ => by
                have := hAv2 j y φ 0 s; simp only [add_zero] at this
                have h0 : Av j y 0 = 0 := by
                  have := hAv2 j y 0 0 1; simp only [one_smul, add_zero, map_one] at this
                  exact left_eq_add.mp this
                simp [this, h0, mul_assoc] },
   fun u y => by
    ext φ
    simp [hAv5, mul_assoc]⟩
theorem dCod_zero : dCod S (0 : Frm G Gf ι) = 0 := by funext x; simp [dCod, dRight]
theorem formInnerProduct_zero_right₂ (g : Glob G Gf) (c : Frm G Gf ι) : formInnerProduct₂ g c 0 = 0 := by simp [formInnerProduct₂]
end DeRhamDuality
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap UnfoldingIntegrationByParts in
theorem DeRhamDuality.dual_of (hExR : DualityExactnessStatements.ExR) (hAcR : DualityExactnessStatements.AcR) (hCH : CHs) (hIBP : IntegrationByPartsTestForms) (hDualResolutionExact : DualResolutionExact) (hDualResolutionAcyclic₂ : DualResolutionAcyclic₂)
    (hD0 : Deg0) (hUnf : Unfolding₃) (hInL : InL) : Dual := by
  intro hC hP hCmp hAcy G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl hS g L hO hK c k hc hk hd horth
  haveI : IsTwoSidedHaarMeasure g.μG := g.hG
  have h := DualityExactnessStatements.dh hC S hl L
  have h' : TestFormCodifferentialProperties (ι := ι) S := hCH hC G A ι κ Gf S hl
  have hI := hIBP hC G A ι κ Gf S hl L g.μG
  have hD := hD0 hC hP G A ι κ Gf S hl hS L g.μG h h'
  have key := hCmp (latticeImage g) (cx (latticeImage g) h) (cx' (L := L) (latticeImage g) h') (fm g.μG (latticeImage g) h h')
    (fun k v => formFunctional_chain g.μG (latticeImage g) h h' hI k v)
    (fun k => ⟨hAcR hC hAcy G A ι κ Gf S hl g L hO hK h k, hDualResolutionAcyclic₂ hC hAcy G A ι κ Gf S hl g L hO hK h' k⟩)
    (fun k v hv => by
      obtain ⟨β, hβ1, hβ2, hβ3⟩ := hExR hC hP G A ι κ Gf S hl hS L v.1 k v.2.1 v.2.2 (congrArg Subtype.val hv)
      exact ⟨⟨β, hβ1, hβ2⟩, Subtype.ext hβ3⟩)
    (fun k F hF => hDualResolutionExact hC hP G A ι κ Gf S hl hS L h' k F hF)
    hD.1 hD.2
  obtain ⟨Av, C, hC0, hAv1, hAv2, hAv3, hAv4, hAv5, hAv6⟩ := hUnf hC G A ι κ Gf S hl g L hO hK
  have hc0 := (FormTranslation.form_iff S L (latticeImage g) c).1 hc
  have hcal := hC G A ι κ Gf S hl (latticeImage g) L
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC0
  cases k with
  | zero =>
    have hv : (⟨c, hc0.1, hk⟩ : sp S L 0) = 0 := by
      apply key.1 ⟨c, hc0.1, hk⟩ (Subtype.ext hd)
      apply Subtype.ext; funext y; ext φ
      change pair g.μG (fun x => c (x, y)) φ.1 = 0
      have e := hAv6 c hc 0 y φ
      have o := horth (Av 0 y φ) (hAv1 0 y φ).1 (hAv1 0 y φ).2.1 (hAv1 0 y φ).2.2
        (((hcal.2.1 _ (hAv1 0 y φ).1).2.2.2.2.2.1 0 (hAv1 0 y φ).2.1).2.2 rfl)
      rw [o] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hCc
    have : c = 0 := congrArg Subtype.val hv
    exact ⟨0, DeRhamDuality.form_zero_Γ S L _, by rw [this, dExt_zero]⟩
  | succ j =>
    let W := DeRhamDuality.InvariantCompactForms S L hC hl (latticeImage g) (j + 1)
    let Aop : W →ₗ[ℂ] Frm G Gf ι :=
      { toFun := fun w => dCod S w.1
        map_add' := fun a b => by simpa using (hcal.1 a.1 b.1 1 a.2.1 b.2.1).2.2
        map_smul' := fun s a => by
          simpa [DeRhamDuality.dCod_zero] using (hcal.1 a.1 0 s a.2.1 (DeRhamDuality.form_zero_Γ S L _)).2.2 }
    let Fop : W →ₗ[ℂ] ℂ :=
      { toFun := fun w => conj (formInnerProduct₂ g c w.1)
        map_add' := fun a b => by
          have := hInL hC G A ι κ Gf S hl g L hO hK c a.1 b.1 1 hc a.2.1 b.2.1 a.2.2.2 b.2.2.2
          simp only [one_smul, map_one, one_mul] at this
          simp [this]
        map_smul' := fun s a => by
          have := hInL hC G A ι κ Gf S hl g L hO hK c a.1 0 s hc a.2.1 (DeRhamDuality.form_zero_Γ S L _) a.2.2.2
            ⟨∅, isCompact_empty, fun x hx => absurd rfl hx⟩
          simp only [add_zero, DeRhamDuality.formInnerProduct_zero_right₂] at this
          simp [this] }
    obtain ⟨H, hH⟩ := FunctionalFactorsThroughMap.factor Aop Fop (fun w hw => by
      have := horth w.1 w.2.1 w.2.2.1 w.2.2.2 hw
      simp [Fop, this])
    let u' := DeRhamDuality.uPrime S L Av C H j hAv2 hAv5
    obtain ⟨u, hu1, hu2⟩ := key.2 j ⟨c, hc0.1, hk⟩ u' (fun γ => Subtype.ext (hc0.2 γ γ.2)) (Subtype.ext hd)
      (fun γ => by
        apply Subtype.ext; funext y; ext ψ
        change conj (H (Av j ((γ : G × Gf).2⁻¹ * y) ⟨leftTranslate₂ (γ : G × Gf).1 ψ.1, leftTranslate_mem_Ck S _ ψ.2⟩)) * _ = conj (H (Av j y ψ)) * _
        rw [hAv4 _ γ.2])
      (by
        apply Subtype.ext; funext y; ext φ
        change conj (H (Av j y ⟨groupCodifferential S φ.1, h'.mem j φ.1 φ.2⟩)) * (C : ℂ)⁻¹ = pair g.μG (fun x => c (x, y)) φ.1
        rw [hAv3 j y φ (h'.mem j φ.1 φ.2)]
        have e4 := hH ⟨Av (j + 1) y φ, hAv1 (j + 1) y φ⟩
        change H (dCod S (Av (j + 1) y φ)) = conj (formInnerProduct₂ g c (Av (j + 1) y φ)) at e4
        rw [e4, Complex.conj_conj, hAv6 c hc (j + 1) y φ]
        field_simp)
    exact ⟨u.1, (FormTranslation.form_iff S L (latticeImage g) u.1).2 ⟨u.2.1, fun γ hγ => congrArg Subtype.val (hu1 ⟨γ, hγ⟩)⟩,
      congrArg Subtype.val hu2⟩
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy LocallySymmetricDeRham.StarPoincareLemma
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem poincareLemmaSymmetricSpace_holds : PoincareLemmaSymmetricSpace := by
  intro _ hStar G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG hS hGf L
  obtain ⟨st, h1, h2, h3, s, hs, h4⟩ := hStar ι
  refine ⟨fun c k hF hD hd => part1 hS hF hD hd, fun μ _ c k hF hD hC hd h0 => ?_⟩
  have I : k = 0 → Integrable (fun x => c (x, 1) ∅) μ := fun _ => by
    obtain ⟨Q, q1, q2⟩ := cpt_of hC
    refine Continuous.integrable_of_hasCompactSupport (((hF.2 1).app ∅).cont) (HasCompactSupport.intro q1 fun x hx => ?_)
    by_contra n
    exact hx (q2 x fun z => n (by simp [z]))
  obtain ⟨a, a1, a2, a3⟩ := comp2 hS μ st h1 h2 h3 s hs (fun i => (h4 i).2) reMap_isRealCoordinateMap hF hD hC hd fun k0 => by
    simp only [ReL_apply₂, if_true]
    have := Complex.reCLM.integral_comp_comm (I k0)
    simp only [Complex.reCLM_apply] at this
    rw [this, h0 k0]; simp
  obtain ⟨b, b1, b2, b3⟩ := comp2 hS μ st h1 h2 h3 s hs (fun i => (h4 i).2) imMap_isRealCoordinateMap hF hD hC hd fun k0 => by
    simp only [ImL_apply, if_true]
    have := Complex.imCLM.integral_comp_comm (I k0)
    simp only [Complex.imCLM_apply] at this
    rw [this, h0 k0]; simp
  refine ⟨mk a b, mk_Form a1 b1, mk_cpt a2 b2, ?_⟩
  rw [mk_dCod a1.sm b1.sm, funext a3, funext b3]
  exact mk_realPart_imagPart
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InvariantBumpFunction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ} {r : ℕ} (z : CentralDirections S r) (J : Subgroup Gf)
def RightTranslationInvariant (a : G × Gf) : (ι → ℝ) × (Gf ⧸ J) := (rho z a.1, (a.2 : Gf ⧸ J))
def CompactCenterLevelSet : Set (G × Gf) := {t | (∃ s ∈ z.CentralFlowSubgroup, ∃ k ∈ S.K, t.1 = k * s) ∧ t.2 ∈ J}
theorem Ph_eq_iff_inv_mul_mem (a a' : G × Gf) : RightTranslationInvariant z J a = RightTranslationInvariant z J a' ↔ a⁻¹ * a' ∈ CompactCenterLevelSet z J := by
  simp only [RightTranslationInvariant, Prod.ext_iff, CompactCenterLevelSet, mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  rw [rho_iff, QuotientGroup.eq]
structure Good (b : G × Gf → ℝ) : Prop where
  nn : ∀ a, 0 ≤ b a
  inv : ∀ a a', RightTranslationInvariant z J a = RightTranslationInvariant z J a' → b a = b a'
  sm : ∀ y, IsLocallySmoothRestriction S.toLG fun x => b (x, y)
  cp : ∃ P : Set (G × Gf), IsCompact P ∧ ∀ a, b a ≠ 0 → ∃ p ∈ P, RightTranslationInvariant z J p = RightTranslationInvariant z J a
theorem good_zero : Good z J 0 := ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun y => smooth_const_lieGroup 0, ∅, isCompact_empty, fun a h => (h rfl).elim⟩
theorem good_add {b b'} (h : Good z J b) (h' : Good z J b') : Good z J (b + b') := by
  obtain ⟨P, Pc, hP⟩ := h.cp
  obtain ⟨P', Pc', hP'⟩ := h'.cp
  refine ⟨fun a => add_nonneg (h.nn a) (h'.nn a), fun a a' e => by simp [h.inv a a' e, h'.inv a a' e],
    fun y => (h.sm y).add (h'.sm y), P ∪ P', Pc.union Pc', fun a ha => ?_⟩
  by_cases h0 : b a = 0
  · obtain ⟨p, hp, e⟩ := hP' a (fun n => ha (by simp [h0, n]))
    exact ⟨p, Or.inr hp, e⟩
  · obtain ⟨p, hp, e⟩ := hP a h0
    exact ⟨p, Or.inl hp, e⟩
theorem bump (hJ : IsOpen (J : Set Gf)) (a : G × Gf) (O : Set (G × Gf)) (hO : IsOpen O)
    (hs : ∀ c c', RightTranslationInvariant z J c = RightTranslationInvariant z J c' → c ∈ O → c' ∈ O) (ha : a ∈ O) :
    ∃ b, Good z J b ∧ (∀ c, b c ≠ 0 → c ∈ O) ∧ ∃ V ∈ 𝓝 a, ∀ c ∈ V, 0 < b c := by
  have : DiscreteTopology (Gf ⧸ J) := QuotientGroup.discreteTopology hJ
  obtain ⟨x₀, y₀⟩ := a
  have c1 : Continuous fun x : G => (x, y₀) := by fun_prop
  obtain ⟨ε, e0, P, Pc, hP⟩ := small z x₀ ((fun x : G => (x, y₀)) ⁻¹' O) (hO.preimage c1)
    (fun c c' e hc => hs _ _ (by simp [RightTranslationInvariant, e]) hc) ha
  let u : ContDiffBump (rho z x₀) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let b : G × Gf → ℝ := fun c => u (rho z c.1) * (if (c.2 : Gf ⧸ J) = (y₀ : Gf ⧸ J) then 1 else 0)
  have hb : ∀ c, b c ≠ 0 → dist (rho z c.1) (rho z x₀) < ε ∧ (c.2 : Gf ⧸ J) = (y₀ : Gf ⧸ J) := fun c hc => by
    have h1 : u (rho z c.1) ≠ 0 := left_ne_zero_of_mul hc
    have h2 := right_ne_zero_of_mul hc
    refine ⟨?_, by_contra fun n => h2 (by simp [n])⟩
    have : rho z c.1 ∈ Function.support u := h1
    rwa [u.support_eq] at this
  refine ⟨b, ⟨fun c => mul_nonneg u.nonneg (by split_ifs <;> norm_num), fun c c' e => ?_, fun y => ?_, ?_⟩, fun c hc => ?_, ?_⟩
  · have e1 := (Prod.ext_iff.1 e).1
    have e2 := (Prod.ext_iff.1 e).2
    simp only [RightTranslationInvariant] at e1 e2
    simp only [b, e1, e2]
  · exact ((smooth_rho₂ z).comp u.contDiff).mul (smooth_const_lieGroup (if (y : Gf ⧸ J) = (y₀ : Gf ⧸ J) then (1 : ℝ) else 0))
  · refine ⟨P ×ˢ {y₀}, Pc.prod isCompact_singleton, fun c hc => ?_⟩
    obtain ⟨h1, h2⟩ := hb c hc
    obtain ⟨-, p, hp, e⟩ := hP c.1 h1
    exact ⟨(p, y₀), ⟨hp, rfl⟩, by simp [RightTranslationInvariant, e, h2]⟩
  · obtain ⟨h1, h2⟩ := hb c hc
    exact hs (c.1, y₀) c (by simp [RightTranslationInvariant, h2]) (hP c.1 h1).1
  · refine ⟨{c | dist (rho z c.1) (rho z x₀) < ε} ∩ {c | (c.2 : Gf ⧸ J) = (y₀ : Gf ⧸ J)}, ?_, fun c hc => ?_⟩
    · have o1 : IsOpen {c : G × Gf | dist (rho z c.1) (rho z x₀) < ε} :=
        isOpen_lt (((smooth_rho₂ z).cont.comp continuous_fst).dist continuous_const) continuous_const
      have o2 : IsOpen {c : G × Gf | (c.2 : Gf ⧸ J) = (y₀ : Gf ⧸ J)} :=
        (isOpen_discrete {(y₀ : Gf ⧸ J)}).preimage (QuotientGroup.continuous_mk.comp continuous_snd)
      exact (o1.inter o2).mem_nhds ⟨by simpa using e0, rfl⟩
    · have : rho z c.1 ∈ Function.support u := by rw [u.support_eq]; exact hc.1
      have p := lt_of_le_of_ne u.nonneg (Ne.symm this)
      simp only [b]
      rw [if_pos (show (c.2 : Gf ⧸ J) = _ from hc.2)]
      simpa using p
theorem centralSubgroup_comm {s : G} (h : s ∈ z.CentralFlowSubgroup) (x : G) : s * x = x * s := by rw [eq_cP_of_mem_Zc z h]; exact cP_mul_comm z _ x
variable {Γ : Subgroup (G × Gf)} {Γ₀ 𝒢 : Type} [Group Γ₀] [Group 𝒢] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢} {π : Γ →* Γ₀}
  {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢}
theorem act (h : Quot Γ z i p π L₀) [DiscreteTopology (Gf ⧸ (pullLev p L₀).K)] :
    Act Γ π (RightTranslationInvariant z (pullLev p L₀).K) (CompactCenterLevelSet z (pullLev p L₀).K) where
  cont := ((smooth_rho₂ z).cont.comp continuous_fst).prodMk (QuotientGroup.continuous_mk.comp continuous_snd)
  fib := Ph_eq_iff_inv_mul_mem z _
  πs := h.πs
  ker δ a hδ := by
    obtain ⟨s, hs, k, hk, e, kc⟩ := h.ker δ hδ
    have p1 : p δ.1.2 = 1 := by rw [← h.cmp, hδ, map_one]
    have c2 : δ.1.2 ∈ Subgroup.center Gf := h.kerLeCenter p1
    refine ((Ph_eq_iff_inv_mul_mem z _ _ _).2 ⟨⟨s, hs, k, hk, ?_⟩, ?_⟩).symm
    · have : s * k * a.1 = a.1 * (k * s) := by
        rw [mul_assoc, ← Subgroup.mem_center_iff.1 kc a.1, ← mul_assoc, centralSubgroup_comm z hs, mul_assoc,
          centralSubgroup_comm z hs k]
      simp only [Prod.fst_mul, Prod.fst_inv, e, this, inv_mul_cancel_left]
    · have : (a⁻¹ * ((δ : G × Gf) * a)).2 = δ.1.2 := by
        simp only [Prod.snd_mul, Prod.snd_inv]
        rw [← Subgroup.mem_center_iff.1 c2 a.2, inv_mul_cancel_left]
      rw [this]
      change p δ.1.2 ∈ L₀.K
      rw [p1]; exact one_mem _
  fin B hB := by
    obtain ⟨Q, Qc, hQ⟩ := h.cpt
    let B' : Set (G × Gf) := (fun t : (G × Gf) × G × Gf => (t.1.1 * t.2.1, t.1.2 * t.2.2)) '' (B ×ˢ ((S.K : Set G) ×ˢ Q))
    have cB : IsCompact B' := (hB.prod (S.cpt.prod Qc)).image (by fun_prop)
    refine (h.prop B' cB).subset ?_
    rintro _ ⟨γ, rfl, b, hb, b', hb', e⟩
    obtain ⟨⟨s, hs, k, hk, e1⟩, e2⟩ := (Ph_eq_iff_inv_mul_mem z _ _ _).1 e
    obtain ⟨q, hq, pq⟩ := hQ _ e2
    obtain ⟨q', hq', pq'⟩ := hQ 1 (by simpa using one_mem L₀.K)
    refine ⟨γ, rfl, _, ⟨(b, k, q), ⟨hb, hk, hq⟩, rfl⟩, _, ⟨(b', 1, q'), ⟨hb', one_mem _, hq'⟩, rfl⟩, s⁻¹, inv_mem hs, ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv] at e1
      have : b'.1 = γ.1.1 * b.1 * (k * s) := by rw [← e1]; group
      simp only [this]; group
    · rw [map_mul, map_mul, ← mul_assoc, ← map_mul, ← pq, ← map_mul, map_mul p b'.2, ← pq', map_one, mul_one]
      congr 1
      simp only [Prod.snd_mul, Prod.snd_inv]; group
end InvariantBumpFunction
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InvariantBumpFunction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ} {r : ℕ} {z : CentralDirections S r}
  {Γ : Subgroup (G × Gf)} {Γ₀ 𝒢 : Type} [Group Γ₀] [Group 𝒢] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢} {π : Γ →* Γ₀}
  {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢}
theorem exists_contDiff_eventuallyEq_comp_rep {φ ψ : G → ℝ} (h : IsLocallySmoothRestriction S.toLG ψ) (x : G) (e : ∀ᶠ y in 𝓝 x, φ y = ψ y) :
    ∃ F : A → ℝ, ContDiff ℝ ∞ F ∧ ∀ᶠ y in 𝓝 x, φ y = F (S.r y) := by
  obtain ⟨F, h1, h2⟩ := h x
  exact ⟨F, h1, by filter_upwards [e, h2] with y a b using a.trans b⟩
theorem main (h : Quot Γ z i p π L₀) :
    ∃ f : G × Gf → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) ∧
    (∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x) ∧ (∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x) ∧
    (∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x) ∧
    (∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite) ∧
    ∀ σ : Γ₀ → Γ, (∀ γ₀, π (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1 := by
  set J := (pullLev p L₀).K with hJd
  have hJ : IsOpen (J : Set Gf) := by
    obtain ⟨-, J₀, o, -, hle, -⟩ := h.opn
    exact Subgroup.isOpen_mono hle o
  have : DiscreteTopology (Gf ⧸ J) := QuotientGroup.discreteTopology hJ
  have hA := act z h
  obtain ⟨f₀, F, W, Fg, Wo, Wl, Wc, fe, fnn, finv, fpos⟩ := exhaust hA (Good z J) (good_zero z J)
    (fun _ _ => good_add z J) (fun b h => h.nn) (fun b h => h.inv) (bump z J hJ)
  have LF : ∀ x : G × Gf, ∃ N ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ N, f₀ ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite := by
    rintro ⟨x₁, x₂⟩
    obtain ⟨m, hm⟩ := Wc (x₁, x₂)
    have c1 : Continuous fun w : G => (w, x₂) := by fun_prop
    obtain ⟨N, hN, sN, cN⟩ := local_compact_nhds (((Wo m).preimage c1).mem_nhds hm)
    obtain ⟨P, Pc, hP⟩ := (Fg m).cp
    refine ⟨N, hN, ?_⟩
    have fin := hA.fin ((N ×ˢ {x₂}) ∪ P) ((cN.prod isCompact_singleton).union Pc)
    refine (fin.preimage (inv_injective.injOn)).subset ?_
    rintro _ ⟨γ, rfl, w, hw, e⟩
    have mW : ((γ⁻¹ : Γ) : G × Gf) * (w, x₂) ∈ W m := Wl m _ (γ⁻¹).2 _ (sN hw)
    have e' : F m (((γ⁻¹ : Γ) : G × Gf) * (w, x₂)) ≠ 0 := by
      rw [← fe m _ mW]; simpa using e
    obtain ⟨q, hq, eq⟩ := hP _ e'
    exact ⟨γ⁻¹, by simp, (w, x₂), Or.inl ⟨hw, rfl⟩, q, Or.inr hq, eq.symm⟩
  have smf : ∀ y, IsLocallySmoothRestriction S.toLG fun x => f₀ (x, y) := fun y x => by
    obtain ⟨m, hm⟩ := Wc (x, y)
    have c1 : Continuous fun w : G => (w, y) := by fun_prop
    refine exists_contDiff_eventuallyEq_comp_rep ((Fg m).sm y) x ?_
    filter_upwards [((Wo m).preimage c1).mem_nhds hm] with w hw using fe m _ hw
  let σ₀ : Γ₀ → Γ := Function.surjInv h.πs
  have hσ₀ : ∀ c, π (σ₀ c) = c := Function.surjInv_eq h.πs
  have supp : ∀ (σ : Γ₀ → Γ), (∀ c, π (σ c) = c) → ∀ a : G × Gf, (Function.support fun c => f₀ ((σ c : G × Gf)⁻¹ * a)).Finite := by
    intro σ hσ a
    obtain ⟨N, hN, fN⟩ := LF a
    exact fN.subset fun c hc => ⟨σ c, hσ c, a.1, mem_of_mem_nhds hN, hc⟩
  have gpos : ∀ a, 0 < tot σ₀ f₀ a := fun a => hA.tot_pos finv fnn hσ₀ (supp σ₀ hσ₀ a) (fpos a)
  have ginv : ∀ a a', RightTranslationInvariant z J a = RightTranslationInvariant z J a' → tot σ₀ f₀ a = tot σ₀ f₀ a' := fun a a' e =>
    finsum_congr fun c => finv _ _ (hA.left _ e)
  have gsm : ∀ y, IsLocallySmoothRestriction S.toLG fun x => tot σ₀ f₀ (x, y) := fun y x => by
    obtain ⟨N, hN, fN⟩ := LF (x, y)
    refine exists_contDiff_eventuallyEq_comp_rep (ψ := fun w => ∑ c ∈ fN.toFinset, f₀ ((σ₀ c : G × Gf)⁻¹ * (w, y)))
      (IsLocallySmoothRestriction.sum _ fun c => ?_) x ?_
    · exact (smf ((σ₀ c : G × Gf)⁻¹.2 * y)).shL (σ₀ c : G × Gf)⁻¹.1
    · filter_upwards [hN] with w hw
      refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
      simpa using (⟨σ₀ c, hσ₀ c, w, hw, hc⟩ : c ∈ {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ N, f₀ ((γ : G × Gf)⁻¹ * (w, y)) ≠ 0})
  have fI : ∀ a a', RightTranslationInvariant z J a = RightTranslationInvariant z J a' → f₀ a / tot σ₀ f₀ a = f₀ a' / tot σ₀ f₀ a' := fun a a' e => by
    rw [finv a a' e, ginv a a' e]
  refine ⟨fun a => f₀ a / tot σ₀ f₀ a, fun a => div_nonneg (fnn a) (gpos a).le, fun y => ?_, fun q hq x => ?_, fun j t x => ?_,
    fun u hu x => ?_, fun x => ?_, fun σ hσ x => hA.norm_sum finv hσ₀ hσ (supp σ hσ x) (gpos x)⟩
  · simp only [div_eq_mul_inv]
    refine (smf y).mul ((gsm y).comp_at (f := fun t : ℝ => t⁻¹) fun x => ?_)
    filter_upwards [isOpen_ne.mem_nhds (gpos (x, y)).ne'] with v hv using contDiffAt_inv ℝ hv
  · refine fI (x.1 * q, x.2) x ((Ph_eq_iff_inv_mul_mem z J _ _).2 ⟨⟨1, one_mem _, q⁻¹, inv_mem hq, ?_⟩, ?_⟩)
    all_goals simp [one_mem]
  · refine fI (x.1 * S.ex (z.Z j) t, x.2) x ((Ph_eq_iff_inv_mul_mem z J _ _).2 ⟨⟨(S.ex (z.Z j) t)⁻¹, inv_mem (Subgroup.subset_closure ⟨j, t, rfl⟩), 1, one_mem _, ?_⟩, ?_⟩)
    all_goals simp [one_mem]
  · refine fI (x.1, x.2 * u) x ((Ph_eq_iff_inv_mul_mem z J _ _).2 ⟨⟨1, one_mem _, 1, one_mem _, ?_⟩, ?_⟩)
    · simp
    · simpa using inv_mem (show u ∈ J from hu)
  · obtain ⟨N, hN, fN⟩ := LF x
    refine ⟨N, hN, fN.subset ?_⟩
    rintro _ ⟨γ, rfl, w, hw, e⟩
    exact ⟨γ, rfl, w, hw, left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using e)⟩
end InvariantBumpFunction
namespace BasicFormResolution
theorem invariantPartitionOfUnity_holds : InvariantPartitionOfUnity := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ Γ r z Γ₀ 𝒢 _ _ i p π L₀ h
  exact InvariantBumpFunction.main h
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ResolutionComparisonInjective
open KernelRepresentationShift
def resolutionOfComplex₂ {T Γ : Type} [CommRing T] [Group Γ] (R : RepComplex T Γ) (h : ∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom)
    (a : ∀ k, Acyc (R.X k)) : AcyclicResolution₂ T Γ where
  M := kerRep (R.d 0)
  X := R.X
  d := R.d
  e := kerIncl (R.d 0)
  sq := R.sq
  inj := kerIncl_inj _
  ex0 v := ⟨fun h => kerIncl_range _ v h, fun ⟨z, hz⟩ => hz ▸ kerIncl_zero _ z⟩
  ex := h
  ac k j x := a k j x
theorem map_inj {T Γ : Type} [CommRing T] [Group Γ] {A B : Rep.{0} T Γ} (f : A ⟶ B) (hf : IsIso f) (n : ℕ) :
    Function.Injective (map (.id Γ) f n) := by
  have h : IsIso ((functor T Γ n).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((functor T Γ n).map f)))
end ResolutionComparisonInjective
open KernelRepresentationShift ResolutionComparisonInjective

theorem retractAcyclic_holds : RetractAcyclic := fun T Γ _ _ M σ h1 h2 k x => ContractionAcyclic.acyc_core M σ h1 h2 k x

theorem res_holds : Res := by
  intro T Γ _ _ M R e hi h0 hex hac
  let Q : AcyclicResolution₂ T Γ := { M := M, X := R.X, d := R.d, e := e, sq := R.sq, inj := hi, ex0 := h0, ex := hex, ac := fun k j x => hac k j x }
  refine ⟨fun k => AcyclicResolution₂.cl k Q, fun k x => ?_, fun k v v' t a b c d => cl_lin k Q v v' t ⟨a, b⟩ ⟨c, d⟩,
    fun v a b c => cl_zero Q v ⟨a, b⟩ c, fun k v a b => cl_ker k Q v ⟨a, b⟩⟩
  obtain ⟨v, hv, e⟩ := cl_surj k Q x
  exact ⟨v, hv.1, hv.2, e⟩

theorem cmp_holds : Cmp := by
  intro Γ _ R R' f hf hac hex hex' hinj hsurj
  refine ⟨hinj, fun k v u' hv hd hu' hdu' => ?_⟩
  let Q := resolutionOfComplex₂ R hex (fun k => (hac k).1)
  let Q' := resolutionOfComplex₂ R' hex' (fun k => (hac k).2)
  let F : AcyclicResolution₂.Mor Q Q' :=
    { fM := kerLift (R'.d 0) (kerIncl (R.d 0) ≫ f 0) (fun (w : kerRep (R.d 0)) => by
        show (R'.d 0).hom ((f 0).hom ((kerIncl (R.d 0)).hom w)) = 0
        rw [← hf, kerIncl_zero, map_zero])
      f := f
      comm := hf
      comm_e := fun m => rfl }
  have fi : Function.Injective F.fM.hom := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    apply kerIncl_inj (R.d 0)
    have h0 : (f 0).hom ((kerIncl (R.d 0)).hom m) = 0 := congrArg (kerIncl (R'.d 0)).hom hm
    rw [hinj _ (kerIncl_zero _ m) h0]
    rfl
  have fs : Function.Surjective F.fM.hom := by
    intro m'
    obtain ⟨w, hw, e⟩ := hsurj _ (kerIncl_zero _ m')
    exact ⟨⟨w, hw⟩, kerIncl_inj (R'.d 0) e⟩
  have : Mono F.fM := (Rep.mono_iff_injective _).2 fi
  have : Epi F.fM := (Rep.epi_iff_surjective _).2 fs
  have : IsIso F.fM := isIso_of_mono_of_epi _
  have mi := map_inj F.fM this (k + 1)
  have hz : Q.IsClosedInvariant₂ (k + 1) v := ⟨hv, hd⟩
  have hz1 : ∀ γ, (R'.X (k + 1)).ρ γ ((f (k + 1)).hom v) = (f (k + 1)).hom v :=
    fun γ => by rw [← Rep.hom_comm_apply, hv γ]
  have hz2 : (R'.d (k + 1)).hom ((f (k + 1)).hom v) = 0 := by rw [← hf, hd, map_zero]
  have hz' : Q'.IsClosedInvariant₂ (k + 1) ((f (k + 1)).hom v) := ⟨hz1, hz2⟩
  have c' : AcyclicResolution₂.cl (k + 1) Q' ((f (k + 1)).hom v) = 0 := (cl_ker k Q' _ hz').2 ⟨u', hu', hdu'⟩
  rw [show (f (k + 1)).hom v = (F.f (k + 1)).hom v from rfl, cl_nat (k + 1) Q Q' F v hz] at c'
  exact (cl_ker k Q v hz).1 (mi (c'.trans (map_zero _).symm))
theorem star_holds : Star := fun ι _ _ => CliffordFockStar.star_core ι
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormResolutionAcyclic
open CentrelessPartitionOfUnity FormTranslation FormComplexRepresentation
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {f : G × Gf → ℝ}
def sg (f : G × Gf → ℝ) (F : Γ → Frm G Gf ι) : Frm G Gf ι := fun x => ∑ᶠ γ : Γ, f ((γ : G × Gf)⁻¹ * x) • F γ x
theorem weightedSum_eq_finset_sum {T : Finset Γ} {x : G × Gf} (hT : ∀ γ : Γ, f ((γ : G × Gf)⁻¹ * x) ≠ 0 → γ ∈ T) (F : Γ → Frm G Gf ι) :
    sg f F x = ∑ γ ∈ T, f ((γ : G × Gf)⁻¹ * x) • F γ x :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hT γ fun h => hγ (by simp [h])
theorem fin_at (h : SmoothPartitionOfUnityMod S Γ L f) (x : G × Gf) : {γ : Γ | f ((γ : G × Gf)⁻¹ * x) ≠ 0}.Finite := by
  obtain ⟨W, hW, hf⟩ := h.lf x
  exact hf.subset fun γ hγ => ⟨x.1, mem_of_mem_nhds hW, hγ⟩
theorem mem_at (h : SmoothPartitionOfUnityMod S Γ L f) (x : G × Gf) (γ : Γ) (hγ : f ((γ : G × Gf)⁻¹ * x) ≠ 0) : γ ∈ (fin_at h x).toFinset :=
  (fin_at h x).mem_toFinset.2 hγ
theorem f_K (h : SmoothPartitionOfUnityMod S Γ L f) {k : G} (hk : k ∈ S.K) (γ : G × Gf) (x : G × Gf) :
    f (γ⁻¹ * (x.1 * k, x.2)) = f (γ⁻¹ * x) := by
  rw [← h.rK k hk (γ⁻¹ * x)]
  exact congrArg f (Prod.ext (by simp [mul_assoc]) rfl)
theorem f_L (h : SmoothPartitionOfUnityMod S Γ L f) {u : Gf} (hu : u ∈ L.K) (γ : G × Gf) (x : G × Gf) :
    f (γ⁻¹ * (x.1, x.2 * u)) = f (γ⁻¹ * x) := by
  rw [← h.rL u hu (γ⁻¹ * x)]
  exact congrArg f (Prod.ext rfl (by simp [mul_assoc]))
theorem mv_sum {I : Type} (M : Matrix (Finset ι) (Finset ι) ℂ) (T : Finset I) (v : I → Finset ι → ℂ) :
    M *ᵥ ∑ γ ∈ T, v γ = ∑ γ ∈ T, M *ᵥ v γ := map_sum (Matrix.mulVecLin M) v T
theorem form_sg_of_forall_form (h : SmoothPartitionOfUnityMod S Γ L f) {F : Γ → Frm G Gf ι} (hF : ∀ γ, Form S ⊥ L (F γ)) : Form S ⊥ L (sg f F) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u x => ?_⟩, fun y x₀ => ?_⟩
  · rw [weightedSum_eq_finset_sum (T := (fin_at h x).toFinset) (fun γ hγ => mem_at h x γ (by rwa [f_K h hk] at hγ)),
      weightedSum_eq_finset_sum (mem_at h x), mv_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mulVec_smul, f_K h hk, (hF γ).1.eqK k hk x]
  · rw [weightedSum_eq_finset_sum (T := (fin_at h x).toFinset) (fun γ hγ => mem_at h x γ (by rwa [f_L h u.2] at hγ)),
      weightedSum_eq_finset_sum (mem_at h x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [f_L h u.2, (hF γ).1.lev u x, smul_comm]
  · obtain ⟨W, hW, hfin⟩ := h.lf (x₀, y)
    have hs : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun w => ∑ γ ∈ hfin.toFinset, f ((γ : G × Gf)⁻¹ * (w, y)) • F γ (w, y) :=
      IsLocallySmoothRestriction.sum _ fun γ => IsLocallySmoothRestriction.smul ((h.sm (((γ : G × Gf)⁻¹).2 * y)).shL ((γ : G × Gf)⁻¹).1) ((hF γ).2 y)
    obtain ⟨Fn, hFn, hev⟩ := hs x₀
    refine ⟨Fn, hFn, (hev.and hW).mono fun w hw => ?_⟩
    rw [← hw.1]
    exact weightedSum_eq_finset_sum (fun γ hγ => hfin.mem_toFinset.2 ⟨w, hw.2, hγ⟩) F
theorem degr_sg_of_forall_degr (h : SmoothPartitionOfUnityMod S Γ L f) {k : ℕ} {F : Γ → Frm G Gf ι} (hF : ∀ γ, HasDegree₂ k (F γ)) : HasDegree₂ k (sg f F) := by
  intro x P hP
  rw [weightedSum_eq_finset_sum (mem_at h x), Finset.sum_apply]
  exact Finset.sum_eq_zero fun γ _ => by simp [hF γ x P hP]
theorem weightedSum_add (h : SmoothPartitionOfUnityMod S Γ L f) (F F' : Γ → Frm G Gf ι) : sg f (F + F') = sg f F + sg f F' := by
  funext x
  simp only [Pi.add_apply, weightedSum_eq_finset_sum (mem_at h x), ← Finset.sum_add_distrib, smul_add]
theorem weightedSum_const (h : SmoothPartitionOfUnityMod S Γ L f) (c : Frm G Gf ι) : sg f (fun _ : Γ => c) = c := by
  funext x
  rw [weightedSum_eq_finset_sum (mem_at h x), ← Finset.sum_smul]
  have := h.sum x
  rw [finsum_eq_sum_of_support_subset (s := (fin_at h x).toFinset) _ fun γ hγ => mem_at h x γ hγ] at this
  rw [this, one_smul]
theorem weightedSum_translate (F : Γ → Frm G Gf ι) (γ₀ : Γ) (x : G × Gf) :
    sg f (fun γ => transl (γ₀ : G × Gf) (F (γ₀⁻¹ * γ))) x = sg f F ((γ₀ : G × Gf)⁻¹ * x) := by
  unfold sg
  rw [← finsum_comp_equiv (Equiv.mulLeft γ₀)]
  refine finsum_congr fun δ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  rfl
variable (L) in
def partitionSumHom (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) : (Γ → sp S L (ι := ι) k) →+ sp S L (ι := ι) k :=
  AddMonoidHom.mk' (fun F => ⟨sg f fun γ => (F γ).1, form_sg_of_forall_form h fun γ => (F γ).2.1, degr_sg_of_forall_degr h fun γ => (F γ).2.2⟩)
    fun F F' => Subtype.ext (weightedSum_add h (fun γ => (F γ).1) fun γ => (F' γ).1)
theorem acyc (hA : RetractAcyclic) (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) : Acyc (Rep.of (rho S L Γ (ι := ι) k)) := by
  refine hA ℂ Γ (Rep.of (rho S L Γ k)) (partitionSumHom L h k) (fun F γ₀ => ?_) fun v => ?_
  · refine Subtype.ext (funext fun x => ?_)
    exact weightedSum_translate (fun γ => (F γ : sp S L (ι := ι) k).1) γ₀ x
  · exact Subtype.ext (weightedSum_const h _)
end FormResolutionAcyclic
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DualResolutionAcyclic
open CentrelessPartitionOfUnity FormTranslation FormComplexRepresentation CompactSupportCodifferential DualFormComplex FormPairingChainMap UnfoldingIntegrationByParts
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {f : G × Gf → ℝ}
def mf (f : G × Gf → ℝ) (γ : G × Gf) (y : Gf) (φ : G → Finset ι → ℂ) : G → Finset ι → ℂ :=
  fun x => f (γ⁻¹ * (x, y)) • φ x
theorem mf_mem_Ck (h : SmoothPartitionOfUnityMod S Γ L f) (γ : G × Gf) (y : Gf) {k : ℕ} {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S k) :
    mf f γ y φ ∈ TestFormsOfDegree S k := by
  refine ⟨IsLocallySmoothRestriction.smul ((h.sm (γ⁻¹.2 * y)).shL γ⁻¹.1) hφ.1, fun m hm x => ?_, ?_, fun x P hP => ?_⟩
  · have := FormResolutionAcyclic.f_K h hm γ (x, y)
    simp only at this
    simp only [mf, this, Matrix.mulVec_smul, hφ.2.1 m hm x]
  · exact hφ.2.2.1.mono (Function.support_subset_iff'.2 fun x hx => by simp [mf, Function.notMem_support.1 hx])
  · simp [mf, hφ.2.2.2 x P hP]
theorem fin_sup (h : SmoothPartitionOfUnityMod S Γ L f) (y : Gf) {K : Set G} (hK : IsCompact K) :
    {γ : Γ | ∃ w ∈ K, f ((γ : G × Gf)⁻¹ * (w, y)) ≠ 0}.Finite := by
  choose W hW hf using fun x : G => h.lf (x, y)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover W (fun x _ => hW x)
  refine (t.finite_toSet.biUnion fun x _ => hf x).subset ?_
  rintro γ ⟨w, hw, hne⟩
  obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.1 (ht hw)
  exact Set.mem_iUnion₂.2 ⟨x, hx, w, hwx, hne⟩
def tF (h : SmoothPartitionOfUnityMod S Γ L f) (y : Gf) {k : ℕ} (φ : TestFormsOfDegree S (ι := ι) k) (γ : Γ) : TestFormsOfDegree S (ι := ι) k :=
  ⟨mf f γ y φ.1, mf_mem_Ck h γ y φ.2⟩
theorem tF_finite (h : SmoothPartitionOfUnityMod S Γ L f) (y : Gf) {k : ℕ} (φ : TestFormsOfDegree S (ι := ι) k) : {γ : Γ | tF h y φ γ ≠ 0}.Finite := by
  refine (fin_sup h y φ.2.2.2.1.isCompact).subset fun γ hγ => ?_
  by_contra hn
  apply hγ
  apply Subtype.ext; funext x
  by_cases hx : x ∈ tsupport φ.1
  · have : f ((γ : G × Gf)⁻¹ * (x, y)) = 0 := by
      by_contra h0; exact hn ⟨x, hx, h0⟩
    simp [tF, mf, this]
  · simp [tF, mf, image_eq_zero_of_notMem_tsupport hx]
theorem sum_fin {k : ℕ} (h : SmoothPartitionOfUnityMod S Γ L f) (F : Γ → sp' S L (ι := ι) k) (y : Gf) (φ : TestFormsOfDegree S (ι := ι) k) :
    (Function.support fun γ => (F γ).1 y (tF h y φ γ)).Finite :=
  (tF_finite h y φ).subset fun γ hγ hz => hγ (by simp only [show tF h y φ γ = 0 from hz, map_zero])
def partitionSumFunctional {k : ℕ} (h : SmoothPartitionOfUnityMod S Γ L f) (F : Γ → sp' S L (ι := ι) k) (y : Gf) : Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k) where
  toFun φ := ∑ᶠ γ, (F γ).1 y (tF h y φ γ)
  map_add' φ ψ := by
    rw [← finsum_add_distrib (sum_fin h F y φ) (sum_fin h F y ψ)]
    refine finsum_congr fun γ => ?_
    rw [← map_add]; congr 1
    apply Subtype.ext; funext x; simp [tF, mf]
  map_smul' s φ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_finsum]
    refine finsum_congr fun γ => ?_
    rw [← smul_eq_mul, ← map_smul]; congr 1
    apply Subtype.ext; funext x; simp only [tF, mf, Submodule.coe_smul, Pi.smul_apply]; rw [smul_comm]
theorem tF_level (h : SmoothPartitionOfUnityMod S Γ L f) (u : L.K) (y : Gf) {k : ℕ} (φ : TestFormsOfDegree S (ι := ι) k) (γ : Γ) :
    tF h (y * u) φ γ = tF h y φ γ := by
  apply Subtype.ext; funext x
  have := FormResolutionAcyclic.f_L h u.2 (γ : G × Gf) (x, y)
  simp only at this
  simp only [tF, mf, this]
variable (L) in
def partitionSumDualHom (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) : (Γ → sp' S L (ι := ι) k) →+ sp' S L (ι := ι) k :=
  AddMonoidHom.mk' (fun F => ⟨fun y => partitionSumFunctional h F y, fun u y => by
      ext φ
      change ∑ᶠ γ, (F γ).1 (y * u) (tF h (y * u) φ γ) = (L.χ u : ℂ) * ∑ᶠ γ, (F γ).1 y (tF h y φ γ)
      rw [mul_finsum]
      refine finsum_congr fun γ => ?_
      rw [tF_level, (F γ).2 u y]; rfl⟩)
    fun F F' => by
      apply Subtype.ext; funext y; ext φ
      exact finsum_add_distrib (sum_fin h F y φ) (sum_fin h F' y φ)
theorem partitionSumDualHom_apply (h : SmoothPartitionOfUnityMod S Γ L f) {k : ℕ} (F : Γ → sp' S L (ι := ι) k) (y φ) :
    (partitionSumDualHom L h k F).1 y φ = ∑ᶠ γ, (F γ).1 y (tF h y φ γ) := rfl
theorem sgm_of_const (h : SmoothPartitionOfUnityMod S Γ L f) {k : ℕ} (v : sp' S L (ι := ι) k) : partitionSumDualHom L h k (fun _ => v) = v := by
  apply Subtype.ext; funext y; ext φ
  rw [partitionSumDualHom_apply, finsum_eq_sum_of_support_subset (s := (tF_finite h y φ).toFinset) _ fun γ hγ => by
    refine (tF_finite h y φ).mem_toFinset.2 fun hz => hγ ?_
    simp only [show tF h y φ γ = 0 from hz, map_zero], ← map_sum]
  congr 1
  apply Subtype.ext; funext x
  by_cases hx : φ.1 x = 0
  · simp [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, tF, mf, hx]
  have hs := h.sum (x, y)
  rw [finsum_eq_sum_of_support_subset (s := (tF_finite h y φ).toFinset) _ fun γ hγ => by
    refine (tF_finite h y φ).mem_toFinset.2 fun hz => hγ ?_
    have := congrFun (congrArg Subtype.val (show tF h y φ γ = 0 from hz)) x
    simpa [tF, mf, hx] using this] at hs
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, tF, mf]
  rw [← Finset.sum_smul]
  exact (congrArg (· • φ.1 x) hs).trans (one_smul ℝ _)
theorem acyc (hA : RetractAcyclic) (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) : Acyc (Rep.of (rho' S L Γ (ι := ι) k)) := by
  refine hA ℂ Γ (Rep.of (rho' S L Γ k)) (partitionSumDualHom L h k) (fun F γ₀ => ?_) fun v => sgm_of_const h v
  apply Subtype.ext; funext y; ext φ
  change ∑ᶠ γ, _ = (partitionSumDualHom L h k F).1 _ _
  rw [partitionSumDualHom_apply, ← finsum_comp_equiv (Equiv.mulLeft γ₀)]
  refine finsum_congr fun δ => ?_
  change ((F (γ₀⁻¹ * (γ₀ * δ))).1 _ _) = _
  rw [inv_mul_cancel_left]
  congr 1
  apply Subtype.ext; funext x
  have e : (((γ₀ * δ : Γ) : G × Gf))⁻¹ * ((γ₀ : G × Gf).1 * x, y) = (δ : G × Gf)⁻¹ * (x, (γ₀ : G × Gf).2⁻¹ * y) :=
    Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
  change f (((γ₀ * δ : Γ) : G × Gf)⁻¹ * ((γ₀ : G × Gf).1 * x, y)) • φ.1 ((γ₀ : G × Gf).1 * x) =
    f ((δ : G × Gf)⁻¹ * (x, (γ₀ : G × Gf).2⁻¹ * y)) • φ.1 ((γ₀ : G × Gf).1 * x)
  rw [e]
end DualResolutionAcyclic
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormExtensionLevel
abbrev TrivialUnitLevel : ArithmeticGroupCohomology.Level ℂ PUnit := ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup PUnit)
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
def slc (c : Frm G Gf ι) (y : Gf) : Frm G PUnit ι := fun x => c (x.1, y)
theorem form_slc_of_form {c : Frm G Gf ι} (h : Form S ⊥ L c) (y : Gf) : Form S ⊥ TrivialUnitLevel (slc c y) :=
  ⟨⟨fun k hk x => h.1.eqK k hk (x.1, y), fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul],
    fun u x => by
      show c (x.1, y) = ((1 : ℂˣ) : ℂ) • c (x.1, y)
      simp⟩, fun _ => h.2 y⟩
theorem dExt_slc_comm (c : Frm G Gf ι) (y : Gf) : dExt S (slc c y) = slc (dExt S c) y := by
  funext x; rfl
def part (k : ℕ) (c : Frm G Gf ι) : Frm G Gf ι := fun x P => if P.card = k then c x P else 0
def below (n : ℕ) (c : Frm G Gf ι) : Frm G Gf ι := fun x P => if P.card < n then c x P else 0
theorem below_succ (n : ℕ) (c : Frm G Gf ι) : below n.succ c = (1 : ℂ) • part n c + below n c := by
  funext x P
  simp only [below, part, Pi.add_apply, Pi.smul_apply, one_smul]
  rcases lt_trichotomy P.card n with h | h | h
  · simp [h, h.ne, Nat.lt_succ_of_lt h]
  · simp [h]
  · simp [h.ne', Nat.not_lt.2 h.le, Nat.not_lt.2 (Nat.succ_le_of_lt h)]
theorem homog (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {β : Frm G Gf ι} (hβ : Form S ⊥ L β) {k : ℕ}
    (hd : HasDegree₂ (k + 1) (dExt S β)) : dExt S (part k β) = dExt S β := by
  obtain ⟨hlin, hc, -⟩ := hC G A ι κ Gf S hl ⊥ L
  have hp : ∀ n, Form S ⊥ L (part n β) := fun n => (hc β hβ).2.2.2.2.2.2.1 n
  have key : ∀ n, Form S ⊥ L (below n β) ∧ ∀ x P, P.card = k + 1 →
      dExt S (below n β) x P = if k < n then dExt S (part k β) x P else 0 := by
    intro n
    induction n with
    | zero =>
      have e : below 0 β = 0 := by funext x P; simp [below]
      rw [e]
      exact ⟨FormComplexRepresentation.form_zero S L, fun x P _ => by simp [FormComplexRepresentation.dExt_zero]⟩
    | succ n ih =>
      rw [below_succ]
      obtain ⟨h1, h2, -⟩ := hlin (part n β) (below n β) 1 (hp n) ih.1
      refine ⟨h1, fun x P hP => ?_⟩
      rw [h2]
      simp only [Pi.add_apply, Pi.smul_apply, one_smul, ih.2 x P hP]
      have hdeg : HasDegree₂ (n + 1) (dExt S (part n β)) :=
        ((hc _ (hp n)).2.2.2.2.2.1 n fun x P hP => if_neg hP).1
      by_cases hn : n = k
      · subst hn; simp
      · rw [hdeg x P (by omega), zero_add]
        by_cases h : k < n
        · simp [h, Nat.lt_succ_of_lt h]
        · have : ¬ k < n + 1 := by omega
          simp [h, this]
  have hk := (key (max (Fintype.card ι + 1) (k + 1))).2
  have e' : below (max (Fintype.card ι + 1) (k + 1)) β = β := by
    funext x P
    have : P.card < max (Fintype.card ι + 1) (k + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.card_le_univ P)) (le_max_left _ _)
    exact if_pos this
  rw [e'] at hk
  funext x P
  by_cases hP : P.card = k + 1
  · rw [hk x P hP, if_pos (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))]
  · rw [hd x P hP]
    exact ((hc _ (hp k)).2.2.2.2.2.1 k fun x P hP => if_neg hP).1 x P hP
theorem prim (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hs : IsStarShapedChart S) {c : Frm G PUnit ι} {k : ℕ} (h : Form S ⊥ TrivialUnitLevel c)
    (hd : HasDegree₂ (k + 1) c) (h0 : dExt S c = 0) : ∃ β, Form S ⊥ TrivialUnitLevel β ∧ HasDegree₂ k β ∧ dExt S β = c := by
  obtain ⟨β, hβ, e⟩ := ((hP hC star_holds G A ι κ PUnit S lGrp_punit hs inferInstance).1 c (k + 1) h hd h0).2
    (Nat.succ_ne_zero k)
  refine ⟨part k β, (((hC G A ι κ PUnit S lGrp_punit ⊥ TrivialUnitLevel).2.1 β hβ).2.2.2.2.2.2.1 k), fun x P hP => if_neg hP, ?_⟩
  rw [homog S TrivialUnitLevel hC lGrp_punit hβ (by rw [e]; exact hd), e]
def rp (y : Gf) : Gf := (QuotientGroup.mk y : Gf ⧸ L.K).out
def cu (y : Gf) : L.K := ⟨(rp L y)⁻¹ * y, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
theorem cosetRep_mul_level (y : Gf) (u : L.K) : rp L (y * u) = rp L y := by
  unfold rp; rw [QuotientGroup.mk_mul_of_mem _ u.2]
theorem cosetComponent_mul (y : Gf) (u : L.K) : cu L (y * u) = cu L y * u :=
  Subtype.ext (by simp [cu, cosetRep_mul_level, mul_assoc])
theorem rp_mul_cu_eq_self (y : Gf) : rp L y * (cu L y : Gf) = y := by simp [cu]
theorem ext_form (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hl : HasCompactOpenSubgroupBasis Gf) (hs : IsStarShapedChart S) {c : Frm G Gf ι} {k : ℕ} (hc : Form S ⊥ L c)
    (hd : HasDegree₂ (k + 1) c) (h0 : dExt S c = 0) : ∃ β, Form S ⊥ L β ∧ HasDegree₂ k β ∧ dExt S β = c := by
  choose b hbF hbD hbE using fun y => prim S hC hP hs (form_slc_of_form S L hc y) (fun x P => hd _ P)
    (by rw [dExt_slc_comm, h0]; rfl)
  have hF : Form S ⊥ L fun x => ((L.χ (cu L x.2) : ℂˣ) : ℂ) • b (rp L x.2) (x.1, PUnit.unit) := by
    refine ⟨⟨fun k hk x => ?_, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u x => ?_⟩, fun y => ?_⟩
    · simp only [Matrix.mulVec_smul]
      rw [(hbF (rp L x.2)).1.eqK k hk (x.1, PUnit.unit)]
    · simp only [cosetComponent_mul, cosetRep_mul_level, map_mul, Units.val_mul, mul_smul]
      rw [smul_comm]
    · exact ((hbF (rp L y)).2 PUnit.unit).comp (contDiff_const_smul ((L.χ (cu L y) : ℂˣ) : ℂ))
  refine ⟨_, hF, fun x P hP => by simp [hbD _ _ P hP], ?_⟩
  funext x
  obtain ⟨-, h2, -⟩ := ((hC G A ι κ PUnit S lGrp_punit ⊥ TrivialUnitLevel).1 (b (rp L x.2)) 0 ((L.χ (cu L x.2) : ℂˣ) : ℂ) (hbF _)
    (FormComplexRepresentation.form_zero S TrivialUnitLevel))
  have e : dExt S (fun x : G × Gf => ((L.χ (cu L x.2) : ℂˣ) : ℂ) • b (rp L x.2) (x.1, PUnit.unit)) x =
      dExt S (((L.χ (cu L x.2) : ℂˣ) : ℂ) • b (rp L x.2) + 0) (x.1, PUnit.unit) := by
    simp only [dExt, dRight, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_zero]
  rw [e, h2, hbE, FormComplexRepresentation.dExt_zero]
  have := hc.1.lev (cu L x.2) (x.1, rp L x.2)
  simp only [rp_mul_cu_eq_self] at this
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_zero, slc]
  exact this.symm
end FormExtensionLevel
end LocallySymmetricDeRham
end
end
section
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem exR_holds : DualityExactnessStatements.ExR := fun hC hP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl hs L c k hc hd h0 =>
  FormExtensionLevel.ext_form S L hC hP hl hs hc hd h0
theorem ker0_holds : DualityExactnessStatements.ClosedFunctionsConstant := fun hC hP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl hs L c hc hd h0 x x' y =>
  ((hP hC star_holds G A ι κ PUnit S FormExtensionLevel.lGrp_punit hs inferInstance).1 (FormExtensionLevel.slc c y) 0 (FormExtensionLevel.form_slc_of_form S L hc y)
    (fun z P => hd _ P) (by rw [FormExtensionLevel.dExt_slc_comm, h0]; rfl)).1 rfl (x, PUnit.unit) (x', PUnit.unit)
theorem acR_of_invariantPartitionOfUnity (hP : BasicFormResolution.InvariantPartitionOfUnity) : DualityExactnessStatements.AcR := fun hC hA G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl g L hO hK h k => by
  obtain ⟨f, hf⟩ := CentrelessPartitionOfUnity.exists_smoothPartitionOfUnityMod S g L hP hl hO hK
  exact FormResolutionAcyclic.acyc hA hf k
end LocallySymmetricDeRham
end
end
section
open scoped Matrix ComplexConjugate
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CompactSupportHomogeneous
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap FormExtensionLevel
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)

def up (φ : G → Finset ι → ℂ) : Frm G PUnit ι := fun x => φ x.1
def dn (c : Frm G PUnit ι) : G → Finset ι → ℂ := fun x => c (x, PUnit.unit)
variable {S} {φ : G → Finset ι → ℂ} {k : ℕ}
theorem up_form (h : φ ∈ TestFormsOfDegree S k) : Form S ⊥ TrivialUnitLevel (up φ) :=
  ⟨⟨fun m hm x => h.2.1 m hm x.1, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul],
    fun u x => by
      show φ x.1 = ((1 : ℂˣ) : ℂ) • φ x.1
      simp⟩, fun _ => h.1⟩
theorem up_deg (h : φ ∈ TestFormsOfDegree S k) : HasDegree₂ k (up φ) := fun x P hP => h.2.2.2 _ P hP
theorem up_cpt (h : HasCompactSupport φ) : HasCompactSupportMod ⊥ (up φ) :=
  ⟨tsupport φ ×ˢ Set.univ, h.isCompact.prod isCompact_univ, fun x hx =>
    ⟨1, one_mem _, x, ⟨subset_tsupport _ hx, trivial⟩, (one_mul x).symm⟩⟩
theorem dn_cpt {c : Frm G PUnit ι} (hC : HasCompactSupportMod ⊥ c) : HasCompactSupport (dn c) := by
  obtain ⟨Q, hQ, e⟩ := hC
  refine HasCompactSupport.intro (hQ.image continuous_fst) fun x hx => ?_
  by_contra n
  obtain ⟨γ, hγ, q, hq, eq⟩ := e (x, PUnit.unit) n
  rw [Subgroup.mem_bot.1 hγ, one_mul] at eq
  exact hx ⟨q, hq, by rw [← eq]⟩
theorem dn_mem {c : Frm G PUnit ι} (hF : Form S ⊥ TrivialUnitLevel c) (hD : HasDegree₂ k c) (hC : HasCompactSupportMod ⊥ c) : dn c ∈ TestFormsOfDegree S k :=
  ⟨hF.2 _, fun m hm x => hF.1.eqK m hm (x, PUnit.unit), dn_cpt hC, fun x P hP => hD _ P hP⟩
variable (S)
theorem ch (hC : Calc) : TestFormCodifferentialProperties (ι := ι) S := by
  obtain ⟨hlin, hc, -⟩ := hC G A ι κ PUnit S lGrp_punit ⊥ TrivialUnitLevel
  refine ⟨fun k φ h => ?_, fun k φ ψ s h h' => ?_, fun k φ h => ?_⟩
  · have F := up_form h
    have := hc (up φ) F
    exact dn_mem this.2.1 (this.2.2.2.2.2.1 (k + 1) (up_deg h)).2.1 (this.2.2.2.2.1 (up_cpt h.2.2.1)).2
  · funext x
    exact congrFun (hlin (up φ) (up ψ) s (up_form h) (up_form h')).2.2 (x, PUnit.unit)
  · funext x
    exact congrFun (hc (up φ) (up_form h)).2.2.2.1 (x, PUnit.unit)
variable {S}
theorem part_cpt {Γ : Subgroup (G × Gf)} {β : Frm G Gf ι} (n : ℕ) (h : HasCompactSupportMod Γ β) : HasCompactSupportMod Γ (part n β) := by
  obtain ⟨Q, hQ, e⟩ := h
  refine ⟨Q, hQ, fun x hx => e x fun z => hx ?_⟩
  funext P
  simp [part, z]
variable (S)
theorem homogC (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {β : Frm G Gf ι} (hβ : Form S ⊥ L β) {m : ℕ}
    (hd : HasDegree₂ m (dCod S β)) : dCod S (part (m + 1) β) = dCod S β := by
  obtain ⟨hlin, hc, -⟩ := hC G A ι κ Gf S hl ⊥ L
  have hp : ∀ n, Form S ⊥ L (part n β) := fun n => (hc β hβ).2.2.2.2.2.2.1 n
  have hdg : ∀ n, HasDegree₂ n (part n β) := fun n x P hP => if_neg hP
  have z0 : dCod S (0 : Frm G Gf ι) = 0 := by funext x; simp [dCod, dRight]
  have key : ∀ n, Form S ⊥ L (below n β) ∧ ∀ x P, P.card = m →
      dCod S (below n β) x P = if m + 1 < n then dCod S (part (m + 1) β) x P else 0 := by
    intro n
    induction n with
    | zero =>
      have e : below 0 β = 0 := by funext x P; simp [below]
      rw [e]
      exact ⟨FormComplexRepresentation.form_zero S L, fun x P _ => by simp [z0]⟩
    | succ n ih =>
      rw [below_succ]
      obtain ⟨-, -, h2⟩ := hlin (part n β) (below n β) 1 (hp n) ih.1
      obtain ⟨h1, -, -⟩ := hlin (part n β) (below n β) 1 (hp n) ih.1
      refine ⟨h1, fun x P hP => ?_⟩
      rw [h2]
      simp only [Pi.add_apply, one_smul, ih.2 x P hP]
      have hdeg := (hc _ (hp n)).2.2.2.2.2.1 n (hdg n)
      by_cases hn : n = m + 1
      · subst hn; simp
      · have z : dCod S (part n β) x P = 0 := by
          by_cases n0 : n = 0
          · rw [hdeg.2.2 n0]; rfl
          · exact hdeg.2.1 x P (by omega)
        rw [z, zero_add]
        by_cases h : m + 1 < n
        · simp [h, Nat.lt_succ_of_lt h]
        · have : ¬ m + 1 < n + 1 := by omega
          simp [h, this]
  have hk := (key (max (Fintype.card ι + 1) (m + 2))).2
  have e' : below (max (Fintype.card ι + 1) (m + 2)) β = β := by
    funext x P
    have : P.card < max (Fintype.card ι + 1) (m + 2) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.card_le_univ P)) (le_max_left _ _)
    exact if_pos this
  rw [e'] at hk
  funext x P
  by_cases hP : P.card = m
  · rw [hk x P hP, if_pos (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
  · rw [hd x P hP]
    exact ((hc _ (hp (m + 1))).2.2.2.2.2.1 (m + 1) (hdg _)).2.1 x P (by simpa using hP)
end CompactSupportHomogeneous
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DualDegreeZero
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap CompactSupportHomogeneous FormExtensionLevel
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
def e0 (t : ℂ) : Finset ι → ℂ := fun P => if P = ∅ then t else 0
theorem lam_e0 (a : Matrix ι ι ℝ) (t : ℂ) : complexify₂ (Lam a) *ᵥ (e0 t : Finset ι → ℂ) = e0 t := by
  funext P
  simp only [mulVec, dotProduct, e0, Matrix.map_apply, ExteriorMultiplicationMatrices.Lam_col, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases h : P = ∅ <;> simp [h]
theorem e0_card {t : ℂ} {P : Finset ι} (h : P.card ≠ 0) : (e0 t : Finset ι → ℂ) P = 0 :=
  if_neg fun e => h (by simp [e])
variable (μ : Measure G) [IsTwoSidedHaarMeasure μ]
variable (S) in
theorem exists_test : ∃ φ ∈ TestFormsOfDegree S (ι := ι) 0, ∫ x, φ x ∅ ∂μ ≠ 0 := by
  obtain ⟨ε, e0', hε⟩ := Metric.isOpen_iff.1 S.U_open 0 S.U_zero
  let f : ContDiffBump (0 : ι → ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have ts : tsupport f ⊆ S.U := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hε
  have sf : IsLocallySmoothRestriction S.toLG fun x => f (S.pt x) := S.smooth_pt₂.comp f.contDiff
  have sc : IsLocallySmoothRestriction S.toLG fun x => ((f (S.pt x) : ℝ) : ℂ) := sf.comp Complex.ofRealCLM.contDiff
  have cQ : IsCompact {x | S.act (S.r x) 0 ∈ tsupport f} := S.proper _ ts f.hasCompactSupport.isCompact
  have z : ∀ x, x ∉ {x | S.act (S.r x) 0 ∈ tsupport f} → f (S.pt x) = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport hx
  refine ⟨fun x => e0 (f (S.pt x) : ℝ), ⟨?_, fun m hm x => ?_, ?_, fun x P hP => e0_card hP⟩, ?_⟩
  · refine IsLocallySmoothRestriction.pi fun P => ?_
    by_cases h : P = ∅
    · simpa [e0, h] using sc
    · simpa [e0, h] using smooth_const_lieGroup (L := S.toLG) (0 : ℂ)
  · simp only [S.pt_R hm, lam_e0]
  · refine HasCompactSupport.intro cQ fun x hx => ?_
    funext P
    simp [e0, z x hx]
  · have e : ∀ x : G, (e0 (f (S.pt x) : ℝ) : Finset ι → ℂ) ∅ = ((f (S.pt x) : ℝ) : ℂ) := fun x => if_pos rfl
    simp only [e]
    rw [integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) sf.cont
      (HasCompactSupport.intro cQ z) (fun x => f.nonneg) ?_
    rw [S.pt_one, f.one_of_mem_closedBall (by simp [f]; positivity)]
    exact one_ne_zero
theorem pair0 {a φ : G → Finset ι → ℂ} {t : ℂ} (ha : ∀ x, a x ∅ = t) (hφ : φ ∈ TestFormsOfDegree S (ι := ι) 0) :
    pair μ a φ = t * ∫ x, φ x ∅ ∂μ := by
  rw [pair, ← integral_const_mul]
  congr 1; funext x
  rw [Finset.sum_eq_single ∅ (fun P _ h => by rw [hφ.2.2.2 x P (by simpa using h), mul_zero]) (by simp), ha]
theorem int_test {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S (ι := ι) 0) : Integrable (fun x => φ x ∅) μ := by
  refine Continuous.integrable_of_hasCompactSupport (hφ.1.app ∅).cont (HasCompactSupport.intro hφ.2.2.1 fun x hx => ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]
theorem inj0 (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hl : HasCompactOpenSubgroupBasis Gf) (hs : IsStarShapedChart S) (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : ExteriorDerivativeProperties (ι := ι) S L)
    (c : sp S L (ι := ι) 0) (d0 : dmap h 0 c = 0) (f0 : fmap μ 0 c = 0) : c = 0 := by
  obtain ⟨φ, m, I⟩ := exists_test S μ
  have d1 : dExt S c.1 = 0 := congrArg Subtype.val d0
  have K := ker0_holds hC hP G A ι κ Gf S hl hs L c.1 c.2.1 c.2.2 d1
  have v : ∀ y, c.1 (1, y) ∅ = 0 := fun y => by
    have e := congrArg (fun F : sp' S L (ι := ι) 0 => F.1 y ⟨φ, m⟩) f0
    have e' : pair μ (fun x => c.1 (x, y)) φ = 0 := e
    rw [pair0 μ (t := c.1 (1, y) ∅) (fun x => by rw [K x 1 y]) m] at e'
    exact (mul_eq_zero.1 e').resolve_right I
  apply Subtype.ext
  funext x P
  by_cases hp : P = ∅
  · subst hp
    obtain ⟨x, y⟩ := x
    rw [K x 1 y, v]; rfl
  · exact c.2.2 x P (by simpa using hp)
theorem functional_eq_zero_of_integral_eq_zero (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hs : IsStarShapedChart S) (L : ArithmeticGroupCohomology.Level ℂ Gf) (h' : TestFormCodifferentialProperties (ι := ι) S) (F : sp' S L (ι := ι) 0)
    (hF : dualDifferential h' 0 F = 0) (y : Gf) (φ : TestFormsOfDegree S (ι := ι) 0) (I : ∫ x, φ.1 x ∅ ∂μ = 0) : F.1 y φ = 0 := by
  have U := up_form φ.2
  obtain ⟨hlin, hc, -⟩ := hC G A ι κ PUnit S lGrp_punit ⊥ TrivialUnitLevel
  have d0 : dCod S (up φ.1) = 0 := ((hc _ U).2.2.2.2.2.1 0 (up_deg φ.2)).2.2 rfl
  obtain ⟨β, hβ, cβ, eβ⟩ := (hP hC star_holds G A ι κ PUnit S lGrp_punit hs inferInstance).2 μ (up φ.1) 0 U (up_deg φ.2)
    (up_cpt φ.2.2.2.1) d0 fun _ => I
  have hp := (hc β hβ).2.2.2.2.2.2.1 1
  let ψ : TestFormsOfDegree S (ι := ι) 1 := ⟨dn (part 1 β), dn_mem hp (fun x P hP => if_neg hP) (part_cpt _ cβ)⟩
  have e2 := homogC S TrivialUnitLevel hC lGrp_punit hβ (m := 0) (by rw [eβ]; exact up_deg φ.2)
  have e3 : dC h' 0 ψ = φ := Subtype.ext (by
    funext x
    exact (congrFun e2 (x, PUnit.unit)).trans (congrFun eβ (x, PUnit.unit)))
  have := congrArg (fun G : sp' S L (ι := ι) 1 => G.1 y ψ) hF
  rw [← e3]
  exact this
theorem surj0 (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hs : IsStarShapedChart S) (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : ExteriorDerivativeProperties (ι := ι) S L) (h' : TestFormCodifferentialProperties (ι := ι) S)
    (F : sp' S L (ι := ι) 0) (hF : dualDifferential h' 0 F = 0) : ∃ c, dmap h 0 c = 0 ∧ fmap μ 0 c = F := by
  obtain ⟨φ₀, m, I⟩ := exists_test S μ
  set J := ∫ x, φ₀ x ∅ ∂μ with hJ
  let a : Gf → ℂ := fun y => F.1 y ⟨φ₀, m⟩ / J
  have lev : ∀ (u : L.K) y, a (y * u) = (L.χ u : ℂ) * a y := fun u y => by
    simp only [a, F.2 u y, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  have val : ∀ y (φ : TestFormsOfDegree S (ι := ι) 0), F.1 y φ = a y * ∫ x, φ.1 x ∅ ∂μ := fun y φ => by
    set T := ∫ x, φ.1 x ∅ ∂μ with hT
    have z : ∫ x, (φ - (T / J) • (⟨φ₀, m⟩ : TestFormsOfDegree S (ι := ι) 0)).1 x ∅ ∂μ = 0 := by
      have e : ∀ x, (φ - (T / J) • (⟨φ₀, m⟩ : TestFormsOfDegree S (ι := ι) 0)).1 x ∅ = φ.1 x ∅ - (T / J) * φ₀ x ∅ := fun x => rfl
      simp only [e]
      rw [integral_sub (int_test μ φ.2) ((int_test μ m).const_mul _), integral_const_mul, ← hT, ← hJ]
      field_simp
      simp
    have k := functional_eq_zero_of_integral_eq_zero μ hC hP hs L h' F hF y _ z
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at k
    rw [k]; simp only [a]; ring
  let c : Frm G Gf ι := fun x => e0 (a x.2)
  have fc : Form S ⊥ L c := ⟨⟨fun k hk x => lam_e0 _ _, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u x => by
    funext P
    by_cases hp : P = ∅
    · simp [c, e0, hp, lev]
    · simp [c, e0, hp]⟩, fun y => show IsLocallySmoothRestriction S.toLG (fun _ => e0 (a y)) from smooth_const_lieGroup _⟩
  refine ⟨⟨c, fc, fun x P hP => e0_card hP⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · funext x
    simp [exteriorDerivativeMap_apply, dExt, dRight, c]
  · funext y; ext φ
    rw [fmap_apply, pair0 μ (t := a y) (fun x => show e0 (a y) ∅ = a y from if_pos rfl) φ.2, val]
end DualDegreeZero
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DualComplexExact
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap FormExtensionLevel CompactSupportHomogeneous LocallySymmetricDeRham.StarPoincareLemma
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {c : Frm G Gf ι} {R : StarPoincareLemma.ExteriorCoefficients ι →L[ℝ] ExteriorAlgebraEndMatrix ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem exists_compactSupport_coprimitive_of_dCod_eq_zero (hS : IsStarShapedChart S) {k : ℕ} (k0 : k ≠ 0) (st : ExteriorAlgebraEndMatrix ι) (h1 : stᵀ * st = 1)
    (h2 : ∀ P Q, st P Q ≠ 0 → P = Qᶜ) (h3 : ∀ a : Matrix ι ι ℝ, aᵀ * a = 1 → a.det = 1 → st * Lam a = Lam a * st)
    (s : ℝ) (hs : s * s = 1) (h4 : ∀ i, st * (eps ℝ i)ᵀ = s • (eps ℝ i * st)) (hR : IsRealCoordinateMap R) (hF : Form S ⊥ L c) (hD : HasDegree₂ k c)
    (hC : HasCompactSupportMod ⊥ c) (hd : dCod S c = 0) :
    ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, -matrixContractionDeriv S b x = StarPoincareLemma.pr R c x := by
  set φ := StarPoincareLemma.pr R c with hφ
  have mφ : IsEquivariantMatrixForm S φ := MF_pr_of_form hR hF
  have cφ : IsSupportedInCompact φ := cptG_pr hR hC
  have dφ : ∀ x, matrixContractionDeriv S φ x = 0 := fun x => by rw [hφ, dY_pr_eq_neg_dCod hR hF, hd]; simp
  have h1' : st * stᵀ = 1 := mul_eq_one_comm.1 h1
  set ψ : G → ExteriorAlgebraEndMatrix ι := fun x => st * φ x with hψ
  have mψ : IsEquivariantMatrixForm S ψ := ⟨IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) mφ.sm, fun k' hk x => by
    show Lam _ * (st * φ _) = st * φ x
    rw [← mul_assoc, ← h3 _ (S.adjointP_orthogonal k' hk) (S.det_adp_eq_one hk), mul_assoc, mφ.eq k' hk]⟩
  have cψ : IsSupportedInCompact ψ := by
    obtain ⟨Q, q1, q2⟩ := cφ
    exact ⟨Q, q1, fun x e => q2 x fun z => e (by show st * φ x = 0; rw [z, mul_zero])⟩
  have E1 : ∀ i, eps ℝ i * st = s • (st * (eps ℝ i)ᵀ) := fun i => by rw [h4, smul_smul, hs, one_smul]
  have dψ : ∀ x, dX S ψ x = 0 := fun x => by
    have : dX S ψ x = s • (st * matrixContractionDeriv S φ x) := by
      rw [dX, matrixContractionDeriv, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rightLieDerivative₂ S.toLG (S.Y i) ψ x = st * rightLieDerivative₂ S.toLG (S.Y i) φ x from rightDeriv_const_mul st mφ.sm _ x, ← mul_assoc, E1, smul_mul_assoc, mul_assoc]
    rw [this, dφ]; simp
  obtain ⟨b, b1, b2, b3⟩ : ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, dX S b x = ψ x := by
    refine cpt_low_G hS mψ cψ dψ fun x Q => ?_
    show (st * φ x) Finset.univ Q = 0
    rw [mul_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases z : st Finset.univ T = 0
    · simp [z]
    · have p := congrArg Compl.compl (h2 _ _ z)
      simp only [compl_compl, Finset.compl_univ] at p
      subst p
      rw [show φ x ∅ Q = 0 from hR.zr _ _ _ (hD _ _ (by simpa using Ne.symm k0)), mul_zero]
  have cL : ∀ k' ∈ S.K, stᵀ * Lam (S.adp k') = Lam (S.adp k') * stᵀ := fun k' hk => by
    have := h3 _ (S.adjointP_orthogonal k' hk) (S.det_adp_eq_one hk)
    calc stᵀ * Lam (S.adp k') = stᵀ * (Lam (S.adp k') * (st * stᵀ)) := by rw [h1', mul_one]
      _ = stᵀ * (st * Lam (S.adp k')) * stᵀ := by rw [this]; simp only [mul_assoc]
      _ = Lam (S.adp k') * stᵀ := by rw [← mul_assoc, h1, one_mul]
  have E2 : ∀ i, (eps ℝ i)ᵀ * stᵀ = s • (stᵀ * eps ℝ i) := fun i => by
    calc (eps ℝ i)ᵀ * stᵀ = stᵀ * (st * (eps ℝ i)ᵀ) * stᵀ := by rw [← mul_assoc, h1, one_mul]
      _ = s • (stᵀ * eps ℝ i) := by
        rw [h4]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, h1', mul_one]
  refine ⟨fun x => ((-s) • stᵀ) * b x, ⟨IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) b1.sm, fun k' hk x => ?_⟩, ?_, fun x => ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, ← cL k' hk, mul_assoc, b1.eq k' hk]
  · obtain ⟨Q, q1, q2⟩ := b2
    exact ⟨Q, q1, fun x e => q2 x fun z => e (by simp [z])⟩
  · have : matrixContractionDeriv S (fun x => ((-s) • stᵀ) * b x) x = -(stᵀ * dX S b x) := by
      simp only [matrixContractionDeriv, dX, rightDeriv_const_mul _ b1.sm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_smul_comm, E2, smul_smul, smul_mul_assoc, neg_mul, hs, mul_assoc]
      simp
    rw [this, b3, neg_neg, hψ]
    show stᵀ * (st * φ x) = φ x
    rw [← mul_assoc, h1, one_mul]
theorem cpos [Subsingleton Gf] (hS : IsStarShapedChart S) {k : ℕ} (k0 : k ≠ 0)
    (hF : Form S ⊥ (ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)) c) (hD : HasDegree₂ k c) (hC : HasCompactSupportMod ⊥ c) (hd : dCod S c = 0) :
    ∃ β, Form S ⊥ (ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)) β ∧ HasCompactSupportMod ⊥ β ∧ dCod S β = c := by
  obtain ⟨st, h1, h2, h3, s, hs, h4⟩ := star_holds ι
  obtain ⟨a, a1, a2, a3⟩ := exists_compactSupport_coprimitive_of_dCod_eq_zero hS k0 st h1 h2 h3 s hs (fun i => (h4 i).2) reMap_isRealCoordinateMap hF hD hC hd
  obtain ⟨b, b1, b2, b3⟩ := exists_compactSupport_coprimitive_of_dCod_eq_zero hS k0 st h1 h2 h3 s hs (fun i => (h4 i).2) imMap_isRealCoordinateMap hF hD hC hd
  refine ⟨mk a b, mk_Form a1 b1, mk_cpt a2 b2, ?_⟩
  rw [mk_dCod a1.sm b1.sm, funext a3, funext b3]
  exact mk_realPart_imagPart
theorem ker_im (hC : Calc) (hs : IsStarShapedChart S) (h : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) (φ : TestFormsOfDegree S (ι := ι) (k + 1)) (e : dC h k φ = 0) :
    ∃ ψ, dC h (k + 1) ψ = φ := by
  have F := up_form φ.2
  have d0 : dCod S (up φ.1) = 0 := by
    have : groupCodifferential S φ.1 = 0 := congrArg Subtype.val e
    funext x
    exact congrFun this x.1
  obtain ⟨β, hβ, hc, eβ⟩ := cpos hs (Nat.succ_ne_zero k) F (up_deg φ.2) (up_cpt φ.2.2.2.1) d0
  have hp := ((hC G A ι κ PUnit S lGrp_punit ⊥ TrivialUnitLevel).2.1 β hβ).2.2.2.2.2.2.1 (k + 2)
  refine ⟨⟨dn (part (k + 2) β), dn_mem hp (fun x P hP => if_neg hP) (part_cpt _ hc)⟩, Subtype.ext ?_⟩
  have e2 := homogC S TrivialUnitLevel hC lGrp_punit hβ (m := k + 1) (by rw [eβ]; exact up_deg φ.2)
  funext x
  exact (congrFun e2 (x, PUnit.unit)).trans (congrFun eβ (x, PUnit.unit))
theorem exact' (hC : Calc) (hs : IsStarShapedChart S) (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) (F : sp' S L (ι := ι) (k + 1))
    (hF : dualDifferential h (k + 1) F = 0) : ∃ F', dualDifferential h k F' = F := by
  have kill : ∀ y w, dC h k w = 0 → F.1 y w = 0 := fun y w e => by
    obtain ⟨ψ, rfl⟩ := ker_im hC hs h k w e
    have := congrFun (congrArg Subtype.val hF) y
    exact congrArg (fun f => f ψ) this
  choose H hH using fun y => FunctionalFactorsThroughMap.factor (dC h k) (F.1 y) (kill y)
  refine ⟨⟨fun y => ((L.χ (cu L y) : ℂˣ) : ℂ) • H (rp L y), fun u y => ?_⟩, ?_⟩
  · simp only [cosetComponent_mul, cosetRep_mul_level, map_mul, Units.val_mul, mul_smul]
    rw [smul_comm]
  · apply Subtype.ext; funext y; ext φ
    rw [dmap'_apply]
    show ((L.χ (cu L y) : ℂˣ) : ℂ) • H (rp L y) (dC h k φ) = _
    rw [hH]
    have := F.2 (cu L y) (rp L y)
    rw [rp_mul_cu_eq_self] at this
    rw [this]; rfl
end DualComplexExact
end LocallySymmetricDeRham
end
end
section
open scoped Matrix ComplexConjugate
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InnerProductIntegral
open RightDerivativeIntegral FormIntegrationByParts
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
theorem integrable_formInnerProduct_integrand {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) {c Φ : Frm G Gf ι} (hc : Form S (latticeImage g) L c)
    (hΦ : Form S (latticeImage g) L Φ) (hs : HasCompactSupportMod (latticeImage g) Φ) :
    Integrable (fun x => ∑ P, c (g.e x) P * conj (Φ (g.e x) P)) (g.μ.restrict g.D) := by
  have p := pc ho hc
  have p' := pc ho hΦ
  have G0 : Good S g c Φ fun x => RightDerivativeIntegral.pr (c x) (Φ x) :=
    ⟨continuous_auxiliary p.c0 p'.c0, fun γ hγ x => by simp only [p.i0 γ hγ, p'.i0 γ hγ], fun x h => by
      rcases h with h | h
      · rw [h.1, pairing_zero_left₅]
      · rw [h.1, pairing_zero_right₃]⟩
  exact G0.int (Or.inr hs)
theorem inl {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) (c Φ Ψ : Frm G Gf ι) (s : ℂ) (hc : Form S (latticeImage g) L c)
    (hΦ : Form S (latticeImage g) L Φ) (hΨ : Form S (latticeImage g) L Ψ) (sΦ : HasCompactSupportMod (latticeImage g) Φ) (sΨ : HasCompactSupportMod (latticeImage g) Ψ) :
    formInnerProduct₂ g c (s • Φ + Ψ) = conj s * formInnerProduct₂ g c Φ + formInnerProduct₂ g c Ψ := by
  have e : ∀ x, ∑ P, c (g.e x) P * conj ((s • Φ + Ψ) (g.e x) P) =
      conj s * (∑ P, c (g.e x) P * conj (Φ (g.e x) P)) + ∑ P, c (g.e x) P * conj (Ψ (g.e x) P) := fun x => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    ring
  simp only [formInnerProduct₂, e]
  rw [integral_add ((integrable_formInnerProduct_integrand ho hc hΦ sΦ).const_mul _) (integrable_formInnerProduct_integrand ho hc hΨ sΨ), integral_const_mul]
end InnerProductIntegral
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace AdjointIntegrationByParts
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap CompactSupportHomogeneous
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
theorem adj (M : Matrix (Finset ι) (Finset ι) ℂ) (u v : Finset ι → ℂ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
theorem smooth_dotProduct {a b : G → Finset ι → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) : IsLocallySmoothRestriction S.toLG fun x => a x ⬝ᵥ b x :=
  IsLocallySmoothRestriction.sum Finset.univ fun P => (ha.app P).mul (hb.app P)
theorem dR_dotProduct {a b : G → Finset ι → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) (Z : S.g) (x : G) :
    rightLieDerivative₂ S.toLG Z (fun x => a x ⬝ᵥ b x) x = rightLieDerivative₂ S.toLG Z a x ⬝ᵥ b x + a x ⬝ᵥ rightLieDerivative₂ S.toLG Z b x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun P _ =>
    (hasDerivAt_pi.1 (ha.hR Z x) P).mul (hasDerivAt_pi.1 (hb.hR Z x) P)
  simp only [S.toLG.ex_zero, mul_one] at h
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact h.deriv
theorem hasCompactSupport_dR {f : G → ℂ} (c : HasCompactSupport f) (Z : S.g) : HasCompactSupport (rightLieDerivative₂ S.toLG Z f) := by
  refine HasCompactSupport.intro c fun x hx => ?_
  have cn : Continuous fun t => x * S.ex Z t := continuous_const.mul (S.ex_cont Z)
  have e : (fun t => f (x * S.ex Z t)) =ᶠ[𝓝 0] fun _ => 0 := by
    have := cn.continuousAt (x := 0) |>.eventually
      ((isClosed_tsupport f).isOpen_compl.mem_nhds (by simpa [S.toLG.ex_zero] using hx))
    exact this.mono fun t ht => image_eq_zero_of_notMem_tsupport ht
  simp [rightLieDerivative₂, e.deriv_eq]
variable (μ : Measure G) [IsTwoSidedHaarMeasure μ]
theorem int_dRc {f : G → ℂ} (h : IsLocallySmoothRestriction S.toLG f) (c : HasCompactSupport f) (Z : S.g) :
    Integrable (rightLieDerivative₂ S.toLG Z f) μ ∧ ∫ x, rightLieDerivative₂ S.toLG Z f x ∂μ = 0 := by
  have I : Integrable (rightLieDerivative₂ S.toLG Z f) μ := (h.smooth_rightLieDerivative Z).cont.integrable_of_hasCompactSupport (hasCompactSupport_dR c Z)
  refine ⟨I, Complex.ext ?_ ?_⟩
  · have e1 : ∀ x, Complex.reCLM (rightLieDerivative₂ S.toLG Z f x) = rightLieDerivative₂ S.toLG Z (fun x => Complex.reCLM (f x)) x := fun x =>
      (StarPoincareLemma.rightDeriv_continuousLinearMap_comp Complex.reCLM h Z x).symm
    have a1 := StarPoincareLemma.integral_dR_eq_zero₂ μ (h.comp Complex.reCLM.contDiff) (c.comp_left (g := Complex.reCLM) (map_zero _)) Z
    have e := Complex.reCLM.integral_comp_comm I
    simp only [e1] at e
    rw [a1] at e
    simpa using e.symm
  · have e1 : ∀ x, Complex.imCLM (rightLieDerivative₂ S.toLG Z f x) = rightLieDerivative₂ S.toLG Z (fun x => Complex.imCLM (f x)) x := fun x =>
      (StarPoincareLemma.rightDeriv_continuousLinearMap_comp Complex.imCLM h Z x).symm
    have a1 := StarPoincareLemma.integral_dR_eq_zero₂ μ (h.comp Complex.imCLM.contDiff) (c.comp_left (g := Complex.imCLM) (map_zero _)) Z
    have e := Complex.imCLM.integral_comp_comm I
    simp only [e1] at e
    rw [a1] at e
    simpa using e.symm
theorem ibp (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) : IntegrationByParts (ι := ι) (S := S) (L := L) μ := by
  intro c y k φ hc hφ
  have hφ' := (ch S hC).mem k φ hφ
  set a : G → Finset ι → ℂ := fun x => c (x, y) with ha
  have sa : IsLocallySmoothRestriction S.toLG a := hc.2 y
  have sd : IsLocallySmoothRestriction S.toLG fun x => dExt S c (x, y) := ((hC G A ι κ Gf S hl ⊥ L).2.1 c hc).1.2 y
  let f : ι → G → ℂ := fun i x => a x ⬝ᵥ ((eps ℂ i)ᵀ *ᵥ φ x)
  have sM : ∀ i, IsLocallySmoothRestriction S.toLG fun x => (eps ℂ i)ᵀ *ᵥ φ x := fun i => hφ.1.comp (FirstOrderOperators.mvL (eps ℂ i)ᵀ).contDiff
  have sf : ∀ i, IsLocallySmoothRestriction S.toLG (f i) := fun i => smooth_dotProduct sa (sM i)
  have cf : ∀ i, HasCompactSupport (f i) := fun i => by
    refine HasCompactSupport.intro hφ.2.2.1 fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [f, this]
  have key : ∀ x, (∑ P, dExt S c (x, y) P * φ x P) - ∑ P, a x P * groupCodifferential S φ x P = ∑ i, rightLieDerivative₂ S.toLG (S.Y i) (f i) x := fun x => by
    have e1 : dExt S c (x, y) = ∑ i, eps ℂ i *ᵥ rightLieDerivative₂ S.toLG (S.Y i) a x := rfl
    have e2 : groupCodifferential S φ x = -∑ i, (eps ℂ i)ᵀ *ᵥ rightLieDerivative₂ S.toLG (S.Y i) φ x := rfl
    have e3 : ∀ i, rightLieDerivative₂ S.toLG (S.Y i) (f i) x = rightLieDerivative₂ S.toLG (S.Y i) a x ⬝ᵥ ((eps ℂ i)ᵀ *ᵥ φ x) +
        a x ⬝ᵥ ((eps ℂ i)ᵀ *ᵥ rightLieDerivative₂ S.toLG (S.Y i) φ x) := fun i => by
      have e4 : rightLieDerivative₂ S.toLG (S.Y i) (fun x => (eps ℂ i)ᵀ *ᵥ φ x) x = (eps ℂ i)ᵀ *ᵥ rightLieDerivative₂ S.toLG (S.Y i) φ x :=
        StarPoincareLemma.rightDeriv_continuousLinearMap_comp (FirstOrderOperators.mvL (eps ℂ i)ᵀ) hφ.1 _ x
      rw [dR_dotProduct sa (sM i), e4]
    show dExt S c (x, y) ⬝ᵥ φ x - a x ⬝ᵥ groupCodifferential S φ x = _
    rw [e1, e2, sum_dotProduct, dotProduct_neg, dotProduct_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e3, adj]
  have I1 := integrable_pair μ sd.cont hφ.1.cont hφ.2.2.1
  have I2 := integrable_pair μ sa.cont hφ'.1.cont hφ'.2.2.1
  have z := integral_sub I1 I2
  simp only [key] at z
  rw [integral_finsetSum _ fun i _ => (int_dRc μ (sf i) (cf i) _).1] at z
  simp only [(int_dRc μ (sf _) (cf _) _).2, Finset.sum_const_zero] at z
  exact sub_eq_zero.1 z.symm
end AdjointIntegrationByParts
end LocallySymmetricDeRham
end
end
section
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
open UnfoldingIntegrationByParts
theorem cHs_holds : CHs := fun hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl => CompactSupportHomogeneous.ch S hC
theorem integrationByPartsTestForms_holds : IntegrationByPartsTestForms := fun hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl L μ _ => AdjointIntegrationByParts.ibp μ hC hl L
theorem exR'_holds : DualResolutionExact := fun hC hP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl hs L h k F hF =>
  DualComplexExact.exact' hC hs L h k F hF
theorem deg0_holds : Deg0 := fun hC hP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl hs L μ _ h h' =>
  ⟨fun c d f => DualDegreeZero.inj0 μ hC hP hl hs L h c d f, fun F hF => DualDegreeZero.surj0 μ hC hP hs L h h' F hF⟩
theorem inL_holds : InL := fun hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl g L hO hK c Φ Ψ s h1 h2 h3 h4 h5 =>
  InnerProductIntegral.inl hO c Φ Ψ s h1 h2 h3 h4 h5
end LocallySymmetricDeRham
end
end
section
open scoped ComplexConjugate
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
open CompactSupportCodifferential ConjugateExtensionCodifferential AveragingCodifferential UnfoldingIntegral UnfoldingIntegrationByParts
theorem acR'_holds : DualResolutionAcyclic₂ := fun hC hA G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl g L hO hK h k => by
  obtain ⟨f, hf⟩ := CentrelessPartitionOfUnity.exists_smoothPartitionOfUnityMod S g L BasicFormResolution.invariantPartitionOfUnity_holds hl hO hK
  exact DualResolutionAcyclic.acyc hA hf k
theorem unfolding_holds₂ : Unfolding₃ := by
  intro hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hl g L hO hK
  have lf : ∀ (k : ℕ) (y : Gf) (φ : TestFormsOfDegree S (ι := ι) k), LF (latticeImage g) (ext L y φ.1) := fun k y φ =>
    locallyFinite_of_compact_support₂ (CentrelessPartitionOfUnity.disc g) (supp_cpt L hK φ.2.2.2.1 y) (ext_supp L y φ.1)
  refine ⟨fun k y φ => av (latticeImage g) (ext L y φ.1), g.μf.real (L.K : Set Gf), real_ne g L hO hK, fun k y φ => ?_,
    fun k y φ ψ s => ?_, fun k y φ hd => ?_, fun γ hγ k y φ => ?_, fun u k y φ => ?_, fun c hc k y φ => ?_⟩
  · exact ⟨form_average (lf k y φ) (ext_form L y φ.2), av_phiModuleDegree (lf k y φ) (ext_phiModuleDegree L y φ.2),
      hasCompactSupportMod_average (supp_cpt L hK φ.2.2.2.1 y) (ext_supp L y φ.1)⟩
  · change av (latticeImage g) (ext L y (s • φ.1 + ψ.1)) = _
    rw [ext_lin, average_smul_add (lf k y φ) (lf k y ψ)]
  · change av (latticeImage g) (ext L y (CompactSupportCodifferential.groupCodifferential S φ.1)) = dCod S (av (latticeImage g) (ext L y φ.1))
    rw [codifferential_average (lf (k + 1) y φ) (ext_form L y φ.2).2, ext_dCod L φ.2.1 y]
  · have e : ext L (γ.2⁻¹ * y) (leftTranslate₂ γ.1 φ.1) = fun z => ext L y φ.1 (γ * z) := funext (ext_transl L γ y φ.1)
    change av (latticeImage g) (ext L (γ.2⁻¹ * y) (leftTranslate₂ γ.1 φ.1)) = _
    rw [e]
    exact average_translate ⟨γ, hγ⟩
  · change av (latticeImage g) (ext L (y * u) φ.1) = _
    rw [ext_right L hO.1 y u, average_smul₂ (lf k y φ)]
  · have he := ext_form (S := S) L y φ.2
    exact formInnerProduct_average_unfolding g L hO.1 hK ((hC G A ι κ Gf S hl (latticeImage g) L).2.2.1 hO c ⟨hc.1, fun y => (hc.2 y).cont⟩) hc.1.inv hc.1.lev y
      φ.2.2.2.1 ((hC G A ι κ Gf S hl ⊥ L).2.2.1 hO _ ⟨he.1, fun y => (he.2 y).cont⟩) (lf k y φ)
theorem dual_holds : Dual :=
  DeRhamDuality.dual_of exR_holds (acR_of_invariantPartitionOfUnity BasicFormResolution.invariantPartitionOfUnity_holds) cHs_holds integrationByPartsTestForms_holds exR'_holds acR'_holds deg0_holds unfolding_holds₂ inL_holds
end LocallySymmetricDeRham
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem deRhamIsomorphism_holds₂ : DeRhamIsomorphism₂ :=
  BasicFormResolution.deRh_of_invariantPartitionOfUnity BasicFormResolution.adC_holds BasicFormResolution.basicFormResolution_dG_holds BasicFormResolution.exG_holds BasicFormResolution.invariantPartitionOfUnity_holds
end LocallySymmetricDeRham
end
end

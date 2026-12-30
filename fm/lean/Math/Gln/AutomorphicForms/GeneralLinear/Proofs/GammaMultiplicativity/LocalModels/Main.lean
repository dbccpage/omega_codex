import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalModels.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.Conjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Nonzero
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Different

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.GammaLocalModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂ (cj sat_tr split lev_tr)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → SymmetricFunctions.St_cos → GodementJacquet.St_ht → ClassAdmissibility.ClassRightTranslate → RecurrencesAndSeparation.WhittakerCoefficientTranslate → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.SatakeParametersUnique → LocalZetaFunction.LevelIffLocalLevel → TranslatesPreserveLocalWhittaker → ExistsFormOfPrincipalSeriesRelations := by
  intro hbas hcmp hp hm h1 _ h4 _ _ _ hcoc _ hsatU _ _ k _ _ _ _ v ϖ t d L _ hFul
  have B := hbas k
  have C := hcmp k d.n
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hmu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main hbas hbox hsa
  have hav := GeneralLinearForms.Proofs₂.AdelicAverages.main hbas hbox hsa hmu
  have hcusp := GeneralLinearForms.Proofs₂.AdelicCuspForms.main hsa hmu hav
  have hkcj := GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation.main hbas hcmp
  obtain ⟨D, hD⟩ := GeneralLinearForms.Proofs₂.AdelicFourierDifferent.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main hbas hsa hp k
  obtain ⟨-, -, φ, F, ⟨hcf, hSame, M, hMd, hLev⟩, -, hMdl, -⟩ := hFul
  obtain ⟨C0, hC0⟩ := hcf.bdd
  have hinv : IsInvariantRationalUnipotentFromRow d.n φ := fun γ g _ => hcf.inv γ g
  set φb : AdelicBoundedContinuous k d.n := BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont C0 hC0 with hφb
  have hW : co 1 0 φ ≠ 0 := (h4 k d.n 1 φb one_ne_zero ((hcusp k d.n φ).1 hcf)).2
    (fun h => hcf.ne (by have := congrArg (fun F : AdelicBoundedContinuous k d.n => (F : G k d.n → ℂ)) h; exact this))
  obtain ⟨y1, hy1⟩ := Function.ne_iff.1 hW
  have hE := ((hSame.and (eventually_norm_localComponent_eq_one B M)).and (eventually_norm_localComponent_eq_one B D)).and (C.ae y1)
  refine ⟨(Filter.eventually_cofinite.1 hE).toFinset, fun S c₀ ad hS hv hUn hPar => ?_⟩
  have hG : ∀ u ∉ S, ((∃ a, Sat u d.φ a ∧ Sat u φ a) ∧ ‖pv u M.val‖ = 1) ∧ ‖pv u D.val‖ = 1 ∧ gv u y1 ∈ KO u d.n := fun u hu => by
    by_contra hn
    refine hu (hS ((Set.Finite.mem_toFinset _).2 fun h => hn ⟨h.1.1, h.1.2, h.2⟩))
  have hMdS : IsModulus₂ (S : Set (Pl k)) M := ⟨hMd.1, hMd.2.1, fun u hu => (hG u hu).1.2⟩
  have hSat : ∀ u ∉ S, Sat u φ (ad u) := fun u hu => by
    obtain ⟨a, a1, a2⟩ := (hG u hu).1.1
    rw [hsatU k u d.n d.φ _ _ d.cusp.ne (hPar u hu) a1]; exact a2
  set cu : kˣ := Units.mk0 c₀ hUn.1
  obtain ⟨y, x, hg0, hy, hx1, hx2⟩ := split C S ((rat (dc d.n cu))⁻¹ * y1)
  have hxN : Near Set.univ 0 M x := by
    refine ⟨by rw [hx1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
    by_cases hu : u ∈ S
    · rw [hx2 u hu]; exact ⟨one_mem _, fun a b => by simp⟩
    · have e : gv u x = (gv u (rat (dc d.n cu)))⁻¹ * gv u y1 := by
        have := congrArg (gv u) hg0
        rw [map_mul, map_mul, hy u hu, one_mul, map_inv] at this
        exact this.symm
      have hk : gv u x ∈ KO u d.n := by
        rw [e]
        exact mul_mem (inv_mem (localComponent_rat_dc_mem_KO hcmp hm u cu ((hUn.2 D hD u hu).trans (hG u hu).2.1))) (hG u hu).2.2
      exact ⟨hk, fun a b => by rw [(hG u hu).1.2]; exact GeneralLinearForms.Proofs₂.TestFunctionConstruction.norm_sub_one_entry_le_one hbas hcmp u hk a b⟩
  have hWy : co c₀ 0 φ y ≠ 0 := by
    have e1 : co c₀ 0 φ (y * x) = co c₀ 0 φ y := by
      rw [← (h1 k d.n c₀).rt 0 φ x y]
      congr 1
      funext g
      exact hLev x g hxN
    rw [← e1, ← hg0]
    have := hcoc k d.n cu φb hinv 0 ((rat (dc d.n cu))⁻¹ * y1)
    rw [mul_inv_cancel_left] at this
    intro h
    exact hy1 (this.symm.trans h)
  refine ⟨fun h => φ (h * y), fun x => F (x * gv v y), ?_, localModel_translate C hkcj v _ φ F y hMdl⟩
  refine ⟨⟨0, hcf.cont.comp (continuous_id.mul continuous_const), C0, fun g => by simpa using hC0 (g * y)⟩, fun γ g _ => ?_, fun z => ?_, lev_tr B hkcj S M hMdS φ hLev y hy,
    fun u hu => ⟨sat_tr C u y (hy u hu) φ _ (hSat u hu), GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hcf.ne (hSat u hu)⟩, ?_⟩
  · show φ (rat γ * g * y) = φ (g * y)
    rw [mul_assoc]; exact hcf.inv γ _
  · obtain ⟨e, he⟩ := hcf.cen z
    exact ⟨e, fun g => by show φ (blockScalarDiagonal d.n z * g * y) = e * φ (g * y); rw [mul_assoc]; exact he _⟩
  · rw [(h1 k d.n c₀).rt 0 φ y 1, one_mul]
    exact hWy

end GeneralLinearForms.Proofs₂.GammaLocalModels

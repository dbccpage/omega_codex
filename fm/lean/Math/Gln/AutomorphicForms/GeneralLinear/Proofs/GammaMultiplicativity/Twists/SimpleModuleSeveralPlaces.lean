import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanIdempotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.SimpleSubmodule

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleModuleOfTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization GeneralLinearForms.Proofs₂.LocalZetaClassSpan GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.LevelMeanOnSpan GeneralLinearForms.Proofs₂.LocalZetaSimpleSpan

theorem actComm {H : Type} [Group H] (μ ν : H →₀ ℂ) (F : H → ℂ) (h : ∀ x ∈ μ.support, ∀ y ∈ ν.support, x * y = y * x) :
    WhittakerRays.act μ (WhittakerRays.act ν F) = WhittakerRays.act ν (WhittakerRays.act μ F) := by
  funext g
  simp only [WhittakerRays.act, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
  rw [mul_assoc g x y, mul_assoc g y x, h x hx y hy]; ring

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem onComm (hcmp : AdelicAnalysis.St_cmp) (u v : Pl k) (huv : u ≠ v) (x y : G k n) (hx : IsTrivialOffPlaces {u} x) (hy : IsTrivialOffPlaces {v} y) : x * y = y * x := by
  apply (hcmp k n).ext
  · rw [map_mul, map_mul, hx.1, hy.1]
  · intro w
    rw [map_mul, map_mul]
    by_cases hw : w = u
    · subst hw
      have : gv w y = 1 := hy.2 w (by simpa using huv)
      rw [this]; simp
    · have : gv w x = 1 := hx.2 w (by simpa using hw)
      rw [this]; simp

theorem span_translates_mono (S T : Finset (Pl k)) (hST : S ⊆ T) (φ : G k n → ℂ) : spn S φ ≤ spn T φ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, ⟨hy.1, fun w hw => hy.2 w fun h => hw (by exact_mod_cast hST (by exact_mod_cast h))⟩, rfl⟩

theorem keep (hcmp : AdelicAnalysis.St_cmp) (heM : ClassAdmissibility.St_eM) (u u' : Pl k) (huu : u ≠ u') (M : (Ad k)ˣ) (φ φ' : G k n → ℂ) (hL : Lev Set.univ M φ) (hS : IsSimpleVector u' M φ)
    (hφ' : φ' ∈ spn {u} φ) (hL' : Lev {u'} M φ') : IsSimpleVector u' M φ' := by
  obtain ⟨ν, hν, rfl⟩ := exists_act_eq_of_mem_translateSpan {u} φ φ' hφ'
  refine ⟨hL', fun ψ hψ h0 => ?_⟩
  obtain ⟨α, hα, hψe⟩ := exists_act_eq_of_mem_translateSpan {u'} _ ψ hψ.1
  obtain ⟨M'', -, hL''⟩ := lvl_univ (hcmp k n) M α fun y hy => (hα y hy).1
  have hLb : Lev {u'} M'' (WhittakerRays.act α φ) := fun y g hy => hL'' φ hL y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨ε, hε, h1, h2⟩ := heM k n {u'} M M''
  simp only [Finset.coe_singleton] at hε h1 h2
  have hεOn : ∀ y ∈ ε.support, IsTrivialOffPlaces {u'} y := fun y hy => ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (hε y hy).1)), by simpa only [Finset.coe_singleton] using (hε y hy).2.1⟩
  have hb : WhittakerRays.act α φ ∈ spn {u'} φ := act_mem_translateSpan {u'} φ φ (self_mem_translateSpan {u'} φ) α hα
  have hb' : WhittakerRays.act ε (WhittakerRays.act α φ) ∈ LevelPartOfTranslateSpan u' M φ := ⟨act_mem_translateSpan {u'} φ _ hb ε hεOn, (h1 _ hLb).1⟩
  have e1 : WhittakerRays.act ν (WhittakerRays.act ε (WhittakerRays.act α φ)) = ψ := by
    rw [actComm ν ε _ fun x hx y hy => onComm hcmp u u' huu x y (hν x hx) (hεOn y hy),
      actComm ν α _ fun x hx y hy => onComm hcmp u u' huu x y (hν x hx) (hα y hy), ← hψe]
    exact h2 ψ hψ.2
  have hb0 : WhittakerRays.act ε (WhittakerRays.act α φ) ≠ 0 := by
    intro h
    apply h0
    rw [← e1, h]
    funext g; simp [WhittakerRays.act]
  obtain ⟨β, hβ, hφe⟩ := exists_act_eq_of_mem_translateSpan {u'} _ φ (hS.2 _ hb' hb0)
  have e2 : WhittakerRays.act ν φ = WhittakerRays.act β ψ := by
    conv_lhs => rw [hφe]
    rw [actComm ν β _ fun x hx y hy => onComm hcmp u u' huu x y (hν x hx) (hβ y hy), e1]
  rw [e2]
  exact act_mem_translateSpan {u'} ψ ψ (self_mem_translateSpan {u'} ψ) β hβ

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.SimpleVectorExists → LocalZetaFunction.St_eM → LocalZetaFunction.St_cau → LocalZetaFunction.LevelSatakePreservedOffSet → LocalZetaFunction.TranslatesPreserveClass → ClassAdmissibility.St_eM → ExistsSimpleVectorAtPlaces := by
  intro _ hcmp _ hclsp hsmp _ _ _ _ heM k _ _ _ _ V f φ₀ M hCl hLev
  induction V using Finset.induction_on with
  | empty => exact fun _ => ⟨φ₀, self_mem_translateSpan ∅ φ₀, hCl.choose.ne, hLev, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | insert u V' hu ih =>
    intro hM
    obtain ⟨φ, hφ, hφ0, hLφ, hSφ⟩ := ih fun w hw => hM w (Finset.mem_insert_of_mem hw)
    have hClφ := hclsp k f φ₀ φ V' hCl hφ hφ0
    have hLu : ∀ w, Lev {w} M φ := fun w y g hy => hLφ y g ⟨hy.1, fun z hz => absurd (Set.mem_univ z) hz, hy.2.2⟩
    obtain ⟨φ', hφ', hφ'0, hS'⟩ := hsmp k u f φ M hClφ (hLu u)
    have hClφ' := hclsp k f φ φ' {u} hClφ hφ'.1 hφ'0
    have hLw : ∀ w, Lev {w} M φ' := by
      intro w
      by_cases hw : w = u
      · subst hw; exact hφ'.2
      · exact level_of_mem_span_translates_of_ne hcmp u w hw M φ φ' (hLu w) hφ'.1
    refine ⟨φ', ?_, hφ'0, (hcmp k f.n).lev Set.univ M φ' hClφ'.choose.cont fun w _ => hLw w, fun w hw => ?_⟩
    · exact translateSpan_le_of_mem (insert u V') φ₀ φ (span_translates_mono V' _ (Finset.subset_insert u V') φ₀ hφ) (span_translates_mono {u} _ (by simp) φ hφ'.1)
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hS'
      · exact keep hcmp heM u w (fun h => hu (h ▸ hw)) M φ φ' hLφ (hSφ w hw) hφ'.1 (hLw w)

end GeneralLinearForms.Proofs₂.SimpleModuleOfTranslates

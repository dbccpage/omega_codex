import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.OrderFiltration
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
open scoped Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def SimpleSupercuspidalType.ty (t : SimpleSupercuspidalType v n) : SimpleSupercuspidal.NormalisedCharacterType (GLv (Fin n) v) :=
  ⟨t.J, t.χ, t.g, t.op, t.cpt, t.mul, t.one, t.nrm, fun k hk => by
    have h := SymplecticTransfer.norm_det_integralGLSubgroup (t.le hk)
    have e : (t.g ^ k).val.det = t.g.val.det ^ k := by
      have := congrArg Units.val (map_zpow GeneralLinearGroup.det t.g k)
      rwa [Units.val_zpow_eq_zpow_val] at this
    rw [e, norm_zpow, t.det] at h
    exact (zpow_eq_one_iff_right₀ (SymplecticTransfer.inv_residueCard_pos₂ v).le (SymplecticTransfer.inv_residueCard_lt_one₂ v).ne).1 h, t.int⟩
theorem SimpleSupercuspidalType.cuspLoc (t : SimpleSupercuspidalType v n) (k : ℤ) : CuspLoc (t.f k) := fun c hc _ _ ν _ x y => by
  obtain ⟨u, hu, h1, h2⟩ := t.cusp c hc x
  have := integral_mul_left_eq_self (μ := ν) (fun w : MaximalUnipotentRadical v c => t.f k (x * w.1 * y)) ⟨u, hu⟩
  have e : ∀ w : MaximalUnipotentRadical v c, t.f k (x * ((⟨u, hu⟩ : MaximalUnipotentRadical v c) * w).1 * y) = conj (t.χ (x * u * x⁻¹)) * t.f k (x * w.1 * y) :=
    fun w => by
      refine Eq.trans ?_ (t.ty.f_l k h1 _)
      change t.f k (x * (u * w.1) * y) = t.f k _
      congr 1; group
  simp only [e, integral_const_mul] at this
  by_contra c
  exact h2 (by simpa using congrArg conj ((mul_left_eq_self₀.1 this).resolve_right c))
theorem SimpleSupercuspidalType.supercuspidal_of_contains_simple_type (t : SimpleSupercuspidalType v n) {ρ : Rp (GLv (Fin n) v)} (hi : SymplecticTransfer.Irred ρ.π) {l} (h : t.In ρ l) : AutomorphicRepresentationsGL.SCusp ρ :=
  fun c hc w => by
  obtain ⟨y, y0, h1, -⟩ := h
  refine Submodule.span_le.2 ?_ ((SimpleSupercuspidal.NormalisedCharacterType.span_top hi y0).ge (Submodule.mem_top (x := w)))
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, hu, h2, h3⟩ := t.cusp c hc x⁻¹
  refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 h3)).1 (Submodule.subset_span ⟨u, hu, ρ.π x y, ?_⟩)
  rw [sub_smul, one_smul, ← map_smul, ← h1 _ h2, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 3; group
theorem simpleSupercuspidal_of_iwahoriDecomp (hI : IwahoriBruhatDecomposition) : SimpleSupercuspidalProperties := by
  intro F _ _ v n _ _ μ _ hn
  refine ⟨SimpleSupercuspidal.nonempty_ssc_of_iwahoriBruhatDecomposition hI hn, fun t => ⟨fun l hl => ?_, fun k => ?_, fun ρ hg => ⟨?_, ?_⟩⟩⟩
  · exact ⟨t.ty.R l, SimpleSupercuspidal.NormalisedCharacterType.R_good μ t.ty hl, ⟨_, SimpleSupercuspidal.NormalisedCharacterType.R_in t.ty hl⟩, t.ty.R_unit⟩
  · exact ⟨SimpleSupercuspidal.NormalisedCharacterType.testFunction_locallyConstant_compactSupport t.ty k, t.cuspLoc k, SimpleSupercuspidal.NormalisedCharacterType.integral_graded_convolution μ t.ty k⟩
  · exact SimpleSupercuspidal.NormalisedCharacterType.exists_in_or_forall_operator_eq_zero μ t.ty lGrp_GLv (adm_gl hg)
  rintro l ⟨y, h⟩
  have h' : t.ty.In ρ l y := h
  refine ⟨h'.ne, ⟨hn, hg, t.supercuspidal_of_contains_simple_type hg.2 ⟨y, h⟩⟩, ?_, SimpleSupercuspidal.NormalisedCharacterType.In.tr μ t.ty hg h', SimpleSupercuspidal.NormalisedCharacterType.In.op μ t.ty hg h', ?_⟩
  · rintro l' ⟨y', e⟩
    exact SimpleSupercuspidal.NormalisedCharacterType.In.uniq μ t.ty hg h' (show t.ty.In ρ l' y' from e)
  · rintro ρ' hg' ⟨y', e⟩
    obtain ⟨a, ha⟩ := SimpleSupercuspidal.NormalisedCharacterType.In.iso μ t.ty hg h'
    obtain ⟨b, hb⟩ := SimpleSupercuspidal.NormalisedCharacterType.In.iso μ t.ty hg' (show t.ty.In ρ' l y' from e)
    exact ⟨a.trans b.symm, fun g w => b.injective (by
      rw [hb, LinearEquiv.trans_apply, LinearEquiv.trans_apply, b.apply_symm_apply, b.apply_symm_apply, ha])⟩
theorem simpleSupercuspidal_of_calculus_iwahori : SmoothOperatorCalculus → IwahoriBruhatDecomposition → SimpleSupercuspidalProperties := fun _ => simpleSupercuspidal_of_iwahoriDecomp
theorem simpleSupercuspidal_types : SimpleSupercuspidalProperties := simpleSupercuspidal_of_iwahoriDecomp iwahoriBruhat
end SimpleTraceFormula

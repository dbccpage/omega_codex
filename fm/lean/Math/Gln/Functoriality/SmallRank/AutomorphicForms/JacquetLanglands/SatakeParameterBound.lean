import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConstantTermVanishing
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.TotallyRealFields
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
open scoped Classical ComplexConjugate SimpleTraceFormula
open MeasureTheory Filter Matrix Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ opR)
open AutomorphicRepresentationsGL (Cusp RP)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
namespace QuaternionJacquetLanglands.SatakeParameterBound₂
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem act_of (hS : SatakeTransformFacts) (hO : SimpleTraceFormula.SmoothOperatorCalculus) {μ : Measure (GLv (Fin 2) v)} [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1)
    {ρ : Rp (GLv (Fin 2) v)} {α : Fin 2 → ℂ} (hg : ρ.Good) (hα : AutomorphicRepresentationsGL.HeckeM ρ α) {y : ρ.Y}
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) : Act μ ρ α y := fun x hx l => by
  have : SimpleTraceFormula.LG (GLv (Fin 2) v) := SimpleTraceFormula.gl_borel
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μ
  have e := (hS F v μ inferInstance h1).2 x hx
  have o := ((hO (GLv (Fin 2) v) μ SimpleTraceFormula.lGrp_GLv).2 ρ hg.1).1 x hx.1 l y
  rw [← o, e.2.2 ρ α hg hα y hy, map_smul, smul_eq_mul]
theorem ex_mu (v : Pl F) : ∃ μ : Measure (GLv (Fin 2) v), μ.IsHaarMeasure ∧ μ (IntegralGLSubgroup v (Fin 2)) = 1 := by
  have : SimpleTraceFormula.LG (GLv (Fin 2) v) := SimpleTraceFormula.gl_borel
  let K0 : TopologicalSpace.PositiveCompacts (GLv (Fin 2) v) :=
    ⟨⟨IntegralGLSubgroup v (Fin 2), integralGLSubgroup_compact⟩, by
      simp only [TopologicalSpace.Compacts.coe_mk]
      rw [integralGLSubgroup_open.interior_eq]; exact ⟨1, one_mem _⟩⟩
  exact ⟨Measure.haarMeasure K0, inferInstance, Measure.haarMeasure_self⟩
theorem ex_alpha (hT : SimpleTraceFormula.IwahoriDoubleCosetTrace) {ρ : Rp (GLv (Fin 2) v)} (hg : ρ.Good) (hs : ρ.Sph) : ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α := by
  have : SimpleTraceFormula.LG (GLv (Fin 2) v) := SimpleTraceFormula.gl_borel
  obtain ⟨μ, hμ, -⟩ := ex_mu v
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μ
  obtain ⟨M, m1, m2, -⟩ := hT F v 2 μ (by norm_num) ρ hg
  obtain ⟨y, y0, hy⟩ := id hs
  have le : AutomorphicRepresentationsGL.Iw v 2 ≤ IntegralGLSubgroup v (Fin 2) := (Subgroup.closure_le _).2 fun g h => h.1
  obtain ⟨W, fd, hW⟩ := (SimpleTraceFormula.adm_gl hg).2 (AutomorphicRepresentationsGL.Iw v 2) SimpleTraceFormula.Iw.I_open
  let I := Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw v 2).subtype)
  have : FiniteDimensional ℂ I := Submodule.finiteDimensional_of_le (S₂ := W) fun x hx =>
    hW x fun j hj => hx ⟨j, hj⟩
  have hI : (⟨y, fun k => hy _ (le k.2)⟩ : I) ≠ 0 := fun e => y0 (congrArg Subtype.val e)
  have : Nontrivial I := ⟨_, _, hI⟩
  have : 0 < M.card := by rw [m2]; exact Module.finrank_pos
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1 this
  obtain ⟨z, e, sq⟩ := m1 α hα
  exact ⟨α, hs, z, sq, e⟩
theorem inj_of {ρ : Rp (GLv (Fin 2) v)} (hg : ρ.Good) {W : Type} [AddCommGroup W] [Module ℂ W] (J : ρ.Y →ₗ[ℂ] W)
    (h0 : J ≠ 0) (hJ : ∀ g y, J y = 0 → J (ρ.π g y) = 0) : Function.Injective J := by
  rcases hg.2.2 (LinearMap.ker J) fun h x hx => hJ h x hx with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exact absurd (LinearMap.ker_eq_top.1 h) h0
theorem quaternionSatakeParameters_of (hSS : FormsAdmissibleSemisimple) (hOne : One) (hFl : FlG) (hSa : SatakeTransformFacts) (hT : SimpleTraceFormula.IwahoriDoubleCosetTrace) (hO : SimpleTraceFormula.SmoothOperatorCalculus) : QuaternionSatakeParameters := by
  intro F _ _ _ Q σ v ρ hc hd hl hs
  obtain ⟨⟨τ, j, -, hg, ha, hu, hloc⟩, -⟩ := (hSS F Q).2.2.2 σ hc
  obtain ⟨-, un, -⟩ := (hFl F τ hg ha).2.1 v ρ ((hloc v ρ).1 hl)
  obtain ⟨ip, hp, hs', hi⟩ := un hu
  obtain ⟨α, hα⟩ := ex_alpha hT hl.1 hs
  obtain ⟨y, y0, hy⟩ := id hs
  obtain ⟨μ, hμ, h1⟩ := ex_mu v
  obtain ⟨J, J0, Jσ, Je⟩ := hl.2
  have inj := inj_of hl.1 J J0 fun g y e => by rw [Je, e]; rfl
  refine ⟨α, hα, ?_⟩
  refine satakeParameter_norm_bound ip h1 (act_of hSa hO h1 hl.1 hα hy) hy y0 hp hs' hi fun hf => y0 (inj ?_)
  rw [map_zero]
  refine ((hOne F Q).2.2 σ hc).2.1 hd v _ (Jσ y) fun h hh => ?_
  rw [← Je, hf h hh]
theorem cen_of {φ : AdelicGL2₂ F → ℂ} (h : φ ∈ SHa F) (s : RP F → ℝ) (g : AdelicGL2₂ F) : φ (zI s * g) = φ g := by
  let C : Submodule ℂ (AdelicGL2₂ F → ℂ) :=
    { carrier := {φ | ∀ s g, φ (zI s * g) = φ g}
      add_mem' := fun ha hb s g => by simp [ha s g, hb s g]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c φ hφ s g => by simp [hφ s g] }
  have : SHa F ≤ C := iSup₂_le fun K _ => Submodule.span_le.2 fun φ hφ => hφ.1.cen
  exact this h s g
theorem sc_eq [NumberField.IsTotallyReal F] (t : ℝ) : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AdelicGL2₂ F) = zI fun _ => 2 * t := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI, dg]
  · exact absurd (NumberField.IsTotallyReal.isReal _) (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 w.2)
  · simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI]
theorem triv_of [NumberField.IsTotallyReal F] {π : Cusp F (Fin 2)} (h : π.1 ⊓ SHa F ≠ ⊥) : SimpleTraceFormula.Triv (Real.log 2) π := by
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨φ, hφ, φ0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 φ0
  refine ⟨s, hs, ?_⟩
  have e := hs φ hφ.1 (Real.log 2) g
  rw [sc_eq, cen_of hφ.2] at e
  have : (Complex.exp (s * (Real.log 2 : ℝ)) - 1) * φ g = 0 := by linear_combination -e
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hg
theorem ucc (hD : HolomorphicOfWeightTwo) (hSa : SatakeTransformFacts) (hO : SimpleTraceFormula.SmoothOperatorCalculus) (hB : SimpleTraceFormula.CuspidalModelComparison) (hT : SimpleTraceFormula.AdelicGroupProperties) : UnitaryCentralCharacter := by
  intro F _ _ _ π hw v α hα
  have sf := hT F 2
  have := sf.lgA
  have : Countable (SimpleTraceFormula.Gam F 2 (Real.log 2)) := sf.cnt _
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (AutomorphicRepresentationsGL.GA F (Fin 2)), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨D, hDD⟩ := (sf.fd (by norm_num) _ l2 μ inferInstance).1
  have b := hB F 2 (Real.log 2) μ D hDD (by norm_num) l2
  obtain ⟨hL, φ, φ0, -, hφ⟩ := b.2.2.2.2.2.2.1 π (triv_of (hD F π hw)) v
  obtain ⟨y, y0, hy⟩ := hα.1
  obtain ⟨m, hm, h1⟩ := ex_mu v
  have hz := act_Z h1 (act_of hSa hO h1 hL.1 hα hy) hy
  have inj := inj_of hL.1 φ φ0 fun g y e => by rw [hφ, e, map_zero]
  have n := congrArg norm (hφ (centralUniformizerMatrix v) y)
  rw [hz, map_smul, norm_smul, LinearIsometryEquiv.norm_map] at n
  have p : ‖φ y‖ ≠ 0 := fun e => y0 (inj (by rw [map_zero]; exact norm_eq_zero.1 e))
  exact mul_right_cancel₀ p (by rw [n, one_mul])
end QuaternionJacquetLanglands.SatakeParameterBound₂

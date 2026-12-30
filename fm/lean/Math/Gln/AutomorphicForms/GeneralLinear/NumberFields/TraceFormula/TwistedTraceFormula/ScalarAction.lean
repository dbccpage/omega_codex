import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.FourierSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.Arcs (Mv ft zl yl ordAt muAt intAt)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsUniformiserRootMatrix)
open RamanujanBound.Change (localAdditiveCharacter₂)
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k} {δ ϖ : (v.adicCompletion k)ˣ}
open JacquetLanglandsSteinberg.SignLemmas (wt wt_one q0 q1 small ident differentiableOn_laurent_functional pol_diff pol_root)

theorem centre [AdeleTopologyProperties k] {α} {φ w : G k m → ℂ} (hφ : Arcs.InClass α φ) (h0 : φ ≠ 0) (hz : ∀ z x, φ (blockScalarDiagonal m z * x) = φ x) (hw : Arcs.InClass α w) (z x) :
    w (x * finitePlaceEmbedding v (blockScalarDiagonal m z)) = w x := by
  obtain ⟨⟨S, hS⟩, -⟩ := hφ
  obtain ⟨⟨T, hT⟩, -⟩ := hw
  obtain ⟨ω, hω⟩ := Grand.Cusp.exists_character (S ∪ T) α
  obtain ⟨y, e⟩ := exists_localEmbedding_scalarMatrix_eq (n := m) v z
  have c : (RamanujanBound.Cusp.Spectrum.centre y : G k m) = blockScalarDiagonal m y := Units.ext (by
    rw [scalarUnit_val_eq_smul_one]; show Matrix.scalar _ _ = _; rw [scalar_apply, ← smul_one_eq_diagonal])
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have h1 := hω φ (hS.mono Finset.subset_union_left) y g
  rw [c, hz] at h1
  have h2 := hω w (hT.mono Finset.subset_union_right) y x
  rw [c, (mul_eq_right₀ hg).1 h1.symm, one_mul] at h2
  rw [e, ← h2]
  exact congrArg w (Units.ext (by simp [scalarUnit_val_eq_smul_one]))

theorem localZetaOperator_eq_integral (e : ℤ) (Ψ : Mv m v → ℂ) (X : ℂ) (f : G k m → ℂ) (g : G k m) : zl e Ψ X f g = ∫ x, Ψ (of.symm x.val) * wt X x * f (g * finitePlaceEmbedding v (x ^ e)) ∂muAt m v := by
  simp only [zl, Arcs.s_haar.int, wt, mul_assoc]; rfl

end SignLemmas
open SignLemmas GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.Arcs (Mv ft zl yl muAt pol)
open GeneralLinearForms.ConverseTheoremPreliminaries (Eqv InJ)
open JacquetLanglandsSteinberg.SignLemmas (wt wt_one q0 q1 small ident differentiableOn_laurent_functional pol_diff pol_root)

theorem s_sign (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_sign k := by
  intro m hm v δ ϖ J χ g α φ hδ hϖ T hφ h0 hz hE
  obtain ⟨-, β', -, -, l⟩ := Arcs.t_local m (by omega) α φ hφ h0
  obtain ⟨γ, L⟩ := l v
  set β := β' v
  have nϖ : ‖ϖ.val‖ < 1 := ((Arcs.LocalZetaIntegralTheory.ord_iff' ϖ.ne_zero 1).1 ((Arcs.LocalZetaIntegralTheory.ord_iff ϖ.ne_zero _).2 hϖ)).trans_lt (zpow_lt_one_of_neg₀ q1 (by simp))
  have st := step (m := m) (ϖ := ϖ) hδ
  have i1 : ∀ x : AdicGeneralLinear v m, InJ v δ 1 x ↔ PP δ (x.val - 1) := fun x => by simpa using inJ (δ := δ) (u := 1) (by simp) x
  have oI : IsOpen {x : AdicGeneralLinear v m | PP δ (x.val - 1)} := PP.isOpen.preimage (Units.continuous_val.sub continuous_const)
  set c : ℂ := Complex.ofReal ((muAt m v).real {x : AdicGeneralLinear v m | PP δ (x.val - 1)}) with hc
  have c0 : c ≠ 0 := by
    have := (Arcs.s_haar.haar m v).1
    exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos (oI.measure_ne_zero _ ⟨1, by simpa using PP.zero⟩)
      ((measure_mono fun x hx => (T.mem x).2 ⟨1, (i1 x).2 hx⟩).trans_lt T.top.1.measure_lt_top).ne).ne'
  have z1 : ∀ w, Eqv v δ ϖ w → ∀ X x, zl 1 (Phi δ ϖ) X w x = c * w x := fun w hw X x => by
    rw [localZetaOperator_eq_integral, hc, ← Complex.real_smul, ← integral_indicator_const _ oI.measurableSet]
    congr 1; funext y
    by_cases hy : PP δ (y.val - 1)
    · rw [Set.indicator_of_mem (show y ∈ {x : AdicGeneralLinear v m | PP δ (x.val - 1)} from hy), _root_.zpow_one, hw 1 y x ((i1 y).2 hy), chi_one,
        wt_one (T.mul y ((T.mem y).2 ⟨1, (i1 y).2 hy⟩)).2.1, Phi, Equiv.apply_symm_apply, ite_eq_left hy, mul_one, ← mul_assoc, ← AddChar.map_add_eq_mul]
      simp
    · simp [Phi, hy]
  have z2 : ∀ X, ∃ C : ℂ, ∀ w, Arcs.InClass α w → Eqv v δ ϖ w → ∀ x, zl (-1) (ft (Phi δ ϖ)) X w x = C * w (x * finitePlaceEmbedding v g) := fun X =>
    ⟨∫ y, ft (Phi δ ϖ) (of.symm y.val) * wt X y * χ (blockScalarDiagonal m δ⁻¹ * y * g)⁻¹ ∂muAt m v, fun w hw he x => by
      rw [localZetaOperator_eq_integral, ← integral_mul_const]
      congr 1; funext y
      by_cases hy : ft (Phi δ ϖ) (of.symm y.val) = 0
      · simp [hy]
      obtain ⟨u, hu⟩ := (T.mem _).1 (J.inv_mem ((T.mem _).2 ⟨_, supp hm hδ nϖ ((T.uniformiserRootSpec.1 g).2 rfl) hy⟩))
      rw [mul_assoc _ (χ _), T.val u _ hu, ← he u _ _ hu, ← centre hφ h0 hz hw (v := v) δ⁻¹ (_ * finitePlaceEmbedding v _⁻¹)]
      simp [mul_assoc]⟩
  obtain ⟨X, X0, hX, pX⟩ : ∃ X ≠ (0 : ℂ), q v ^ m ≤ ‖X‖ ∧ pol β X ≠ 0 := by
    have h1 := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (q v ^ m)
    have h2 := ((β.toFinset.finite_toSet.image (·⁻¹)).isCompact.compl_mem_cocompact)
    obtain ⟨X, a, b⟩ := (h1.and h2).exists
    refine ⟨X, norm_pos_iff.1 ((pow_pos q0 _).trans_le a), a, fun h => b ?_⟩
    obtain ⟨s, hs, e⟩ := pol_root h
    exact ⟨s, by simpa using hs, inv_eq_of_mul_eq_one_right e⟩
  obtain ⟨C, hC⟩ := z2 (q v * X)⁻¹
  have key : ∀ w, Arcs.InClass α w → Eqv v δ ϖ w → ∀ x, pol β X * (c * w x) = γ X * C * w (x * finitePlaceEmbedding v g) := fun w hw he x => by
    have a := ident (differentiableOn_laurent_functional (LinearMap.proj x) (L := fun X => yl β (Phi δ ϖ) X w) ⟨_, fun X => rfl⟩) ((pol_diff β).mul_const (c * w x)).differentiableOn
      (.inl ((small (n := m) (v := v)).mono fun Y hY => by
        have := congrFun (Classical.epsilon_spec ((L.poly _ w st hw).imp fun _ a => a.1) Y hY.1 hY.2) x
        rw [Pi.smul_apply, z1 w he, smul_eq_mul] at this
        exact this.symm)) X X0
    rw [← a, L.equation _ w X st hw hX, mul_assoc, ← hC w hw he]; rfl
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have n0 : γ X * C ≠ 0 := left_ne_zero_of_mul (key φ hφ hE x₀ ▸ mul_ne_zero pX (mul_ne_zero c0 hx₀))
  refine ⟨pol β X * c / (γ X * C), div_ne_zero (mul_ne_zero pX c0) n0, fun w hw he x => ?_⟩
  rw [div_mul_eq_mul_div, mul_assoc, key w hw he, mul_div_cancel_left₀ _ n0]

end GeneralLinearForms.TwistedTrace

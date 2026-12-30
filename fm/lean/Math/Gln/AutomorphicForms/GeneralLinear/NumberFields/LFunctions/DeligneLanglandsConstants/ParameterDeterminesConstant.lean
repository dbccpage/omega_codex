import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LocalComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.BoundedParameterLimits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalBijection (Irr)
open scoped Topology

namespace SupportLemmas
open LocalBijection ArtinMapAndLocalConstantLaws
open Cuspidal (Eff Irred trc)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {R : Family} {f g : Form K} {Y : RealIsobaricSum K} {γ : Sys K}

theorem back {Γ : Type} [Group Γ] [TopologicalSpace Γ] (F : Γ) : ∃ U : Ultrafilter ℕ, ↑U ≤ (atTop : Filter ℕ) ∧ ∀ φ, Eff φ → ∀ g, Tendsto (fun k => φ (g * F ^ k)) U (𝓝 (φ g)) := by
  obtain ⟨U, le, h⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_one_atTop_pow fun ρ : Σ d, Param Γ d => ρ.2 F)
  refine ⟨U, le, fun φ e g => ?_⟩
  obtain ⟨d, ρ, rfl⟩ := e.rep
  have c : Continuous fun y : unitaryGroup _ ℂ => (ρ g * y).val.trace := by fun_prop
  simpa [trc, Function.comp_def] using (c.tendsto _).comp (tendsto_pi_nhds.1 h ⟨d, ρ⟩)

theorem integral_sum {X ι : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {S : Multiset ι} {F : ι → X → ℂ}
    (c : ∀ y ∈ S, Continuous (F y)) : ∫ x, (S.map (F · x)).sum ∂ν = (S.map fun y => ∫ x, F y x ∂ν).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨c, c'⟩ := Multiset.forall_mem_cons.1 c
    simp [integral_add (QuaternionForms.Factors.integrable ν c) (QuaternionForms.Factors.integrable ν (continuous_multiset_sum S c')), ih c']

omit [AdeleTopologyProperties K] in
theorem char (r : GoodFieldModel.IsRecAt K R) (h : Eigen f) : Automorphic.IsChar f.n fun g : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat f) g := by simpa [RealIsobaricSum.rank] using r.char p t _ _ (has_sat h)

theorem orthogonal [Footing] (k : GoodField K) (r : GoodFieldModel.IsRecAt K R) (hp : PlaceOf t v) [CompactSpace (Well.I t)] (ν : Measure (Well.I t)) [IsProbabilityMeasure ν] (g : CompletionLanglandsSubgroup t) {G : Well.I t → ℂ} (cG : Continuous G) {m : ℕ}
    (H : ∀ h, Eigen h → m < h.n → ∫ τ, R t (FunctorialLifts₂.sat h) (g * Well.ι τ).1 * G τ ∂ν = 0) {d φ} (d0 : 0 < d) (h : Automorphic.IsChar d φ) : ∫ τ, φ (g * Well.ι τ) * G τ ∂ν = 0 := by
  wlog lt : m < d generalizing d φ
  · simpa [mul_assoc, integral_const_mul, -Nat.cast_add] using this (by positivity) ((Automorphic.isChar_const (m + 1)).mul h) (by nlinarith)
  obtain ⟨par, B, Gl⟩ := resultOf K R k r p t v hp
  obtain ⟨π, rfl⟩ := B.surjective φ d0 (ParameterSlopeDecomposition.param_of_isChar h)
  let T := {ψ | Automorphic.IsChar d ψ ∧ (degreeZero t).EqOn ψ (par π) ∧ ∫ τ, ψ (g * Well.ι τ) * G τ ∂ν = 0}
  have : (comap (Subtype.val : T → _) (𝓝 (par π))).NeBot := comap_neBot fun U hU => by
    obtain ⟨π', _, gl, a, b⟩ := Gl.dense π ((B.tempered π).2 ⟨d, h⟩) U hU
    rw [Gl.compatible _ _ gl] at a b
    obtain ⟨φ, hφ, i, c, rfl⟩ := gl
    exact ⟨⟨_, char r (CuspWhittakerModels.eigen c), b, H _ (CuspWhittakerModels.eigen c) lt⟩, a⟩
  have c : Continuous fun τ => g * Well.ι τ := by fun_prop
  have u := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1
    ((Lim.uniform (fun i : T => i.2.1) h Lim.degreeZero_mem (.of_forall fun i => i.2.2.1) (tendsto_comap.mono_left (Ultrafilter.of_le _))).comp _ c)
  have i {ψ} (h : Automorphic.IsChar d ψ) := QuaternionForms.Factors.integrable ν ((h.continuous.comp' c).fun_mul cG)
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) (((continuous_mul_const (∫ τ, ‖G τ‖ ∂ν)).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun ε ε0 => ?_))
  obtain ⟨ψ, a⟩ := (Metric.tendstoUniformly_iff.1 u ε ε0).exists
  rw [← sub_zero (integral ..), ← ψ.2.2.2, ← integral_sub (i h) (i ψ.2.1), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((QuaternionForms.Factors.integrable ν cG).norm.const_mul ε) (.of_forall fun τ => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((dist_eq_norm _ _).ge.trans (a τ).le) (norm_nonneg _)

omit [AdeleTopologyProperties K] in
theorem members {m} {τ : Irr v m} {S} (h : HasSupport τ S) : ∀ g ∈ S, ∃ σ : Irr v g.1.n, σ.Supercuspidal ∧ IsShift g.1 g.2 σ := by
  induction h with
  | cusp g x τ a b => exact fun _ m => Multiset.mem_singleton.1 m ▸ ⟨τ, a, b⟩
  | step _ _ _ _ _ _ _ _ a b => exact fun g m => (Multiset.mem_add.1 m).elim (a g) (b g)
theorem eigen {x} {τ : Irr v f.n} (h : IsShift f x τ) : Eigen f := have ⟨_, _, c, _⟩ := h; CuspWhittakerModels.eigen c
omit [AdeleTopologyProperties K] in
theorem exists_shift (v : Pl K) (h : Eigen f) : ∃ (τ : Irr v f.n) (i : _), IsComponent f τ.ρ i := by
  obtain ⟨φ, c⟩ := (GodementJacquetLocalFactors.free K).1.ne f h
  obtain ⟨V, -, π, c⟩ := (GodementJacquetLocalFactors.free K).1.ex f v φ c
  exact ⟨IrreducibleLocalComponents.irr c, _, c⟩
omit [AdeleTopologyProperties K] in
theorem isSum (h : Has Y γ) : IsSum Y := ⟨h.1, (h.2.and (ArtinMapAndLocalConstantLaws.members h).2).mono fun _ a => a.2.subst a.1⟩
omit [AdeleTopologyProperties K] in
theorem systemOf_single : systemOf (single f) = FunctorialLifts₂.sat f := Fin.sum_univ_one _
theorem plain_single : plain v (single f) = (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 / monodromy (q v) (lr (FunctorialLifts₂.sat f) v) := by rw [plain, systemOf_single]; exact congrArg (· / _) (Fin.prod_univ_one _)
theorem plain_prod (h : Has Y γ) : plain v Y = ∏ i, plain v (single (Y.f i)) := by
  simp only [plain_single, Finset.prod_div_distrib]
  rw [plain, (GodementJacquetLocalFactors.free K).2.sum _ _ v (isSum h), monodromy, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  rfl

theorem plain_congr (r : GoodFieldModel.IsRecAt K R) (E : EpsilonFactors K) (J : Pairs.Injectivity K R) (hp : PlaceOf t v) (hf : Eigen f) (hg : Eigen g)
    (e : ∀ h ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat f) h = R t (FunctorialLifts₂.sat g) h) : plain v (single f) = plain v (single g) := by
  have n : f.n = g.n := Nat.cast_injective ((char r hf).map_one.symm.trans ((e _ (one_mem _)).trans (char r hg).map_one))
  obtain ⟨τ, i, c⟩ := exists_shift v hf
  obtain ⟨σ, j, d⟩ := exists_shift v hg
  cases f; cases g; cases n
  have a := Irr.Iso.coeffs_eq (J _ _ _ _ _ _ v _ _ _ _ i j p t c d hp e)
  have b := ((GodementJacquetLocalFactors.free K).2.cusp _ v _ _ j d _).1.1 (a ▸ ((GodementJacquetLocalFactors.free K).2.cusp _ v _ _ i c _).1.2 rfl)
  exact plain_single.trans ((congrArg₂ (·.2 / monodromy _ ·) ((E _ v _ _ j d _ _).1 (a ▸ b ▸ (E _ v _ _ i c _ _).2 rfl)) b).trans plain_single.symm)

end SupportLemmas

end GeneralLinearForms.Deligne

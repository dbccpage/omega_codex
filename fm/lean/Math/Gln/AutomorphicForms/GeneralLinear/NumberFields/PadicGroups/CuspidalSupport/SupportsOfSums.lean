import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.ParameterDeterminesConstant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Divisors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.GammaMultiplicativity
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
open Cuspidal (Eff Irred)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {R : Family} {f : Form K}
  (k : GoodField K) (l : Laws R) (I' : Inputs K R) (hp : PlaceOf t v)
include k l
omit [AdeleTopologyProperties K] in
theorem recAt : GoodFieldModel.IsRecAt K R := have ⟨_, _, H⟩ := l; ((H K).1 k).1.parameters.1
omit [AdeleTopologyProperties K] in
theorem products {h : Form K} (hh : Eigen h) : ∃ Y : Form K → RealIsobaricSum K, ∀ g, Eigen g → IsProduct h g (Y g) ∧ R t (systemOf (Y g)) = R t (FunctorialLifts₂.sat h) * star (R t (FunctorialLifts₂.sat g)) := by
  obtain ⟨_, H⟩ := l.2
  have L : LawsAt R t := (H K).2.2 p t
  suffices ∀ g, Eigen g → ∃ Y, IsProduct h g Y ∧ R t (systemOf Y) = R t (FunctorialLifts₂.sat h) * star (R t (FunctorialLifts₂.sat g)) by
    have n := Nonempty.intro (single h)
    choose! Y y using this
    exact ⟨Y, y⟩
  intro g e
  obtain ⟨a, b⟩ := L.bar _ (weaklyAutomorphic_satake_of_eigen e) (.inl k)
  obtain ⟨Y, y, -⟩ := (api K).full _ ((recAt k l).mul _ _ (weaklyAutomorphic_satake_of_eigen hh) a).1
  exact ⟨Y, y, by rw [L.sum _ _ k (isSum y), ← L.sum _ _ k y, L.mul _ _ (weaklyAutomorphic_satake_of_eigen hh) a (.inl k) (.inl k), b]⟩

include I' hp
theorem positive [Footing] {τ : Irr v f.n} {S} (sh : IsShift f 0 τ) (su : HasSupport τ S) (g : CompletionLanglandsSubgroup t) (d : 0 < WeilGroup.deg g.1.1) {θ : ℝ} (c : g.1.2.1.re = θ.cos) :
    R t (FunctorialLifts₂.sat f) g = (S.map fun y => exp (2 * θ * y.2 * I) * R t (FunctorialLifts₂.sat y.1) g).sum := by
  obtain ⟨_, ν, _, _, hν⟩ := Lim.exists_mean (t := t)
  have r := recAt k l
  have eS y (m : y ∈ S) : Eigen y.1 := have ⟨_, _, a⟩ := members su y m; eigen a
  let P (h : Form K) (τ : Well.I t) := R t (FunctorialLifts₂.sat h) (g * Well.ι τ).1
  have cP {h} (e : Eigen h) : Continuous (P h) := (char r e).continuous.comp' (by fun_prop)
  let Δ τ := P f τ - (S.map fun y => exp (2 * θ * y.2 * I) * P y.1 τ).sum
  have cΔ : Continuous Δ := (cP (eigen sh)).fun_sub (continuous_multiset_sum S fun y m => (cP (eS y m)).const_mul _)
  have lin {G} (cG : Continuous G) : ∫ τ, Δ τ * G τ ∂ν = ∫ τ, P f τ * G τ ∂ν - (S.map fun y => exp (2 * θ * y.2 * I) * ∫ τ, P y.1 τ * G τ ∂ν).sum := by
    have a y m := ((cP (eS y m)).fun_mul cG).const_mul (exp (2 * θ * y.2 * I))
    simp only [Δ, sub_mul, ← Multiset.sum_map_mul_right, mul_assoc (exp _), ← integral_const_mul]
    rw [integral_sub (QuaternionForms.Factors.integrable ν ((cP (eigen sh)).fun_mul cG)) (QuaternionForms.Factors.integrable ν (continuous_multiset_sum S a)), integral_sum ν a]
  have mean (F : LG p → ℂ) : cosetMean t F g = ∫ τ, F (g * Well.ι τ).1 ∂ν := .symm <| (hν (F ·) g).symm.trans (setAverage_congr_fun ((Uniq.isOpen_embeddingStabilizer t).preimage (by fun_prop)).measurableSet (.of_forall fun τ m =>
    Subtype.val_injective.extend_apply (fun g : CompletionLanglandsSubgroup t => F g) 0 ⟨_, mul_mem g.2 m⟩))
  have o {h} (e : Eigen h) : ∫ τ, P h τ * conj (Δ τ) ∂ν = 0 := orthogonal k r hp ν g (continuous_conj.comp' cΔ) (fun h e lt => by
    obtain ⟨Y, y⟩ := products (t := t) k l e
    have := (s_divisors K k R p t v l hp _ _ (isSum (y f (eigen sh)).1) (Multiset.forall_mem_map_iff.2 fun a m => by exact isSum (y _ (eS a m)).1)
      (((s_gamma K k R I' v).2 f τ S sh su).2.2 h Y e lt fun g e => (y g e).1)).2 g g.2 θ d c
    beta_reduce at this
    rw [Multiset.map_map, Multiset.map_congr rfl fun a m => by rw [Function.comp_apply, (y _ (eS a m)).2], (y f (eigen sh)).2] at this
    simp only [mean, Pi.mul_apply, Pi.star_apply, ofReal_neg, mul_neg, neg_mul] at this
    have z := congrArg conj (lin (continuous_conj.comp' (cP e)))
    simp only [map_sub, map_multiset_sum, Multiset.map_map, Function.comp_apply, ← integral_conj, map_mul, conj_conj, ← exp_conj, conj_ofReal, conj_I, map_ofNat, mul_neg, mul_comm _ (P h _)] at z
    exact z.trans (sub_eq_zero.2 this)) h.pos (char r e)
  have z := Well.re_eq_zero ν (cΔ.fun_mul (continuous_conj.comp' cΔ)) (fun τ => by simp [mul_conj, normSq_nonneg])
    (by rw [lin (continuous_conj.comp' cΔ), o (eigen sh), Multiset.map_congr rfl fun y m => by rw [o (eS y m)]]; simp) ⟨1, one_mem (CompletionLanglandsSubgroup t)⟩
  rw [mul_conj, ofReal_re, normSq_eq_zero] at z
  simpa only [P, show Well.ι ⟨1, _⟩ = 1 from rfl, mul_one] using sub_eq_zero.1 z

omit hp in
theorem supports [Footing] : Supports K R := fun p t v f τ S hp sh su => by
  have eS y (m : y ∈ S) : Eigen y.1 := have ⟨_, _, a⟩ := members su y m; eigen a
  refine ⟨?_, fun g hg θ c => ?_⟩
  · simpa using (s_divisors K k R p t v l hp (single f) _ (isSum (has_sat (eigen sh))) (Multiset.forall_mem_map_iff.2 fun a m => isSum (has_sat (eS a m))) ((s_gamma K k R I' v).2 f τ S sh su).2.1).1
  lift g to CompletionLanglandsSubgroup t using hg
  obtain ⟨F, F1, d, -⟩ := BoundedParameterInverseRoots.exists_frobenius hp
  obtain ⟨U, le, h⟩ := back F
  have b {f} (e : Eigen f) := h _ ⟨_, char (recAt k l) e⟩ g
  beta_reduce
  rw [tendsto_nhds_unique (b (eigen sh)) ((tendsto_multiset_sum S fun y m => (b (eS y m)).const_mul (exp (2 * θ * y.2 * I))).congr'
    (le ((eventually_gt_atTop (WeilGroup.deg g.1.1).natAbs).mono fun j hj => (positive k l I' hp sh su _ ?_ (by simp [F1, c])).symm)))]
  · exact congrArg _ (Multiset.map_congr rfl fun y m => have ⟨σ, a, b⟩ := members su y m; congrArg _ ((I'.irreducible p t v _ _ σ hp a b).2 g g.2))
  · have := BoundedParameterInverseRoots.primeDegreeK_pos v
    rw [BoundedParameterInverseRoots.deg_mul, BoundedParameterInverseRoots.deg_pow, d]
    nlinarith [neg_abs_le (WeilGroup.deg g.1.1), Int.natCast_natAbs (WeilGroup.deg g.1.1)]

theorem pieces [Footing] {Y γ} (h : Has Y γ) : ∃ S : Multiset (Form K × ℝ), (∀ g ∈ S, ∃ σ : Irr v g.1.n, σ.Supercuspidal ∧ IsShift g.1 g.2 σ) ∧
    plain v Y = (S.map fun g => plain v (single g.1)).prod ∧ onWeil t (R t γ) = (S.map fun g => onWeil t (R t (FunctorialLifts₂.sat g.1))).sum := by
  choose τ i c using fun i => exists_shift v ((ArtinMapAndLocalConstantLaws.members h).1 i)
  choose S su using fun i => (s_gamma K k R I' v).1 _ (τ i)
  have s i := supports k l I' p t v _ _ _ hp ⟨_, _, c i, by simp [absDet]⟩ (su i)
  obtain ⟨_, H⟩ := l.2
  refine ⟨Finset.univ.val.bind S, fun g m => have ⟨i, _, m⟩ := Multiset.mem_bind.1 m; members (su i) g m, ?_, funext fun w => ?_⟩
  · simp [plain_prod h, fun i => (s i).1, Multiset.map_bind, List.prod_ofFn]
  · simp [((H K).2.2 p t).sum _ _ k h, onWeil, fun i => (s i).2 (w.1, 1) w.2 0 (by simp), Multiset.map_bind, List.sum_ofFn, Pi.multiset_sum_apply]
    rfl
end SupportLemmas
open SupportLemmas

theorem s_support [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_support K := fun k R l I' => by
  refine ⟨supports k l I', fun p t v Y γ Y' γ' hp h h' e => ?_⟩
  obtain ⟨S, a, b, c⟩ := pieces k l I' hp h
  obtain ⟨S', a', b', c'⟩ := pieces k l I' hp h'
  have i {g : Form K × ℝ} : (∃ σ : Irr v g.1.n, σ.Supercuspidal ∧ IsShift g.1 g.2 σ) → _ := fun ⟨σ, a, b⟩ => And.intro (eigen b) (I'.irreducible p t v _ _ σ hp a b)
  have j := Multiset.forall_mem_map_iff.2 fun g m => (i (a g m)).2.1
  have j' := Multiset.forall_mem_map_iff.2 fun g m => (i (a' g m)).2.1
  have u : (S.map fun g => onWeil t (R t (FunctorialLifts₂.sat g.1))) = S'.map fun g => onWeil t (R t (FunctorialLifts₂.sat g.1)) := Multiset.ext.2 fun φ => by
    by_cases n : Cuspidal.Irred φ
    · rw [← Cuspidal.UnitaryCharacterTheory.ip_sum_eq_count n j, ← Cuspidal.UnitaryCharacterTheory.ip_sum_eq_count n j', ← c, ← c', e]
    · rw [Multiset.count_eq_zero.2 (mt (j φ) n), Multiset.count_eq_zero.2 (mt (j' φ) n)]
  obtain ⟨_, H⟩ := l.2
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  rw [b, b', Multiset.rel_eq.1 (Multiset.rel_map.2 ((Multiset.rel_map.1 (Multiset.rel_eq.2 u)).mono fun g m g' m' e => ?_))]
  exact plain_congr (recAt k l) (GodementJacquetLocalFactors.epsilon K ((H K).1 k).2.1.2.1) I'.pairs.2 hp (i (a g m)).1 (i (a' g' m')).1 fun x hx =>
    ((i (a g m)).2.2 x hx).trans ((congrFun e ⟨x.1, hx⟩).trans ((i (a' g' m')).2.2 x hx).symm)

end GeneralLinearForms.Deligne

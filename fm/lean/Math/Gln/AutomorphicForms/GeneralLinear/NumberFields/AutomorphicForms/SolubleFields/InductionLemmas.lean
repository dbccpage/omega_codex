import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Statement02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.InducedTestForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BaseChangeInductionRules
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
open GeneralLinearForms.Descent GeneralLinearForms.LanglandsGroupStatements.Pair GeneralLinearForms.Main.Top Complex
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {φ ψ x : Pl k → ℂ} {a b : Sys k}

theorem core [Footing] : Core := Footing.core
theorem api (K : Type) [Field K] [NumberField K] : Local.LocalRootRules K := Local.s_lr K (unr K)
theorem lrTw (K : Type) [Field K] [NumberField K] : Local.LrTw K := ((Local.inverseRootsTwistInduction_holds K).2 (api K)).1
theorem uq : SystemClassClosureAndUniqueness := systemUniquenessImplication_holds auxiliary_assembly_step_holds degs s_chr was indM waP (s_sep degs s_chr (s_fam s_fg))
theorem famA : SeparatingUnramifiedCharacters := separatingFamilyImplication_holds s_fg
theorem sepA : TwistSeparationAllFields := separationAllFieldsImplication_holds degs s_chr famA
theorem cone : Cone := s_cone s_lim s_null
theorem cmp : Local.Cmp := Local.s_cmp Local.s_refl (api ℚ)
theorem mass : EpsilonFactors₂.Mass := EpsilonFactors₂.s_mass EpsilonFactors₂.s_codim
theorem everyQ [Footing] : Main.Everywhere ℚ := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  exact (rationalFieldConclusion_holds (core.frame L Θ hE).choose.toFrame).2.1
theorem wholeQ [Footing] : Link.CompletedRiemannHypothesisSystems ℚ := (Link.whole everyQ ℚ (unr ℚ) GoodFieldModel.goodField_rat.1).1
theorem epsilonFactors_base_rat [Footing] : EpsilonFactors₂.Base ℚ := EpsilonFactors₂.base_of (unr ℚ) wholeQ
theorem localDataRules_and_unramified_rat [Footing] [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] : EpsilonFactors₂.LocalDataRules ℚ ∧ EpsilonFactors₂.Unr ℚ := (EpsilonFactors₂.three everyQ epsilonFactors_base_rat ℚ epsilonFactors_base_rat GoodFieldModel.goodField_rat.1).1.2
theorem productQ [Footing] [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] : EpsilonFactors₂.Product ℚ := (EpsilonFactors₂.three everyQ epsilonFactors_base_rat ℚ epsilonFactors_base_rat GoodFieldModel.goodField_rat.1).2.2

theorem innerProduct_self_zero_of_re_nonpos {c : ℂ} (b : Bd φ) (h : HasMeanInnerProduct φ φ c) (c0 : c.re ≤ 0) : HasMeanInnerProduct φ φ 0 :=
  (auxiliary_assembly_step_holds k).zero _ fun ε e => ⟨_, c, bounded_mul_conj b b, .of_forall fun v => by simp [mul_conj, normSq_eq_norm_sq, sq], h, c0.trans e.le⟩
theorem close_of_pairing_nat_ne_zero (bφ : Bd φ) (bψ : Bd ψ) (h1 : HasMeanInnerProduct φ φ 1) (h2 : HasMeanInnerProduct ψ ψ 1) {n : ℕ} (h : HasMeanInnerProduct φ ψ n) (n0 : n ≠ 0) : Close φ ψ := by
  have M := auxiliary_assembly_step_holds k
  refine innerProduct_self_zero_of_re_nonpos (bd_sub bφ bψ) (sub_l M bφ bψ (bd_sub bφ bψ) (sub_r M bφ bφ bψ h1 h) (sub_r M bψ bφ bψ (symm M h) h2)) ?_
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 n0
  simp; linarith
theorem pairing_congr_of_close {c : ℂ} (bφ : Bd φ) (bψ : Bd ψ) (bx : Bd x) (h : Close φ ψ) (i : HasMeanInnerProduct ψ x c) : HasMeanInnerProduct φ x c := by
  have M := auxiliary_assembly_step_holds k
  obtain ⟨C, hC⟩ := id bx
  have bw := bd_sub bφ bψ
  have z : HasMeanInnerProduct (φ - ψ) x 0 := M.zero _ fun ε e => ⟨_, _, bd_add (bd_const ε) (bd_smul (C ^ 2 / ε : ℝ) (bounded_mul_conj bw bw)), .of_forall fun v => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_conj, add_re, ← ofReal_mul, ofReal_re, normSq_eq_norm_sq, norm_mul, norm_conj]
    have := mul_le_mul_of_nonneg_left (hC v) (norm_nonneg ((φ - ψ) v))
    refine this.trans ?_
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ e]
    nlinarith [sq_nonneg (‖(φ - ψ) v‖ * C - ε), sq_nonneg ε, sq_nonneg (‖(φ - ψ) v‖ * C)],
    M.add _ _ _ _ (bd_const _) (bd_smul _ (bounded_mul_conj bw bw)) (by simpa using M.mul _ _ ε M.one) (M.mul _ _ _ h), by simp⟩
  simpa using add_l M bw bψ bx z i
theorem eventuallyEq_of_weaklyAutomorphic_of_pairing_ne_zero (ha : IsWeaklyAutomorphic a) (hb : IsWeaklyAutomorphic b) (h1 : HasMeanInnerProduct (tr a) (tr a) 1) (h2 : HasMeanInnerProduct (tr b) (tr b) 1) (h : ¬ HasMeanInnerProduct (tr a) (tr b) 0) : a =ᶠ[cofinite] b :=
  have ⟨⟨n, i⟩, e, _⟩ := waP k a b ha hb
  e (close_of_pairing_nat_ne_zero ((auxiliary_assembly_step_holds k).tm _ ((was k).tm _ ha)) ((auxiliary_assembly_step_holds k).tm _ ((was k).tm _ hb)) h1 h2 i fun n0 => h (by simpa [n0] using i))
theorem eq_of_close {R : Sys k → Prop} (r : LanglandsGroupStatements.Ring R) (ha : R a) (hb : R b) (h : Close (tr a) (tr b)) : a =ᶠ[cofinite] b :=
  uqA k a b ((uq k).2.1 R r a ha).1 ((uq k).2.1 R r b hb).1 h
theorem exists_nat_pairing_trace {R : Sys k → Prop} (r : LanglandsGroupStatements.Ring R) (ha : R a) (hb : R b) : ∃ n : ℕ, HasMeanInnerProduct (tr a) (tr b) n := ((uq k).2.1 R r a ha).2 b hb
theorem same_rep {R : Sys k → Prop} (r : LanglandsGroupStatements.Ring R) (ha : R a) (hb : R b) (h1 : HasMeanInnerProduct (tr a) (tr a) 1) (h2 : HasMeanInnerProduct (tr b) (tr b) 1) (h : ¬ HasMeanInnerProduct (tr a) (tr b) 0) : a =ᶠ[cofinite] b :=
  have ⟨n, i⟩ := exists_nat_pairing_trace r ha hb
  eq_of_close r ha hb (close_of_pairing_nat_ne_zero ((auxiliary_assembly_step_holds k).tm _ (r.tm _ ha)) ((auxiliary_assembly_step_holds k).tm _ (r.tm _ hb)) h1 h2 i fun n0 => h (by simpa [n0] using i))

variable [Algebra k K]
open Cuspidal.Mem in
theorem weaklyAutomorphic_res_of_weakBaseChange (b : WeakBaseChange k K) (h : IsWeaklyAutomorphic a) : IsWeaklyAutomorphic (res K a) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  have off := ev_up (E := K) (ev_notMem S)
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => res K (c i)) fun i _ => ?_).congr (off.mono fun w hw => ?_)
  · obtain ⟨⟨f, hf⟩, h1⟩ := hc i
    obtain ⟨Y, hY⟩ := b f ((ev_notMem S).mono fun v hv => ⟨_, hf v hv⟩)
    refine (was K).ofI (fl K) Y _ ((off.and hY).mono fun w ⟨o, h⟩ => h _ (hf _ o)) (((degs K).inf.and_eventually off).mono fun w ⟨_, o⟩ z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h1 _ o y hy, one_pow]
  · simp only [Finset.sum_apply, res, e _ hw]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
open Cuspidal.Mem in
theorem norm_ind {c : Sys K} {v : Pl k} (h : ∀ w : Pl K, w.under (𝓞 k) = v → ∀ z ∈ c w, ‖z‖ = 1) : ∀ z ∈ ind K c v, ‖z‖ = 1 := fun z hz => by
  obtain ⟨w, hw, hz⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le (ai_eq_sum_bind_nthRoots c v).le hz)
  obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 hz
  have := h w (mem_fib.1 hw) y hy
  rw [← (Polynomial.mem_nthRoots (deg_pos w)).1 hz, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (deg_pos w).ne').1 this
open Cuspidal.Mem in
theorem ind_sum {ι : Type} (s : Finset ι) (c : ι → Sys K) : (ind K (∑ i ∈ s, c i) : Sys k) = ∑ i ∈ s, ind K (c i) :=
  map_sum (AddMonoidHom.mk ⟨fun c : Sys K => (ind K c : Sys k), funext fun v => by simp [ind]⟩ compatible_with_add) c s
open Cuspidal.Mem in
theorem weaklyAutomorphic_ind_of_weakInduction (b : WeakInduction k K) {c : Sys K} (h : IsWeaklyAutomorphic c) : IsWeaklyAutomorphic (ind K c : Sys k) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  refine .congr ?_ (automorphicInduction_congr (δ := ∑ i, c i) ((ev_notMem S).mono fun w hw => by rw [e w hw, Finset.sum_apply]))
  rw [Cuspidal.automorphicInduction, ind_sum]
  refine IsWeaklyAutomorphic.sum _ _ fun i _ => ?_
  obtain ⟨⟨f, hf⟩, h1⟩ := hc i
  obtain ⟨Y, hY⟩ := b f S _ hf
  exact (was k).ofI (fl k) Y _ hY (((degs k).inf.and_eventually (ev_down (ev_notMem S))).mono fun v h => norm_ind fun w hw => h1 w (h.2 w hw))

end GeneralLinearForms.Soluble

import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.HoweOperator
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.IwasawaCartan
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.UniformBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IrreducibleSubquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CasselmanCriteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.WhittakerEigenvectorSupport

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace RegularSpaceTempered
open GeneralLinearForms.Pairs
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n : ℕ} {A B : Space L n}

theorem admissible (R : A.Regular) : IsAdmissible A.rep := by
  refine ⟨fun w => ?_, fun U => ?_⟩
  · obtain ⟨e, he⟩ := Space.level w.2
    exact GodementJacquetLocalFactors.Model.smooth (mem_of_superset ((e.isOpen n).mem_nhds Level.one_mem) ((Space.fixed_rep e w).2 he))
  obtain ⟨ε, ε0, h⟩ := Level.exists_subset (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨e, he⟩ := Level.exists_lt (v := v) ε0
  obtain ⟨S, H⟩ := (s_uniform L).bound n e
  obtain ⟨C, H⟩ := H 1 one_pos
  refine FiniteDimensional.of_injective (LinearMap.funLeft ℂ ℂ (Subtype.val : S → _) ∘ₗ A.W.subtype ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun w z => ?_)
  refine Subtype.ext (Subtype.ext (RegularInnerProduct.eq_zero w.1.2 ((H A R _ w.1.2 ((Space.fixed_rep e _).1
    ((Submodule.span_le (p := fixedBy A.rep (e.grp n)) (s := {x | ∀ g ∈ U, A.rep g x = x})).2 (fun x hx g hg => hx g (h e he hg)) w.2))).1.trans_eq ?_)))
  rw [Finset.sum_eq_zero fun g hg => by rw [show w.1.1 g = 0 from congrFun z ⟨g, hg⟩, norm_zero, zero_pow two_ne_zero], mul_zero]

variable {π σ : Irr v n} {Λ : Module.Dual ℂ π.V}
theorem tempered (h : Set.BijOn (π.coef Λ) Set.univ A.W) : π.Tempered := ((s_decay L).tempered n π).2 fun k c ⟨le, e, x, E⟩ => by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ((map_ne_zero_iff _ (inj h)).2 E.2.1)
  obtain ⟨y, -, y0, H⟩ := s_seen L n π.toAdm Λ k c e x g (whittaker h) E hg
  have q1 := one_lt_q (v := v)
  have q0 := one_pos.trans q1
  have c0 := norm_pos_iff.2 E.1
  simp only [mul_zero, order]
  refine ⟨neg_nonneg.2 (not_lt.1 fun lt => ?_), fun kn => ?_⟩
  · set σ := Real.logb (q v) ‖c‖ / (k + 1) with hσ
    have σ0 : 0 < σ := by positivity
    obtain ⟨C, hC⟩ := (A.whittaker _ (mem h x)).2 σ σ0 {y} isCompact_singleton
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / ‖Λ (π.ρ y x)‖) (Real.one_lt_rpow q1 σ0)
    have := hC (step n k j) y rfl
    have s : ∑ i, |(step n k j i : ℝ)| = k * j := by
      rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (by rw [step]; split_ifs <;> simp)]
      exact_mod_cast sum_step le (j : ℤ)
    have ec : ‖c / half v n k‖ = q v ^ (σ * (k + 1) - k * (n - k) / 2) := by
      rw [norm_div, Real.rpow_sub q0, hσ, div_mul_cancel₀ _ (by positivity), Real.rpow_logb q0 q1.ne' c0, half, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast q0.le, Nat.cast_mul, Nat.cast_sub le, one_div_mul_eq_div]
    rw [← diagPow, diagPow_step, zpow_natCast, Adm.coef, H, s, twoRho_step le, norm_mul, norm_pow, ec, ← Real.rpow_mul_natCast q0.le, ← div_le_iff₀ (by positivity), mul_div_right_comm,
      ← Real.rpow_sub q0, ← le_div_iff₀ (norm_pos_iff.2 y0)] at this
    refine hj.not_ge (le_of_eq_of_le ?_ this)
    rw [← Real.rpow_mul_natCast q0.le]; congr 1; push_cast; ring
  · subst kn
    have := Space.norm_centre (mem h x) L.ϖ y
    rw [Adm.coef, ← pow_one (blockScalarDiagonal _ _), H, Adm.coef, norm_mul, mul_eq_right₀ (norm_ne_zero_iff.2 y0)] at this
    rw [show ‖c‖ = 1 by simpa [half] using this, Real.logb_one, neg_zero]
theorem range_eq (h : Set.BijOn (π.coef Λ) Set.univ A.W) : ↑A.W = Set.range (π.coef Λ) := by rw [← h.image_eq, Set.image_univ]
end RegularSpaceTempered

theorem s_regular {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_regular L := fun n A R => by
  refine ⟨?_, fun π Λ h => ⟨RegularSpaceTempered.tempered h, RegularSpaceTempered.one h R, fun b hb => ?_⟩⟩
  · let π : Adm v n := ⟨A.W, A.rep, RegularSpaceTempered.admissible R⟩
    have h : Set.BijOn (π.coef (LinearMap.proj 1 ∘ₗ A.W.subtype)) Set.univ A.W := by
      rw [show π.coef (LinearMap.proj 1 ∘ₗ A.W.subtype) = Subtype.val from funext fun w => funext fun g => congrArg w.1 (one_mul g)]
      exact ⟨fun w _ => w.2, Subtype.val_injective.injOn, fun w m => ⟨⟨w, m⟩, trivial, rfl⟩⟩
    exact ⟨⟨π, A.pos, RegularSpaceTempered.irreducible h R⟩, _, h⟩
  obtain ⟨b₀, h₀, e₀⟩ := RegularSpaceTempered.unitary h R
  choose l hl using Coeffs.lin b
  obtain ⟨E, hE⟩ := RegularSpaceTempered.pairing b₀ h₀ l (fun a y y' x => by rw [hl, hl, hl, b.add_left, b.smul_left]) fun g y x => by rw [hl, hl, hb]
  obtain ⟨c, hc⟩ := (s_simple v).schur n π E
  have e x : b.inner x x = conj c * size L (π.coef Λ x) := by rw [← hl, hE, hc, b₀.smul_left, e₀, (form_self _).1]
  have e' x : (b.inner x x).re = c.re * size L (π.coef Λ x) := by simp [e]
  obtain ⟨x, hx⟩ := RegularSpaceTempered.exists_one' h
  have p : 0 < (b.inner x x).re := lt_of_le_of_ne (b.re_inner_nonneg x) fun z => by
    simp [b.definite x (Complex.ext z.symm (conj_eq_iff_im.1 (b.conj_inner_symm x x)))] at hx
  exact ⟨c.re, by_contra fun z => (e' x ▸ p).not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 z) (size_nonneg _)), e'⟩

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n : ℕ} {A B : Space L n} {π σ : Irr v n}
theorem Irr.Fits.model (h : π.Fits A) (R : A.Regular) : Pairs.whittakerModel π.ρ L.ψ = A.W := by
  obtain ⟨Λ, h⟩ := h
  refine Set.ext fun w => ⟨fun ⟨Λ', x, a, e⟩ => ?_, fun m => have ⟨x, _, e⟩ := h.surjOn m; ⟨Λ, x, RegularSpaceTempered.whittaker h, e.symm⟩⟩
  obtain ⟨c, rfl⟩ := (RegularSpaceTempered.one h R Λ').1 a
  exact (e.trans (RegularSpaceTempered.coef_smul c x)).symm ▸ RegularSpaceTempered.mem h _
theorem Irr.Fits.unique (h : π.Fits A) (h' : π.Fits B) (R : A.Regular) : A.W = B.W := by
  obtain ⟨Λ, h⟩ := h
  obtain ⟨Λ', h'⟩ := h'
  obtain ⟨c, rfl⟩ := (RegularSpaceTempered.one h R Λ').1 (RegularSpaceTempered.whittaker h')
  obtain ⟨x, hx⟩ := RegularSpaceTempered.exists_one' h'
  have c0 : c ≠ 0 := fun e => by simp [e] at hx
  refine SetLike.coe_injective ?_
  rw [RegularSpaceTempered.range_eq h, RegularSpaceTempered.range_eq h', funext (RegularSpaceTempered.coef_smul c)]
  exact ((MulAction.surjective (Units.mk0 c c0)).range_comp _).symm
omit [AdeleTopologyProperties K] in
theorem Irr.Fits.comp (h : π.Fits A) (E : σ.ρ.IntertwiningMap π.ρ) (hE : Function.Bijective E) : σ.Fits A := by
  obtain ⟨Λ, h⟩ := h
  refine ⟨Λ ∘ₗ E.toLinearMap, ?_⟩
  rw [show σ.coef (Λ ∘ₗ E.toLinearMap) = π.coef Λ ∘ E from funext fun x => funext fun g => congrArg Λ (E.isIntertwining _ _ g x)]
  exact h.comp hE.bijOn_univ

end GeneralLinearForms.LocalBijection

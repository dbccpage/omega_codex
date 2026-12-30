import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscriminantOrder
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscCentres

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc.IsCover
open Pointwise IntermediateField MulAction

variable {q : ℕ} [Fact q.Prime] {Γ M : Type} [Field M] [Algebra (PadicAlgCl q) M] [Group Γ]
  [MulSemiringAction Γ M] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype Γ] {t : M}
  {V W R : ValuationSubring M} {a : PadicAlgCl q} (h : IsCover (PadicAlgCl q) Γ t)
include h

theorem exists_mul_isBounded (max : MaximumPrinciple) (hR : IsGauss q t R) {x : M}
    (hx : ∀ g : Γ, g • x ∈ R) : ∃ p : M, (∀ g : Γ, g • p = p) ∧ R.valuation p = 1 ∧ IsBounded q t (p * x) := by
  obtain ⟨p, p0, hp⟩ := (isAlgebraic_adjoin_iff.1 (h.isAlgebraic.1 x)).exists_integral_multiple
  obtain ⟨c, hc⟩ := hR.exists_valuation_eq (h.isAlgebraic.1 p.1)
  have fixed := (h.fixed _).2 (mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) (algebra_adjoin_le_adjoin _ _ p.2))
  have one : R.valuation (algebraMap _ M c⁻¹ * p) = 1 := by simp [← hc, p0]
  refine ⟨_, fixed, one, max q M t _ h.transcendental h.isAlgebraic (fun R' hR' => ?_) fun a W _ hW => ?_⟩
  · obtain ⟨g, rfl⟩ := h.exists_smul_gauss hR hR'
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, smul_mul', fixed]
    exact mul_mem (R.mem_of_valuation_le_one _ one.le) (hx _)
  · have mem (y : Algebra.adjoin (PadicAlgCl q) {t}) : algebraMap _ M y ∈ W := by
      obtain ⟨P, e⟩ := Algebra.adjoin_eq_exists_aeval _ _ y
      simpa [e] using aeval_mem hW P
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 <| show IsIntegral W (p.1 * x) from
      hp.map_of_comp_eq ((algebraMap _ M).codRestrict W mem) (RingHom.id M) rfl
    rw [mul_assoc, ← hy]
    exact mul_mem (hW.1.2 _) y.2

variable [DecidableEq Γ]

theorem exists_conjugateDet_div (max : MaximumPrinciple) {f : Γ → M} (hf : ∀ i, IsBounded q t (f i))
    (ha : ‖a‖ < 1) (hW : HasValue q t a W) {c : Γ → PadicAlgCl q} (c0 : c ≠ 0)
    (hc : ∀ g : Γ, W.valuation (∑ i, g • f i * algebraMap _ M (c i)) ≤ W.valuation (t - algebraMap _ M a)) :
    ∃ f' : Γ → M, (∀ i, IsBounded q t (f' i)) ∧ conjugateDet f' = conjugateDet f / (t - algebraMap _ M a) := by
  obtain ⟨j, hj⟩ := Finite.exists_max (‖c ·‖)
  have j0 : c j ≠ 0 := fun e => c0 (funext fun i => by simpa [e] using hj i)
  set x := ∑ i, f i * algebraMap _ M (c i / c j)
  have hx : IsBounded q t x := fun V hV ht => sum_mem fun i _ => mul_mem (hf i V hV ht)
    ((hV _).2 (by simpa using div_le_one_of_le₀ (hj i) (norm_nonneg _)))
  have smul (g : Γ) : g • x = (∑ i, g • f i * algebraMap _ M (c i)) / algebraMap _ M (c j) := by
    simp only [x, Finset.smul_sum, smul_mul', h.smul_constant]
    simp only [map_div₀, Finset.sum_div, mul_div_assoc]
  have unit {V : ValuationSubring M} (mem : x ∈ V) (e : V.valuation (t - algebraMap _ M a) = 1) :=
    (valuation_le_iff_div_mem (h.sub_ne_zero a)).1 (((V.valuation_le_one_iff _).2 mem).trans e.ge)
  refine ⟨Function.update f j (x / (t - algebraMap _ M a)),
    (Function.forall_update_iff f fun _ => IsBounded q t).2 ⟨?_, fun i _ => hf i⟩, ?_⟩
  · refine max q M t _ h.transcendental h.isAlgebraic
      (fun R hR => unit (mem_of_isGauss hx hR) (hR.unit a ha.le)) fun b W' hb hW' => ?_
    rcases eq_or_ne b a with rfl | ne
    · obtain ⟨g, rfl⟩ := h.exists_smul_place hW hW'
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, smul_div₀', (h.sub b).smul_self,
        ← valuation_le_iff_div_mem (h.sub_ne_zero b), smul, map_div₀, valuation_const hW.1.2 j0, div_one]
      exact hc _
    · have e := valuation_const hW'.1.2 (_root_.sub_ne_zero.2 ne)
      exact unit (mem_of_hasValue hx hb hW')
        ((W'.valuation.map_eq_of_sub_lt (by rw [e]; simpa using hW'.2)).trans e)
  · have := Matrix.det_updateCol_sum (Matrix.of fun g i : Γ => g • f i) j
      fun i => algebraMap _ M (c i / c j) / (t - algebraMap _ M a)
    rw [div_self j0, map_one, smul_eq_mul, one_div_mul_eq_div] at this
    refine (congrArg Matrix.det (Matrix.ext fun g i => ?_)).trans this
    rcases eq_or_ne i j with rfl | ne
    · rw [Matrix.of_apply, Function.update_self, Matrix.updateCol_self, smul_div₀', (h.sub a).smul_self,
        smul, Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
    · simp [ne]

variable [FaithfulSMul Γ M]

theorem exists_conjugateDet_unit (hR : IsGauss q t R) (tame : ∀ g : Γ, g • R = R → ¬ q ∣ orderOf g) :
    ∃ f : Γ → M, (∀ (g : Γ) i, g • f i ∈ R) ∧ R.valuation (conjugateDet f) = 1 := by
  classical
  let B : Submonoid M :=
    { carrier := {x | ∀ g : Γ, g • x ∈ R}
      one_mem' := by simp
      mul_mem' := fun hx hy g => by simpa using mul_mem (hx g) (hy g) }
  let χ (g : Γ) : B →* IsLocalRing.ResidueField R := (IsLocalRing.residue R).toMonoidHom.comp
    { toFun x := ⟨g • x.1, x.2 g⟩
      map_one' := by ext; simp
      map_mul' x y := by ext; simp }
  have inj : Function.Injective χ := fun g g' e => by
    have near (x : M) (hx : ∀ g : Γ, g • x ∈ R) : R.valuation ((g * g'⁻¹) • x - x) < 1 := by
      simpa [mul_smul] using residue_eq_iff.1
        (DFunLike.congr_fun e ⟨g'⁻¹ • x, fun k => mul_smul k g'⁻¹ x ▸ hx _⟩)
    rw [← mul_inv_eq_one]
    generalize g * g'⁻¹ = k at near
    replace near (x : M) (hx : x ∈ R) : R.valuation (k • x - x) < 1 := by
      obtain ⟨y, hy, H⟩ := exists_separating h.smooth R {1, x}
      have h₁ := near y fun g => by simpa using (H g).2 1
      have h₂ := near _ fun g => (H g).2 x (by simp) hx
      have one := valuation_eq_one_of_sub_one (V := R) (a := k • y)
        (by simpa using R.valuation.map_add_lt h₁ hy)
      rw [← one_mul (R.valuation _), ← congrArg (· * _) one, ← map_mul,
        show k • y * (k • x - x) = k • (y * x) - y * x - (k • y - y) * x by rw [smul_mul']; ring]
      refine R.valuation.map_sub_lt h₂ ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((R.valuation_le_one_iff _).2 hx)).trans_lt h₁
    have := tame k <| smul_eq_of_mapsTo h.smooth fun x hx =>
      mem_of_sub_lt_one hx (R.valuation.map_sub_swap .. ▸ near x hx)
    exact eq_of_smul_eq_smul fun x : M =>
      (hR.smul_eq_self h.isAlgebraic (h.smul_constant k) near this (by simp)).trans (one_smul _ _).symm
  have span := span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom _ _).comp χ inj)
  let b := Module.Basis.ofSpan span.ge
  have σ := (Pi.basisFun (IsLocalRing.ResidueField R) Γ).indexEquiv b
  choose f hf using fun i => Module.Basis.ofSpan_subset span.ge ⟨σ i, rfl⟩
  refine ⟨fun i => f i, fun g i => (f i).2 g, ?_⟩
  rw [conjugateDet, ← coe_det (V := R) (A := .of fun g i : Γ => g • (f i).1) fun g i => (f i).2 g,
    ← R.valuation_eq_one_iff, ← isUnit_map_iff (IsLocalRing.residue R), RingHom.map_det,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  have := b.linearIndependent.comp σ σ.injective
  rwa [← show _ = b ∘ σ from funext hf] at this

theorem exists_basis (max : MaximumPrinciple) (hR : IsGauss q t R)
    (tame : ∀ g : Γ, g • R = R → ¬ q ∣ orderOf g) :
    ∃ f : Γ → M, (∀ i, IsBounded q t (f i)) ∧ R.valuation (conjugateDet f) = 1 ∧
      ∀ a W, ‖a‖ < 1 → HasValue q t a W →
        W.valuation (conjugateDet f) ^ 2 * W.valuation (t - algebraMap _ M a) ^ (stabilizer Γ W).index =
          W.valuation (t - algebraMap _ M a) ^ Nat.card Γ := by
  have := h.smulCommClass
  obtain ⟨V, le, hV⟩ := hR.exists_isEnd
  have pos := (isParameter_end hV).pos
  have le_one {f : Γ → M} (hf : ∀ i, IsBounded q t (f i)) : V.valuation (conjugateDet f) ≤ 1 :=
    det_le_one fun g i => isBounded_smul (h.smul_self g) (hf i) V hV.1 hV.2
  obtain ⟨f, hf, one⟩ : ∃ f : Γ → M, (∀ i, IsBounded q t (f i)) ∧ R.valuation (conjugateDet f) = 1 := by
    obtain ⟨f, hf, one⟩ := h.exists_conjugateDet_unit hR tame
    choose p fixed unit hp using fun i => h.exists_mul_isBounded max hR (hf · i)
    have : conjugateDet (fun i => p i * f i) = (∏ i, p i) * conjugateDet f := by
      simp [conjugateDet, ← Matrix.det_mul_row, fixed]
    exact ⟨_, hp, by simp [this, unit, one]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, V.valuation t ^ k < V.valuation (conjugateDet f) := by
    obtain ⟨c, k, e⟩ := exists_valuation_eq_monomial (isParameter_end hV).ne
      ((h.fixed _).1 (smul_discriminant · f))
    have : R.valuation (algebraMap _ M c) = 1 := by
      simpa [one, hR.eq_one] using congrArg (V.mapOfLE R le) e.symm
    rw [hV.1.eq_one.2 (hR.1.eq_one.1 this), one_mul, map_pow] at e
    refine ⟨k.toNat + 1, lt_of_lt_of_le ?_ (pow_le_of_le_one zero_le (le_one hf) two_ne_zero)⟩
    rw [e, ← zpow_natCast]
    exact zpow_lt_zpow_right_of_lt_one₀ pos hV.2 (by omega)
  by_contra! H
  induction k generalizing f with
  | zero => exact (le_one hf).not_gt (by simpa using hk)
  | succ k ih =>
    obtain ⟨a, W, ha, hW, ne⟩ := H f hf one
    obtain ⟨c, c0, hc⟩ := ((h.sub a).discriminant_eq_or (h.isParameter hW)
      (by simpa only [map_natCast] using valuation_const hW.1.2
            (Nat.cast_ne_zero.2 (Nat.card_pos (α := stabilizer Γ W)).ne'))
      (fun g i => mem_of_hasValue (isBounded_smul (h.smul_self g) (hf i)) ha hW) hW.1.2).resolve_left ne
    obtain ⟨f', hf', e⟩ := h.exists_conjugateDet_div max hf ha hW c0 hc
    refine ih f' hf' (by simp [e, one, hR.unit a ha.le]) ?_
    rwa [e, map_div₀, V.valuation.map_sub_eq_of_lt_left (hV.lt a ha), lt_div_iff₀ pos, ← pow_succ]

omit [DecidableEq Γ] in
theorem riemann_hurwitz (max : MaximumPrinciple)
    (tame : ∀ R, IsGauss q t R → ∀ g : Γ, g • R = R → ¬ q ∣ orderOf g) (hV : IsEnd q t V) {r : M}
    (gauss : ∀ R, IsGauss q t R → r ∈ R)
    (points : ∀ a W, ‖a‖ < 1 → HasValue q t a W →
      W.valuation r * W.valuation (t - algebraMap _ M a) ^ (stabilizer Γ W).index ≤
        W.valuation (t - algebraMap _ M a) ^ Nat.card Γ) :
    V.valuation r * V.valuation t ^ (2 * (h.centreGroup V).index) ≤
      V.valuation t ^ (Nat.card Γ + (stabilizer Γ V).index) := by
  classical
  have := h.smulCommClass
  obtain ⟨R, hR, le⟩ := h.exists_gauss_ge hV
  obtain ⟨f, hf, one, H⟩ := h.exists_basis max hR (tame R hR)
  have h0 : conjugateDet f ^ 2 ≠ 0 := R.valuation.ne_zero_iff.1 (by simp [one])
  have bound : IsBounded q t (r / conjugateDet f ^ 2) := by
    refine max q M t _ h.transcendental h.isAlgebraic (fun R' hR' => ?_) fun a W ha hW => ?_
    · rw [div_eq_mul_inv]
      exact mul_mem (gauss R' hR') ((hR.mem_iff hR' (inv_mem ((h.fixed _).1 (smul_discriminant · f)))).1
        (R.mem_of_valuation_le_one _ (by simp [one])))
    · rw [← valuation_le_iff_div_mem h0, map_pow]
      exact le_of_mul_le_mul_right ((points a W ha hW).trans (H a W ha hW).ge)
        (pow_pos (h.isParameter hW).pos _)
  have hgf (g : Γ) (i) := isBounded_smul (h.smul_self g) (hf i)
  refine (mul_le_mul' (((valuation_le_iff_div_mem h0).2 (bound V hV.1 hV.2)).trans_eq (map_pow ..))
    le_rfl).trans (h.discriminant_le (isParameter_end hV) (hV.1.natCast fun dvd => ?_)
      (fun g i => hgf g i V hV.1 hV.2) _ fun k hk g i => ?_)
  · obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' q dvd
    refine tame R hR s ((isGauss_smul (h.smul_self s) hR).eq_of_ge h.isAlgebraic hR ?_ le) (by simp [hs])
    exact (mem_stabilizer_iff.1 s.2).ge.trans (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 le)
  · have mem := hgf g i V hV.1 hV.2
    obtain ⟨c, hc⟩ := exists_constant (isParameter_end hV).ne (h.isAlgebraic.1 _) mem
    have : IsBounded q t (g • f i - algebraMap _ M c) := fun V' e l =>
      sub_mem (hgf g i V' e l) ((e c).2 ((hV.1 c).1 (mem_of_sub_lt_one mem hc)))
    simpa [smul_sub] using V.valuation.map_sub_lt
      ((hk _ (isBounded_smul (h.smul_self k) this)).2 ((smul_valuation_lt_one k).2 hc)) hc

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc.IsCover

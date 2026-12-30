import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.CompactGroupMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology InnerProductSpace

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
namespace CuspModelNearKernel
section
variable {H V W : Type} [Group H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [AddCommGroup W] [Module ℂ W]
def defect (ρ : Representation ℂ H V) (S : Finset (H →₀ ℂ)) (ε : ℝ) (y : V) : ℝ := ∑ ν ∈ S, ‖comb ρ ν y‖ ^ 2 - ε * ‖y‖ ^ 2
def IsUnitary (ρ : Representation ℂ H V) : Prop := ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
variable {ρ : Representation ℂ H V} {S : Finset (H →₀ ℂ)} {ε : ℝ}

theorem comb_apply (π : Representation ℂ H W) (ν : H →₀ ℂ) (x : W) : comb π ν x = ν.sum fun g c => c • π g x := by
  simp [comb, Finsupp.sum, LinearMap.sum_apply]
theorem comb_map {π : Representation ℂ H W} {f : W →ₗ[ℂ] V} (hf : ∀ g x, f (π g x) = ρ g (f x)) (ν : H →₀ ℂ) (x : W) : comb ρ ν (f x) = f (comb π ν x) := by
  simp [comb_apply, Finsupp.sum, hf]
theorem IsUnitary.norm (u : IsUnitary ρ) (g : H) (x : V) : ‖ρ g x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, u]
theorem IsUnitary.comb (u : IsUnitary ρ) (ν : H →₀ ℂ) (x : V) : ‖comb ρ ν x‖ ≤ (ν.sum fun _ c => ‖c‖) * ‖x‖ := by
  rw [comb_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun g _ => by rw [norm_smul, u.norm]
theorem IsUnitary.continuous (u : IsUnitary ρ) : Continuous (defect ρ S ε) :=
  (continuous_finsetSum _ fun ν _ => (AddMonoidHomClass.continuous_of_bound _ _ (u.comb ν)).norm.pow 2).sub (by fun_prop)
theorem defect_add {a b : V} (h : ⟪a, b⟫_ℂ = 0) (h' : ∀ ν, ⟪comb ρ ν a, comb ρ ν b⟫_ℂ = 0) : defect ρ S ε (a + b) = defect ρ S ε a + defect ρ S ε b := by
  simp only [defect, map_add, @norm_add_sq ℂ, h, h', map_zero, mul_zero, add_zero, Finset.sum_add_distrib]; ring
theorem pythagoras_sum_of_orthogonal {ι : Type} (s : Finset ι) (u : ι → V) (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ⟪u i, u j⟫_ℂ = 0) : ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  simp only [← @inner_self_eq_norm_sq ℂ, sum_inner, inner_sum, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_eq_single_of_mem i hi fun j hj e => by rw [h i hi j hj e, map_zero]
abbrev core (f : W →ₗ[ℂ] V) (hf : Function.Injective f) : InnerProductSpace.Core ℂ W where
  inner x y := ⟪f x, f y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by simp only [map_add, inner_add_left]
  smul_left _ _ _ := by simp only [map_smul, inner_smul_left]
  definite _ h := hf ((inner_self_eq_zero.1 h).trans (map_zero f).symm)

theorem mem_closure (D : Submodule ℂ V) (e : ℕ → ℕ → V) (he : ∀ k i, e k i ∈ D) (bessel : ∀ k y, ∑' i, ‖⟪y, e k i⟫_ℂ‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2) (F : V)
    (parseval : ‖F‖ₑ ^ 2 ≤ liminf (fun k => ∑' i, ‖⟪F, e k i⟫_ℂ‖ₑ ^ 2) atTop) : F ∈ closure (D : Set V) := by
  refine Metric.mem_closure_iff.2 fun δ δ0 => ?_
  by_cases c : ‖F‖ < δ
  · exact ⟨0, D.zero_mem, by simpa using c⟩
  have p : 0 ≤ ‖F‖ ^ 2 - δ ^ 2 := by nlinarith
  have l : ENNReal.ofReal (‖F‖ ^ 2 - δ ^ 2) < ‖F‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff_of_nonneg p]; nlinarith
  obtain ⟨k, hk⟩ := (eventually_lt_of_lt_liminf (l.trans_le parseval)).exists
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hk
  obtain ⟨s, hs⟩ := hk
  let E := Submodule.span ℂ (e k '' s)
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  have le : E ≤ D := Submodule.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact he k i)
  refine ⟨E.starProjection F, le (E.starProjection_apply_mem F), ?_⟩
  rw [Finset.sum_congr rfl (g := fun i => ‖⟪E.starProjection F, e k i⟫_ℂ‖ₑ ^ 2) fun i hi => by
    rw [E.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (Set.mem_image_of_mem _ hi))]] at hs
  have := (hs.trans_le (ENNReal.sum_le_tsum s)).trans_le (bessel k _)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff_of_nonneg p] at this
  have q := @norm_add_sq ℂ _ _ _ _ (F - E.starProjection F) (E.starProjection F)
  rw [sub_add_cancel, E.starProjection_inner_eq_zero F _ (E.starProjection_apply_mem F), map_zero] at q
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 δ0.le (by linarith)
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : Representation ℂ (GLv v n) V} (u : IsUnitary ρ) {e : Level v} {S : Finset (GLv v n →₀ ℂ)} {ε : ℝ}
include u
theorem kill (h : NearlyKill e S ε) : ∃ S' : Finset (GLv v n), ∀ F ≠ 0, Fixed ρ (e.grp n) F → (∀ g ∈ S', g ∉ e.grp n → ⟪F, ρ g F⟫_ℂ = 0) →
    ∃ y ∈ Submodule.span ℂ (Set.range (ρ · F)), Fixed ρ (e.grp n) y ∧ defect ρ S ε y < 0 := by
  obtain ⟨U, c, hU, fix, lt⟩ := h
  let d (ν : GLv v n →₀ ℂ) := ν.sum fun g a => a • c.mapDomain (g • ·)
  let A := c.support ∪ S.biUnion fun ν => (d ν).support
  refine ⟨Finset.image₂ (fun x y => x.out⁻¹ * y.out) A A, fun F F0 hF orth => ?_⟩
  rw [← hU] at hF orth ⊢
  let T := Finsupp.linearCombination ℂ fun x : GLv v n ⧸ U => ρ x.out F
  have move g b : ρ g (T b) = T (b.mapDomain (g • ·)) := by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    congr 2
    funext x
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul U (g * x.out)
    have : g • x = (g * x.out : GLv v n) := by rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out]
    simp only [Function.comp, this, hκ, map_mul, Module.End.mul_apply, hF _ κ.2]
  have nrm (b : GLv v n ⧸ U →₀ ℂ) (hb : b.support ⊆ A) : ‖T b‖ ^ 2 = (b.sum fun _ z => ‖z‖ ^ 2) * ‖F‖ ^ 2 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, pythagoras_sum_of_orthogonal _ _ fun x hx y hy ne => ?_]
    · simp only [norm_smul, u.norm, mul_pow, Finsupp.sum, Finset.sum_mul]
    have := orth _ (Finset.mem_image₂_of_mem (hb hx) (hb hy)) fun m => ne (by rw [← x.out_eq, ← y.out_eq]; exact (QuotientGroup.eq.2 m).symm)
    rw [← u x.out, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    rw [inner_smul_left, inner_smul_right, this, mul_zero, mul_zero]
  refine ⟨T c, Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun κ hκ => ?_, ?_⟩
  · rw [move]
    congr 1
    ext x
    rw [← smul_inv_smul κ x, Finsupp.mapDomain_apply_of_injective (MulAction.injective κ), fix κ hκ]
  rw [defect, nrm c Finset.subset_union_left, Finset.sum_congr rfl (g := fun ν => ((d ν).sum fun _ z => ‖z‖ ^ 2) * ‖F‖ ^ 2) fun ν hν => ?_, ← Finset.sum_mul, ← mul_assoc, ← sub_mul]
  · exact mul_neg_of_neg_of_pos (sub_neg.2 lt) (by positivity)
  rw [← nrm _ ((Finset.subset_biUnion_of_mem (fun ν => (d ν).support) hν).trans Finset.subset_union_right)]
  simp only [comb_apply, d, map_finsuppSum, map_smul, move]

variable (ρ) in
def Copy (π : Irr v n) (f : π.V →ₗ[ℂ] V) : Prop := (∃ γ, π.Global γ) ∧ ∀ g x, f (π.ρ g x) = ρ g (f x)
omit u in
theorem Copy.inj {π : Irr v n} {f} (h : Copy ρ π f) (f0 : f ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => by_contra fun x0 => f0 (LinearMap.ker_eq_top.1 (top_unique ?_))
  rw [← GodementJacquetLocalFactors.Model.span_top π.irr x0, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact (h.2 g x).trans (by rw [hx, map_zero])

variable [AdeleTopologyProperties K]
theorem Copy.proj {π σ : Irr v n} {f f'} (h : Copy ρ π f) (h' : Copy ρ σ f') :
    ∃ p : σ.V →ₗ[ℂ] π.V, (∀ g x, p (σ.ρ g x) = π.ρ g (p x)) ∧ ∀ x y, ⟪f (p x), f y⟫_ℂ = ⟪f' x, f y⟫_ℂ := by
  by_cases f0 : f = 0
  · exact ⟨0, by simp, by simp [f0]⟩
  obtain ⟨γ, φ, hφ, i, c, -⟩ := h.1
  have can g x y : ⟪x, f (π.ρ g⁻¹ y)⟫_ℂ = ⟪ρ g x, f y⟫_ℂ := by rw [← u g, ← h.2, Representation.self_inv_apply]
  have sm x : SmoothVector π.ρ.dual (innerₛₗ ℂ (f' x) ∘ₗ f) := GodementJacquetLocalFactors.Model.smooth (mem_of_superset ((σ.adm.1 x).mem_nhds (show σ.ρ 1 x = x by simp))
    fun g (hg : σ.ρ g x = x) => LinearMap.ext fun y => (can g _ y).trans (by rw [← h'.2, hg]; rfl))
  choose p hp using fun x => (Coeffs.riesz (s_model K _ _ _ _ _ c).2 (core f (h.inj f0)) (fun g x y => show ⟪f _, f _⟫_ℂ = ⟪f _, f _⟫_ℂ by rw [h.2, h.2, u]) _).1 (sm x)
  have hp x y : ⟪f (p x), f y⟫_ℂ = ⟪f' x, f y⟫_ℂ := (hp x y).symm
  have ext {x x'} (a : ∀ y, ⟪f x, f y⟫_ℂ = ⟪f x', f y⟫_ℂ) : x = x' := Coeffs.eq_of_forall_inner_eq (core f (h.inj f0)) a
  exact ⟨⟨⟨p, fun x x' => ext fun y => by simp only [hp, map_add, inner_add_left]⟩, fun a x => ext fun y => by simp only [hp, map_smul, inner_smul_left, RingHom.id_apply]⟩,
    fun g x => ext fun y => show ⟪f (p _), _⟫_ℂ = ⟪f (π.ρ g (p x)), _⟫_ℂ by rw [hp, h.2, h'.2, ← can, ← can, hp], hp⟩

variable (pos : ∀ π f x, Copy ρ π f → Fixed π.ρ (e.grp n) x → 0 ≤ defect ρ S ε (f x))
include pos
theorem sum_pos (N : ℕ) (π : Fin N → Irr v n) (f : ∀ i, (π i).V →ₗ[ℂ] V) (x : ∀ i, (π i).V) (h : ∀ i, Copy ρ (π i) (f i)) (hx : ∀ i, Fixed (π i).ρ (e.grp n) (x i)) :
    0 ≤ defect ρ S ε (∑ i, f i (x i)) := by
  induction N with
  | zero => simp [defect]
  | succ N ih =>
    choose p hp orth using fun i : Fin N => (h 0).proj u (h i.succ)
    let f' (i : Fin N) := f i.succ - f 0 ∘ₗ p i
    have h' i : Copy ρ _ (f' i) := ⟨(h _).1, fun g y => by simp only [f', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hp, (h _).2]⟩
    have o z (y : ∀ i : Fin N, (π i.succ).V) : ⟪∑ i, f' i (y i), f 0 z⟫_ℂ = 0 := by simp [sum_inner, f', inner_sub_left, orth]
    rw [show ∑ i, f i (x i) = ∑ i, f' i (x i.succ) + f 0 (x 0 + ∑ i, p i (x i.succ)) by simpa [Fin.sum_univ_succ, f'] using add_comm _ _, defect_add (o _ _) fun ν => by
      rw [comb_map (h 0).2, map_sum, Finset.sum_congr rfl fun i _ => comb_map (h' i).2 ν _, o]]
    exact add_nonneg (ih _ _ _ h' fun i => hx _) (pos _ _ _ (h 0) fun g hg => by simp only [map_add, map_sum, ← hp, hx _ g hg])

theorem closure_pos {y : V} (hy : y ∈ closure (Submodule.span ℂ {z | ∃ π f x, Copy ρ π f ∧ z = f x} : Set V)) (fix : Fixed ρ (e.grp n) y) : 0 ≤ defect ρ S ε y := by
  refine (isClosed_le continuous_const u.continuous).closure_subset (Metric.mem_closure_iff.2 fun δ δ0 => ?_)
  obtain ⟨z, hz, lt⟩ := Metric.mem_closure_iff.1 hy δ δ0
  obtain ⟨N, c, a, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose π f x h ha using fun i => (a i).2
  let U : OpenSubgroup (GLv v n) :=
    { carrier := ⋂ i, {g | (π i).ρ g (c i • x i) = c i • x i}
      one_mem' := by simp
      mul_mem' := fun {g g'} a b => Set.mem_iInter.2 fun i => show (π i).ρ (g * g') _ = _ by
        rw [map_mul, Module.End.mul_apply, Set.mem_iInter.1 b i, Set.mem_iInter.1 a i]
      inv_mem' := fun {g} a => Set.mem_iInter.2 fun i => show (π i).ρ g⁻¹ _ = _ by
        conv_lhs => rw [← Set.mem_iInter.1 a i, Representation.inv_self_apply]
      isOpen' := isOpen_iInter_of_finite fun i => (π i).adm.1 _ }
  obtain ⟨ν, sup, one, one', mean⟩ := s_means _ (Pairs.congr v n e.1) U
    (Pairs.isCompact_integralGL₇.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (Pairs.isOpen_Kl e.2.1)) fun _ h => h.1)
  refine ⟨_, sum_pos u pos N π f (fun i => comb (π i).ρ ν (c i • x i)) h fun i => (mean _ _ _ fun g hg => Set.mem_iInter.1 hg i).2, lt_of_le_of_lt ?_ lt⟩
  have : comb ρ ν y = y := by
    rw [comb_apply, Finsupp.sum_congr (g2 := fun _ c => c • y) fun g hg => by rw [fix g (sup hg)], Finsupp.sum, ← Finset.sum_smul]
    exact (congrArg (· • y) one).trans (one_smul _ _)
  have b := u.comb ν (y - ∑ i, c i • (a i).1)
  simpa only [dist_eq_norm, one', one_mul, map_sub, this, ha, map_sum, ← comb_map (h _).2, map_smul] using b

omit pos in
theorem exists_copy (h : NearlyKill e S ε) : ∃ S' : Finset (GLv v n), ∀ F ≠ 0, Fixed ρ (e.grp n) F → (∀ g ∈ S', g ∉ e.grp n → ⟪F, ρ g F⟫_ℂ = 0) →
    F ∈ closure (Submodule.span ℂ {z | ∃ π f x, Copy ρ π f ∧ z = f x} : Set V) → ∃ π f x, Copy ρ π f ∧ Fixed π.ρ (e.grp n) x ∧ defect ρ S ε (f x) < 0 := by
  refine (kill u h).imp fun S' H F F0 fix orth cl => ?_
  obtain ⟨y, hy, fy, lt⟩ := H F F0 fix orth
  by_contra! pos
  refine (closure_pos u pos (Submodule.span_le (p := Submodule.topologicalClosure _).2 ?_ hy) fy).not_gt lt
  rintro _ ⟨g, rfl⟩
  refine map_mem_closure (AddMonoidHomClass.continuous_of_bound (ρ g) 1 fun x => by rw [u.norm, one_mul]) cl fun z hz =>
    Submodule.mem_comap.1 (Submodule.span_le (p := Submodule.comap (ρ g) (Submodule.span ℂ _)).2 ?_ hz)
  rintro _ ⟨π, f, x, c, rfl⟩
  exact Submodule.subset_span ⟨π, f, _, c, (c.2 g x).symm⟩

end CuspModelNearKernel
end GeneralLinearForms.LocalBijection

import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem um (x y : Ql B.p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  have h := norm_algebraMap' (Ql B.p) (B.p : ℚ_[B.p])
  rwa [map_natCast, Padic.norm_p] at h

theorem inv_p_lt_one : ((B.p : ℝ)⁻¹) < 1 := by
  have := B.h7; apply inv_lt_one_of_one_lt₀; exact_mod_cast (by omega : 1 < B.p)

theorem norm_coe_coefficient_le_one (x : c.O) : ‖(x : Ql B.p)‖ ≤ 1 := by
  have h := x.2.2
  simpa [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] using h

theorem pComplete_coefficientRing (c : Coef B) (hO : CoefficientRingProperties) : ArtinSoluble.PComplete B.p c.O := by
  obtain ⟨⟨_, _, hc, -, hu, -, -⟩, -⟩ := hO B c
  refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  have h2 : ((B.p : c.O) : Ql B.p) = (B.p : Ql B.p) := by simp
  rw [h2, norm_p]; exact inv_p_lt_one.ne

theorem grp (c : Coef B) (hS : WeightRingProperties) : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D × Dg D) ∧ IsMulTorsionFree (WeightGroup D × Dg D) := by
  obtain ⟨m, ⟨e⟩⟩ := (hS B D c).1
  haveI : T2Space (WeightGroup D) := e.symm.toHomeomorph.t2Space
  haveI : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) :=
    ArtinSoluble.IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) e.symm.surjective
  refine ⟨inferInstance, ?_⟩
  exact Function.Injective.isMulTorsionFree (e.toMulEquiv.toMonoidHom.prodMap (MonoidHom.id (Dg D)))
    (Function.Injective.prodMap e.injective Function.injective_id)

theorem srRing (hO : CoefficientRingProperties) (hS : WeightRingProperties) : IsDomain (WeightDiamondIwasawaAlgebra D c) ∧ IsNoetherianRing (WeightDiamondIwasawaAlgebra D c) ∧
    IsIntegrallyClosed (WeightDiamondIwasawaAlgebra D c) ∧ IsLocalRing (WeightDiamondIwasawaAlgebra D c) := by
  obtain ⟨h1, h2⟩ := grp (D := D) c hS
  haveI := pComplete_coefficientRing c hO
  obtain ⟨⟨hd, hv, -⟩, -⟩ := hO B c
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem fin_norm {G : Type} [Monoid G] (μ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder μ) (g : G) : ‖(μ g : Ql B.p)‖ = 1 := by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : (μ g : Ql B.p) ^ n = 1 := by
    have := congrArg (fun φ : G →* (Ql B.p)ˣ => ((φ g : (Ql B.p)ˣ) : Ql B.p)) h1
    simpa using this
  have h3 : ‖(μ g : Ql B.p)‖ ^ n = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h3

theorem res_one {u : Ql B.p} (hu : ‖u‖ ≤ 1) {k : ℕ} (h : ‖u ^ B.p ^ k - 1‖ < 1) : ‖u - 1‖ < 1 := by
  let O1 : Subring (Ql B.p) := ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring).toSubring
  have mem : ∀ {x : Ql B.p}, x ∈ O1 ↔ ‖x‖ ≤ 1 := fun {x} => by
    simp [O1, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  have hv : ‖u - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (um _ _).trans (max_le hu (by simp))
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (B.fp.out) (⟨u - 1, mem.2 hv⟩ : O1) 1 k
  have e : u ^ B.p ^ k - 1 = (u - 1) ^ B.p ^ k + (B.p : Ql B.p) * ((u - 1) * (r : Ql B.p)) := by
    have := congrArg Subtype.val hr
    simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, Subring.coe_one,
      sub_add_cancel, one_pow, mul_one] at this
    rw [this]; ring
  by_contra hlt
  have h1 : ‖(u - 1) ^ B.p ^ k‖ = 1 := by rw [norm_pow, le_antisymm hv (not_lt.1 hlt), one_pow]
  have h2 : ‖(B.p : Ql B.p) * ((u - 1) * (r : Ql B.p))‖ < 1 := by
    rw [norm_mul, norm_mul, norm_p]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) inv_p_lt_one
      (mul_le_one₀ hv (norm_nonneg _) (mem.1 r.2))
  have h3 := um (u ^ B.p ^ k - 1) (-((B.p : Ql B.p) * ((u - 1) * (r : Ql B.p))))
  rw [← sub_eq_add_neg, e, add_sub_cancel_right, h1, ← e, norm_neg] at h3
  exact absurd h3 (not_le.2 (max_lt h h2))

theorem decomp {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G] (U : OpenSubgroup G)
    (x : ArtinSoluble.Iwasawa O G) : ∃ x', ArtinSoluble.Iwasawa.proj U (x - x') = 0 ∧
      x' ∈ Submodule.span O (Set.range (ArtinSoluble.Iwasawa.of O : G → ArtinSoluble.Iwasawa O G)) := by
  suffices ∀ L : ArtinSoluble.Iwasawa.Level O U, ∃ x', ArtinSoluble.Iwasawa.proj U x' = L ∧
      x' ∈ Submodule.span O (Set.range (ArtinSoluble.Iwasawa.of O : G → ArtinSoluble.Iwasawa O G)) by
    obtain ⟨x', h1, h2⟩ := this (ArtinSoluble.Iwasawa.proj U x)
    exact ⟨x', by rw [map_sub, h1, sub_self], h2⟩
  intro L
  induction L using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    exact ⟨a • ArtinSoluble.Iwasawa.of O g, by simp [MonoidAlgebra.smul_single],
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)⟩
  | add x y hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx; obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb], add_mem ha' hb'⟩

theorem tendsto_gen {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G]
    (f : ArtinSoluble.Iwasawa O G →+* Ql B.p)
    (hc : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (hle : ∀ a, ‖f a‖ ≤ 1) {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G}
    (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => f (x n)) NatHyperfilter₂ (𝓝 (f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_p_lt_one (B := B))
  obtain ⟨U, hU⟩ := hc k
  filter_upwards [h U k] with n hn
  obtain ⟨L, hL⟩ := Ideal.mem_span_singleton'.1 hn
  obtain ⟨a, rfl⟩ := ArtinSoluble.Iwasawa.proj_surjective U L
  have h1 : ArtinSoluble.Iwasawa.proj U (x n - y - (B.p : ArtinSoluble.Iwasawa O G) ^ k * a) = 0 := by
    rw [map_sub, ← hL, map_mul, map_pow, map_natCast, mul_comm, sub_self]
  rw [dist_eq_norm, ← map_sub]
  have h2 : ‖f ((B.p : ArtinSoluble.Iwasawa O G) ^ k * a)‖ ≤ ((B.p : ℝ)⁻¹) ^ k := by
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p]
    exact mul_le_of_le_one_right (by positivity) (hle a)
  have h3 := (um (f (x n - y - (B.p : ArtinSoluble.Iwasawa O G) ^ k * a)) (f ((B.p : ArtinSoluble.Iwasawa O G) ^ k * a))).trans (max_le (hU _ h1) h2)
  rw [← map_add, sub_add_cancel] at h3
  exact h3.trans_lt hk

theorem proj_of_sub_one {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G] (U : OpenSubgroup G)
    {g : G} (hg : g ∈ U) : ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of O g - 1) = 0 := by
  rw [map_sub, map_one, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.one_def,
    (QuotientGroup.eq_one_iff (N := U.toSubgroup) g).2 hg, sub_self]

variable {χ : Arith D} {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p}

theorem weightRingEvaluation_smul (hf : EvSr χ f) (o : c.O) (z : WeightDiamondIwasawaAlgebra D c) : f (o • z) = o * f z := by
  rw [Algebra.smul_def, map_mul, hf.1]

theorem gl_norm (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) (g : WeightGroup D × Dg D) :
    ‖f (ArtinSoluble.Iwasawa.of c.O g)‖ = 1 := by
  rw [show f (ArtinSoluble.Iwasawa.of c.O g) = _ from hf.2.1 g, norm_mul, fin_norm _ hμ, fin_norm _ χ.fδ, one_mul]

theorem norm_weightRingEvaluation_le_one (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) (z : WeightDiamondIwasawaAlgebra D c) : ‖f z‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  obtain ⟨z', h1, h2⟩ := decomp U z
  have h3 : ‖f z'‖ ≤ 1 := by
    clear h1
    induction h2 using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact (gl_norm hμ hf g).le
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact (um _ _).trans (max_le hx hy)
    | smul a x _ hx => rw [weightRingEvaluation_smul hf, norm_mul]; exact mul_le_one₀ (norm_coe_coefficient_le_one a) (norm_nonneg _) hx
  have h4 := (um (f (z - z')) (f z')).trans (max_le (by simpa using hU _ h1) h3)
  rwa [← map_add, sub_add_cancel] at h4

set_option maxHeartbeats 800000 in
theorem tendsto_weightRingEvaluation (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) {x : ℕ → WeightDiamondIwasawaAlgebra D c} {y : WeightDiamondIwasawaAlgebra D c}
    (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => f (x n)) NatHyperfilter₂ (𝓝 (f y)) :=
  tendsto_gen f hf.2.2 (norm_weightRingEvaluation_le_one hμ hf) h

theorem res_gen {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G]
    (f : ArtinSoluble.Iwasawa O G →+* Ql B.p)
    (hc : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (g : G) (hn : ‖f (ArtinSoluble.Iwasawa.of O g)‖ ≤ 1) : ‖f (ArtinSoluble.Iwasawa.of O g) - 1‖ < 1 := by
  obtain ⟨U, hU⟩ := hc 1
  obtain ⟨k, hk⟩ := ArtinSoluble.IsFiniteZpModule.pow_mem U g
  refine res_one hn (k := k) ?_
  have e : f (ArtinSoluble.Iwasawa.of O g) ^ B.p ^ k - 1 = f (ArtinSoluble.Iwasawa.of O (g ^ B.p ^ k) - 1) := by
    rw [map_sub, map_one f, map_pow (ArtinSoluble.Iwasawa.of O), map_pow f]
  rw [e]
  exact (hU _ (proj_of_sub_one U hk)).trans_lt (by rw [pow_one]; exact inv_p_lt_one)

theorem norm_weightRingEvaluation_of_sub_one_lt (hS : WeightRingProperties) (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) (g : WeightGroup D × Dg D) :
    ‖f (ArtinSoluble.Iwasawa.of c.O g) - 1‖ < 1 :=
  haveI := (grp (D := D) c hS).1
  res_gen f hf.2.2 g (gl_norm hμ hf g).le

set_option maxHeartbeats 800000 in
theorem norm_weightRingEvaluation_lt_one_of_not_isUnit (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) (z : WeightDiamondIwasawaAlgebra D c)
    (hz : ¬ IsUnit z) : ‖f z‖ < 1 := by
  haveI := (grp (D := D) c hS).1
  haveI := pComplete_coefficientRing c hO
  obtain ⟨⟨_, _, -, -, hu, -, -⟩, -⟩ := hO B c
  rw [ArtinSoluble.Iwasawa.isUnit_iff, hu] at hz
  obtain ⟨U, hU⟩ := hf.2.2 1
  have aug0 : ∀ w : WeightDiamondIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U w = 0 → ArtinSoluble.Iwasawa.aug c.O _ w = 0 := fun w hw => by
    rw [ArtinSoluble.Iwasawa.aug_eq U w, hw, map_zero]
  obtain ⟨z', h1, h2⟩ := decomp U z
  have h3 : ‖f z' - (ArtinSoluble.Iwasawa.aug c.O _ z' : c.O)‖ < 1 := by
    clear h1
    induction h2 using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; simpa using norm_weightRingEvaluation_of_sub_one_lt hS hμ hf g
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, Subring.coe_add, add_sub_add_comm]; exact (um _ _).trans_lt (max_lt hx hy)
    | smul a x _ hx =>
      simp only [weightRingEvaluation_smul hf, map_smul, smul_eq_mul, Subring.coe_mul, ← mul_sub, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_coefficient_le_one a)) hx
  have e : ArtinSoluble.Iwasawa.aug c.O _ z = ArtinSoluble.Iwasawa.aug c.O _ z' := by
    rw [← sub_eq_zero, ← map_sub]; exact aug0 _ h1
  have h5 : ‖f (z - z')‖ < 1 := (hU _ h1).trans_lt (by simpa using inv_p_lt_one)
  have h6 : ‖((ArtinSoluble.Iwasawa.aug c.O _ z : c.O) : Ql B.p)‖ < 1 := lt_of_le_of_ne (norm_coe_coefficient_le_one _) hz
  rw [e] at h6
  have h7 : f z = f (z - z') + ((f z' - (ArtinSoluble.Iwasawa.aug c.O _ z' : c.O)) + (ArtinSoluble.Iwasawa.aug c.O _ z' : c.O)) := by
    simp [map_sub]
  rw [h7]
  exact (um _ _).trans_lt (max_lt h5 ((um _ _).trans_lt (max_lt h3 h6)))

end ArtinGaloisProofs.AnchorFamilyExistence

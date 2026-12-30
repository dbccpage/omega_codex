import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.MeasureCoefficientBound
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.zm
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
set_option linter.unusedSectionVars false

section Lin
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [Algebra (NormalClosureIntegers K)[X] Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] (Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ) (α : Pole p (F.Idx N))

theorem spec (v : B) (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) :
    (Iwasawa.proj U (poleMeasure Z α v)).coeff q = Z (PoleMeasureCoefficients.ind U q.out α v) := by
  rw [← PoleMeasureCoefficients.poleMeasure_spec Z α v U q.out, QuotientGroup.out_eq']

def lin : B →+ Iwasawa Λ G where
  toFun := poleMeasure Z α
  map_zero' := Iwasawa.ext_coeff fun U q => by rw [spec, map_zero, map_zero, map_zero]; rfl
  map_add' v w := Iwasawa.ext_coeff fun U q => by
    rw [map_add (Iwasawa.proj U)]
    show _ = (Iwasawa.proj U (poleMeasure Z α v)).coeff q + (Iwasawa.proj U (poleMeasure Z α w)).coeff q
    rw [spec, spec, spec, map_add, map_add]

theorem poleMeasure_zero₂ : poleMeasure Z α (0 : B) = 0 := (lin Z α).map_zero

theorem poleMeasure_sub₂ (v w : B) : poleMeasure Z α (v - w) = poleMeasure Z α v - poleMeasure Z α w := (lin Z α).map_sub v w

theorem poleMeasure_smul₂ (a : (NormalClosureIntegers K)[X]) (v : B) :
    poleMeasure Z α (a • v) = algebraMap Λ (Iwasawa Λ G) (algebraMap (NormalClosureIntegers K)[X] Λ a) * poleMeasure Z α v :=
  Iwasawa.ext_coeff fun U q => by
    rw [spec, map_smul, map_smul, ← Algebra.smul_def, map_smul]
    show _ = algebraMap (NormalClosureIntegers K)[X] Λ a * (Iwasawa.proj U (poleMeasure Z α v)).coeff q
    rw [spec, Algebra.smul_def]

theorem poleMeasure_dvd {e : ℕ} {v : B} (h : (p : B) ^ e ∣ v) : (p : Iwasawa Λ G) ^ e ∣ poleMeasure Z α v := by
  obtain ⟨w, rfl⟩ := h
  have : (p : B) ^ e * w = ((p : (NormalClosureIntegers K)[X]) ^ e) • w := by rw [Algebra.smul_def, map_pow, map_natCast]
  rw [this, poleMeasure_smul₂, map_pow, map_natCast, map_pow, map_natCast]
  exact dvd_mul_right _ _
end Lin

section Hk
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B}

theorem hk_eq_zero_of_notMem_cpt {x : GL (Fin N) K} (hx : x ∉ Vec.cpt K N) : P.hk ρ 1 x = 0 := by
  rw [Par.hk, if_neg]
  rintro ⟨g, hg, h, hh, e⟩
  rw [mul_one] at e
  exact hx (Overconvergence.mem_cpt (o := P.o) (e ▸ mul_mem hg hh))

theorem pow_dvd_finsupp_sum_heckeFunction (hρ : P.IsSub ρ) : ∃ c : ℕ, ∀ (d : GL (Fin N) K →₀ (NormalClosureIntegers K)[X]) (e : ℕ),
    (∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ‖d.sum fun x Q => Q.aeval ω.w * P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
      (p : B) ^ e ∣ d.sum fun x Q => Q • P.hk ρ 1 x := by
  classical
  obtain ⟨c, hc⟩ := hρ.le
  refine ⟨c, fun d e k => ?_⟩
  let a (x : GL (Fin N) K) : (NormalClosureIntegers K)[X] := Polynomial.C (algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow P.k x.val.det))
  let s := d.support.filter fun x => idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  let d' : GL (Fin N) K →₀ (NormalClosureIntegers K)[X] := ∑ x ∈ s, Finsupp.single (idOrInverseTranspose P.o x) (a x * d x)
  have hk (x : GL (Fin N) K) : P.hk ρ 1 x = if idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N then a x • ρ (idOrInverseTranspose P.o x) else 0 := by
    rw [Par.hk]
    refine if_congr ⟨?_, fun h => ⟨idOrInverseTranspose P.o x, h, 1, one_mem _, by simp⟩⟩ ?_ rfl
    · rintro ⟨g, hg, h, hh, e⟩
      rw [e, mul_one]; exact mul_mem hg hh
    · rw [Algebra.smul_def]; rfl
  have sumd {M : Type} [AddCommGroup M] (f : GL (Fin N) K → (NormalClosureIntegers K)[X] → M) (f0 : ∀ x, f x 0 = 0)
      (fa : ∀ x P Q, f x (P + Q) = f x P + f x Q) : d'.sum f = ∑ x ∈ s, f (idOrInverseTranspose P.o x) (a x * d x) := by
    rw [← Finsupp.sum_finsetSum_index f0 fa]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (f0 _)
  have := hc d' e (fun x hx => ?_) fun f ω => ?_
  · rw [sumd (fun x Q => Q • ρ x) (fun x => zero_smul _ _) (fun x P Q => add_smul _ _ _)] at this
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_⟩
    rw [Finsupp.sum, ← hw, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by rw [hk]; split_ifs <;> simp [smul_smul, mul_comm]
  · obtain ⟨y, hy, hy'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy')]
    exact iwahori_le_monoid (Finset.mem_filter.1 hy).2
  · rw [sumd (fun x Q => Q.aeval ω.w * (f : _ → ℂ_[p]) (ω.mul x)) (fun x => by simp) (fun x P Q => by simp [add_mul])]
    refine le_trans (le_of_eq (congrArg norm ?_)) (k f ω)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Par.coef, Par.cut]
    split_ifs with h
    · rw [map_mul, Polynomial.aeval_C, ← Matrix.GeneralLinearGroup.val_det_apply]
      have n1 : ‖((Matrix.GeneralLinearGroup.det x : Kˣ) : K)‖ = 1 := (Overconvergence.mem_cpt h).2
      have e : algebraMap (NormalClosureIntegers K) ℂ_[p] (algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow P.k (Matrix.GeneralLinearGroup.det x : Kˣ).val)) = Vec.inc (cycPow P.k (Matrix.GeneralLinearGroup.det x : Kˣ).val) := rfl
      rw [e, ClassicalWeights.inc_cycPow n1, ClassicalWeights.algHom_const_eq_norm_zpow]
      ring
    · simp

theorem coef_close : ∃ c : ℕ, ∀ (e : ℕ) (x : GL (Fin N) K), ∀ u ∈ lev K N (e + c), ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
    ‖P.coef f ω (x * u) - P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  refine (Crit.smooth K P.s P.𝒱 Overconvergence.two_lt).imp fun c hc e x u hu f ω => ?_
  have o := Circ.ori_mem_lev P.o hu
  have i := iwahori_le_monoid (lev_le o)
  have iff : idOrInverseTranspose P.o (x * u) ∈ iwahoriSubgroup₈ K N ↔ idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N := by rw [map_mul, mul_mem_cancel_right (lev_le o)]
  unfold Par.coef Par.cut
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · rw [if_neg m, if_neg (mt iff.1 m)]; simp
  rw [if_pos m, if_pos (iff.2 m), map_mul (idOrInverseTranspose P.o)]
  rw [show ∀ a b c d : ℂ_[p], a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
  refine Circ.add_le (Circ.mul_le' ((Overconvergence.alg_cong (Overconvergence.mem_cpt m) hu _).2.trans (Circ.qle (by omega))) ((Crit.exists_iff.1 ⟨f, rfl⟩).1 _))
    (Circ.mul_le (Circ.norm_alg (Overconvergence.mem_cpt m) _).le ?_)
  have := Crit.pow_dvd_iff.1 ((hc e _ o (Crit.act _ _ (idOrInverseTranspose P.o x) f)).imp fun _ => sub_eq_of_eq_add') ω
  rwa [Crit.sub_apply, Crit.act_apply Overconvergence.two_lt i, Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m),
    AffinoidPoint.mul_mul _ (iwahori_le_monoid m) i] at this

theorem pow_dvd_heckeFunction_mul_sub₂ (hρ : P.IsSub ρ) :
    ∃ c : ℕ, ∀ (e : ℕ) (x : GL (Fin N) K), ∀ u ∈ lev K N (c + e), (p : B) ^ e ∣ P.hk ρ 1 (x * u) - P.hk ρ 1 x := by
  classical
  obtain ⟨c₁, h₁⟩ := pow_dvd_finsupp_sum_heckeFunction (P := P) hρ
  obtain ⟨c₂, h₂⟩ := coef_close (K := K) (P := P)
  refine ⟨c₁ + c₂, fun e x u hu => ?_⟩
  have hu' : u ∈ lev K N (e + c₁ + c₂) := by rwa [show e + c₁ + c₂ = c₁ + c₂ + e by omega]
  have := h₁ (Finsupp.single (x * u) 1 - Finsupp.single x 1) e fun f ω => ?_
  · rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)] at this
    simpa only [Finsupp.sum_single_index, zero_smul, one_smul] using this
  · rw [Finsupp.sum_sub_index (fun _ _ _ => by simp [sub_mul])]
    simpa [Finsupp.sum_single_index] using h₂ (e + c₁) x u hu' f ω
end Hk

end ThetaMeasures.MeasureCoefficientBound.zm

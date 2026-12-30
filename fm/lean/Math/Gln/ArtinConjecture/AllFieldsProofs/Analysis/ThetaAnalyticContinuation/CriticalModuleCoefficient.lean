import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.cval
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {θ : E.𝔸 Λ} {z : Kˣ} {ω : Λ}

set_option linter.unusedSectionVars false

theorem poleMeasure_add₂ (α : Pole p (F.Idx N)) (v w : B) : poleMeasure Z α (v + w) = poleMeasure Z α v + poleMeasure Z α w := by
  refine Iwasawa.ext_coeff fun U g => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [map_add]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ThetaMeasures.MeasureCoefficientBound.poleMeasure_spec]
  rw [← map_add]; congr 1; funext c β; simp only [Pi.add_apply]; split_ifs <;> simp

theorem poleMeasure_smul₂ (α : Pole p (F.Idx N)) (Q : (NormalClosureIntegers K)[X]) (v : B) : poleMeasure Z α (Q • v) = Q • poleMeasure Z α v := by
  refine Iwasawa.ext_coeff fun U g => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [Algebra.smul_def (A := Iwasawa Λ G), show algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) Q = algebraMap Λ (Iwasawa Λ G) (algebraMap (NormalClosureIntegers K)[X] Λ Q) from rfl,
    Iwasawa.coeff_proj_algebraMap_mul, ThetaMeasures.MeasureCoefficientBound.poleMeasure_spec, ThetaMeasures.MeasureCoefficientBound.poleMeasure_spec, ← Algebra.smul_def, ← map_smul]
  congr 1; funext c β; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem poleMeasure_zero₂ (α : Pole p (F.Idx N)) : poleMeasure Z α (0 : B) = 0 := by
  simpa using poleMeasure_smul₂ (Z := Z) α 0 (0 : B)

theorem poleMeasure_sum {ι' : Type} (α : Pole p (F.Idx N)) (s : Finset ι') (v : ι' → B) : poleMeasure Z α (∑ i ∈ s, v i) = ∑ i ∈ s, poleMeasure Z α (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poleMeasure_zero₂ (Z := Z) α
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, poleMeasure_add₂, ih]

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] in
theorem pow_dvd_sum_smul_heckeFunction (hρ : P.IsSub ρ) : ∃ c : ℕ, ∀ (d : GL (Fin N) K →₀ (NormalClosureIntegers K)[X]) (e : ℕ),
    (∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ‖d.sum fun x Q => Q.aeval ω.w * P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
    (p : B) ^ e ∣ ∑ x ∈ d.support, d x • P.hk ρ 1 x := by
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
    rw [← hw, Finset.sum_filter]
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

theorem isCoef_poleMeasure (hρ : P.IsSub ρ) : ∃ c : ℕ, ∀ α : Pole p (F.Idx N),
    P.IsCoef fun x => (p : Iwasawa Λ G) ^ c * poleMeasure Z α (P.hk ρ 1 x) := by
  obtain ⟨c, hc⟩ := pow_dvd_sum_smul_heckeFunction hρ
  refine ⟨c, fun α d e k => ?_⟩
  have eq : (d.sum fun x Q => Q • ((p : Iwasawa Λ G) ^ c * poleMeasure Z α (P.hk ρ 1 x))) =
      (p : Iwasawa Λ G) ^ c * poleMeasure Z α (∑ x ∈ d.support, d x • P.hk ρ 1 x) := by
    rw [poleMeasure_sum, Finset.mul_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ => by rw [poleMeasure_smul₂, mul_smul_comm]
  rw [eq]
  rcases le_or_gt e c with he | he
  · exact (pow_dvd_pow _ he).trans (dvd_mul_right _ _)
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + c := ⟨e - c, by omega⟩
  obtain ⟨w, hw⟩ := hc d e' k
  have hw' : ∑ x ∈ d.support, d x • P.hk ρ 1 x = ((p : (NormalClosureIntegers K)[X]) ^ e') • w := by
    rw [hw, Algebra.smul_def, map_pow, map_natCast]
  rw [hw', poleMeasure_smul₂, Algebra.smul_def, show algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) ((p : (NormalClosureIntegers K)[X]) ^ e') = (p : Iwasawa Λ G) ^ e' by
    rw [map_pow, map_natCast], pow_add, mul_comm ((p : Iwasawa Λ G) ^ e')]
  exact mul_dvd_mul_left _ (dvd_mul_right _ _)

end ThetaMeasures.MeasureCoefficientBound.cval

import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [CommRing Λ] [Algebra (NormalClosureIntegers K)[X] Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B]

open scoped Classical in
def ind (U : OpenSubgroup G) (g : G) (α : Pole p (F.Idx N)) : B →ₗ[(NormalClosureIntegers K)[X]] (G → Pole p (F.Idx N) → B) where
  toFun v := fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0
  map_add' v w := by funext c β; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a v := by funext c β; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

open scoped Classical in
theorem ind_congr {U : OpenSubgroup G} {g g' : G} (h : (g : G ⧸ U.toSubgroup) = g') (α : Pole p (F.Idx N)) (v : B) :
    ind (F := F) (K := K) U g α v = ind U g' α v := by
  funext c β
  refine if_congr (and_congr_left' ?_) rfl rfl
  exact (QuotientGroup.eq (s := U.toSubgroup)).symm.trans ((Eq.congr_left h).trans QuotientGroup.eq)

open scoped Classical in
theorem sum_ind {U V : OpenSubgroup G} [Fintype (G ⧸ U.toSubgroup)] (hUV : U ≤ V) (g : G) (α : Pole p (F.Idx N)) (v : B) :
    ∑ q ∈ Finset.univ.filter (fun q : G ⧸ U.toSubgroup => (q.out : G ⧸ V.toSubgroup) = g), ind (F := F) (K := K) U q.out α v
      = ind V g α v := by
  funext c β
  simp only [Finset.sum_apply, ind, LinearMap.coe_mk, AddHom.coe_mk]
  have key : ∀ q : G ⧸ U.toSubgroup, q.out⁻¹ * c ∈ U ↔ q = (c : G ⧸ U.toSubgroup) := fun q =>
    ((QuotientGroup.eq (s := U.toSubgroup)).symm).trans (by rw [QuotientGroup.out_eq'])
  have eV : g⁻¹ * c ∈ V ↔ (((c : G ⧸ U.toSubgroup).out : G) : G ⧸ V.toSubgroup) = g := by
    have h1 : ((c : G ⧸ U.toSubgroup).out)⁻¹ * c ∈ V := hUV ((key _).2 rfl)
    rw [(QuotientGroup.eq (s := V.toSubgroup)).2 h1, eq_comm]
    exact (QuotientGroup.eq (s := V.toSubgroup)).symm
  rw [Finset.sum_filter, Finset.sum_eq_single (c : G ⧸ U.toSubgroup) (fun q _ hq => by simp [key, hq]) (by simp)]
  simp only [key, true_and, eV]
  split_ifs <;> simp_all

variable [IsTopologicalGroup G] [CompactSpace G] [IsLocalRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
variable (Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ)

theorem poleMeasure_spec (α : Pole p (F.Idx N)) (v : B) (U : OpenSubgroup G) (g : G) :
    (Iwasawa.proj U (poleMeasure Z α v)).coeff (g : G ⧸ U.toSubgroup) = Z (ind U g α v) := by
  classical
  have (W : OpenSubgroup G) : Finite (G ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen
  let _ (W : OpenSubgroup G) : Fintype (G ⧸ W.toSubgroup) := Fintype.ofFinite _
  refine Classical.epsilon_spec (p := fun x : Iwasawa Λ G => ∀ (U : OpenSubgroup G) (g : G),
    (Iwasawa.proj U x).coeff (g : G ⧸ U.toSubgroup) = Z (ind U g α v)) ?_ U g
  refine ⟨Iwasawa.mk (fun W => ∑ q : G ⧸ W.toSubgroup, MonoidAlgebra.single q (Z (ind W q.out α v))) ?_, fun W x => ?_⟩
  · intro U V hUV
    rw [map_sum]
    calc _ = ∑ q : G ⧸ U.toSubgroup, MonoidAlgebra.single ((q.out : G) : G ⧸ V.toSubgroup) (Z (ind U q.out α v)) :=
          Finset.sum_congr rfl fun q _ => by
            have e := Iwasawa.transition_single Λ hUV q.out (Z (ind U q.out α v))
            rwa [QuotientGroup.out_eq' q] at e
      _ = _ := by
        rw [← Finset.sum_fiberwise Finset.univ (fun q : G ⧸ U.toSubgroup => ((q.out : G) : G ⧸ V.toSubgroup))]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have e : Z (ind V q'.out α v) = ∑ q ∈ Finset.univ.filter (fun q : G ⧸ U.toSubgroup => ((q.out : G) : G ⧸ V.toSubgroup) = q'),
            Z (ind U q.out α v) := by
          rw [← map_sum, ← sum_ind hUV q'.out α v, QuotientGroup.out_eq']
        rw [e]
        refine (Finset.sum_congr rfl fun q hq => ?_).trans (map_sum (MonoidAlgebra.singleAddHom q') _ _).symm
        rw [(Finset.mem_filter.1 hq).2]
        rfl
  · rw [Iwasawa.proj_mk]
    have e : Z (ind W (x : G ⧸ W.toSubgroup).out α v) = Z (ind W x α v) := by
      rw [ind_congr (QuotientGroup.out_eq' _)]
    rw [← e]
    simp [Finsupp.single_apply]

variable [HasQuad K] [Fact (7 ≤ p)] {P : Par N} {ρ : GL (Fin N) K → B}

theorem coef_poleMeasure (hρ : P.IsSub ρ) : ∃ c : ℕ, ∀ (U : OpenSubgroup G) (g : G) (α : Pole p (F.Idx N)),
    P.IsCoef fun x => (p : Λ) ^ c * (Iwasawa.proj U (poleMeasure Z α (P.hk ρ 1 x))).coeff (g : G ⧸ U.toSubgroup) := by
  classical
  obtain ⟨c, hc⟩ := hρ.le
  refine ⟨c, fun U g α d e k => ?_⟩
  simp only [poleMeasure_spec, Finsupp.sum]
  rw [show (∑ x ∈ d.support, d x • ((p : Λ) ^ c * Z (ind U g α (P.hk ρ 1 x)))) = (p : Λ) ^ c * ∑ x ∈ d.support, d x • Z (ind U g α (P.hk ρ 1 x)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]]
  rcases le_or_gt e c with he | he
  · exact (pow_dvd_pow _ he).trans (dvd_mul_right _ _)
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + c := ⟨e - c, by omega⟩
  rw [pow_add, mul_comm ((p : Λ) ^ e')]
  refine mul_dvd_mul_left _ ?_
  rw [show ∑ x ∈ d.support, d x • Z (ind U g α (P.hk ρ 1 x)) = (Z.comp (ind U g α)) (∑ x ∈ d.support, d x • P.hk ρ 1 x) by
    simp [map_sum]]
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
  have := hc d' e' (fun x hx => ?_) fun f ω => ?_
  · rw [sumd (fun x Q => Q • ρ x) (fun x => zero_smul _ _) (fun x P Q => add_smul _ _ _)] at this
    obtain ⟨w, hw⟩ := this
    have e1 : ∑ x ∈ d.support, d x • P.hk ρ 1 x = ((p : (NormalClosureIntegers K)[X]) ^ e') • w := by
      rw [Algebra.smul_def, map_pow, map_natCast, ← hw, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by rw [hk]; split_ifs <;> simp [smul_smul, mul_comm]
    rw [e1, map_smul, Algebra.smul_def, map_pow, map_natCast]
    exact dvd_mul_right _ _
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

end ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients

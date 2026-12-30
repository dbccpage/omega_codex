import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}


section PS
variable {R : Type} [CommRing R]

def swapPowerSeriesVariables : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun s := PowerSeries.mk fun n => PowerSeries.mk fun k => PowerSeries.coeff n (PowerSeries.coeff k s)
  map_one' := by
    ext n k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs <;> simp_all
  map_mul' s t := by
    ext n k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

theorem coeff_swapPowerSeriesVariables (s : PowerSeries (PowerSeries R)) (n : ℕ) :
    PowerSeries.coeff n (swapPowerSeriesVariables s) = PowerSeries.mk fun k => PowerSeries.coeff n (PowerSeries.coeff k s) := by
  simp [swapPowerSeriesVariables]
end PS

theorem eq_C_of_trunc {C : CompleteFieldOverPadicComplex p} (s : PowerSeries (PowerSeries C))
    (h : ∀ k : ℕ, ∃ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), (∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a) ∧
      ∀ n, q (PowerSeries.mk fun j => PowerSeries.coeff n (PowerSeries.coeff j s)) =
        algebraMap C A (PowerSeries.coeff n (PowerSeries.coeff 0 s))) :
    s = PowerSeries.C (PowerSeries.coeff 0 s) := by
  ext j n
  rcases j with _ | j
  · simp
  obtain ⟨A, q, hq, e⟩ := h (j + 1)
  have z : q (PowerSeries.mk (fun i => PowerSeries.coeff n (PowerSeries.coeff i s)) -
      PowerSeries.C (PowerSeries.coeff n (PowerSeries.coeff 0 s))) = 0 := by
    rw [map_sub, e, ← PowerSeries.algebraMap_eq, AlgHom.commutes, sub_self]
  have hd := (PowerSeries.X_pow_dvd_iff).1 ((hq _).1 z) (j + 1) (by omega)
  simpa [PowerSeries.coeff_C] using hd

section Forms
variable {G ι ι' A : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype ι']

theorem form_comp_apply (c : Form G ι A) (X : Matrix ι ι' A) (b : G × ι') :
    c.comp X b = ∑ l, c (b.1, l) * X l b.2 := by
  classical
  rw [MC.CohomologyPosition.Fn.comp_eq]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, add_mul, Finset.sum_add_distrib]
  | single a r =>
    simp only [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      smul_eq_mul, Prod.ext_iff]
    rcases a with ⟨g, l⟩
    by_cases hg : g = b.1
    · subst hg; simp
    · simp [hg]

theorem form_comp_one (c : Form G ι A) : c.comp (1 : Matrix ι ι A) = c := by
  classical
  ext b
  rw [form_comp_apply]
  simp [Matrix.one_apply]

theorem form_support_comp [DecidableEq G] (c : Form G ι A) (X : Matrix ι ι' A) {s : Finset (G × ι)} (h : c.support ⊆ s) :
    (c.comp X).support ⊆ s.image Prod.fst ×ˢ Finset.univ := by
  intro b hb
  rw [Finsupp.mem_support_iff, form_comp_apply] at hb
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have : (b.1, l) ∈ s := h (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl))
  exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨_, this, rfl⟩, Finset.mem_univ _⟩
end Forms

def finsuppLinearForm {G ι A V : Type} [CommRing A] [Zero V] (c : G × ι →₀ V) (φ : V → A) : (G → ι → A) →ₗ[A] A where
  toFun z := c.sum fun a x => φ x * z a.1 a.2
  map_add' z w := by simp only [Pi.add_apply, mul_add, Finsupp.sum_add]
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    unfold Finsupp.sum; rw [Finset.mul_sum]; simp only [mul_left_comm]

theorem exists_comb {K M σ : Type} [CommRing K] [AddCommGroup M] [Module K M] [Fintype σ] [DecidableEq σ]
    (Z : Submodule K M) (v : M →ₗ[K] σ → K) (ℓ : M →ₗ[K] K) (onto : Set.SurjOn v Z Set.univ)
    (ker : ∀ z ∈ Z, v z = 0 → ℓ z = 0) : ∃ a : σ → K, ∀ z ∈ Z, ℓ z = ∑ k, a k * v z k := by
  choose w hw using fun k => onto (Set.mem_univ (Pi.single k 1 : σ → K))
  refine ⟨fun k => ℓ (w k), fun z hz => ?_⟩
  have hm : z - ∑ k, v z k • w k ∈ Z := Z.sub_mem hz (Z.sum_mem fun k _ => Z.smul_mem _ (hw k).1)
  have h0 : v (z - ∑ k, v z k • w k) = 0 := by
    ext i; simp [map_sub, map_sum, map_smul, (hw _).2, Pi.single_apply]
  have := ker _ hm h0
  rw [map_sub, map_sum, sub_eq_zero] at this
  rw [this]; simp [map_smul, mul_comm]

theorem holOn_alg {G C A : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
    [NormOneClass A] {X : Set (Chars G C)} {f : Chars G C → C} (h : HolOn X f) : HolOn X fun χ => algebraMap C A (f χ) := by
  intro U hU aff ε ε0
  obtain ⟨a, ha⟩ := h U hU aff ε ε0
  refine ⟨a.mapRange (algebraMap C A) (map_zero _), fun χ m => ?_⟩
  have : Chars.poly (a.mapRange (algebraMap C A) (map_zero _)) χ = algebraMap C A (Chars.poly a χ) := by
    simp [Chars.poly, Finsupp.sum_mapRange_index, map_finsuppSum, Algebra.smul_def]
  rw [this, ← map_sub, norm_algebraMap']
  exact ha χ m

theorem tsum_alg {C A : Type} [NormedField C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormOneClass A]
    (a : ℕ → C) : ∑' k, algebraMap C A (a k) = algebraMap C A (∑' k, a k) := by
  by_cases hs : Summable a
  · exact (hs.hasSum.map (Algebra.linearMap C A) (continuous_algebraMap C A)).tsum_eq
  · rw [tsum_eq_zero_of_not_summable hs, map_zero]
    refine tsum_eq_zero_of_not_summable fun h => hs ?_
    have hi : Isometry (algebraMap C A) := AddMonoidHomClass.isometry_of_norm _ fun c => norm_algebraMap' A c
    have hc : CauchySeq fun s : Finset ℕ => ∑ k ∈ s, algebraMap C A (a k) := h.hasSum.cauchySeq
    refine summable_iff_cauchySeq_finset.2 ?_
    have e : (fun s : Finset ℕ => ∑ k ∈ s, algebraMap C A (a k)) = (algebraMap C A) ∘ fun s : Finset ℕ => ∑ k ∈ s, a k := by
      funext s; simp [map_sum]
    rw [e, CauchySeq, ← Filter.map_map] at hc
    exact hi.isUniformInducing.cauchy_map_iff.1 hc

theorem isPoint_alg {Λ C A : Type} [CommRing Λ] [IsLocalRing Λ] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
    [NormOneClass A] {ι : Λ →+* C} (h : IsPoint ι) : IsPoint ((algebraMap C A).comp ι) := by
  obtain ⟨M, ρ, r0, r1, b⟩ := h
  exact ⟨M, ρ, r0, r1, fun k a m => by simpa [norm_algebraMap'] using b k a m⟩

theorem regular_of_comp {G ι Λ A A' : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing A]
    [CommRing A'] {f : Λ →+* A} {r : MatRep G ι Λ} {ε : G → Λ} (π : A →+* A') [IsLocalHom π] (h : MC.Regular (π.comp f) r ε) :
    MC.Regular f r ε := by
  constructor
  · intro v hv i
    have := h.zero (π ∘ v) (fun g i => by
      have e : ((r g).map (π.comp f) *ᵥ (π ∘ v) - π ∘ v) i = π (((r g).map f *ᵥ v - v) i) := by
        simp [Matrix.mulVec, dotProduct, map_sum]
      rw [e]; exact mem_nonunits_iff.2 fun hu => mem_nonunits_iff.1 (hv g i) (isUnit_of_map_unit π _ hu)) i
    intro u; exact this (u.map π)
  · intro v hv i
    have := h.two (π ∘ v) (fun g i => by
      have e : ((π ∘ v) ᵥ* (r g).map (π.comp f) - (π.comp f) (ε g) • (π ∘ v)) i = π ((v ᵥ* (r g).map f - f (ε g) • v) i) := by
        simp [Matrix.vecMul, dotProduct, map_sum]
      rw [e]; exact mem_nonunits_iff.2 fun hu => mem_nonunits_iff.1 (hv g i) (isUnit_of_map_unit π _ hu)) i
    intro u; exact this (u.map π)

theorem jet_alg {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
    {A : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A]
    (γ : Companions₂.Path 𝒯 t C m) {f : Chars 𝒯.G C → C} (hf : HolOn (𝒯.hyp t C m) f) :
    γ.jet (fun χ => algebraMap C A (f χ)) = PowerSeries.map (algebraMap C A) (γ.jet f) := by
  apply Companions₂.Path.jet_eq
  filter_upwards [γ.hasSum_jet hf] with x hx
  have := hx.map (Algebra.linearMap C A) (continuous_algebraMap C A)
  simpa [PowerSeries.coeff_map, Function.comp_def, map_smul, Algebra.smul_def] using this

theorem val_alg {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedCommRing A] [NormedAlgebra C A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A]
    (E : Edge p G) {ι : Λ →+* C} (h : IsPoint ι) (x : E.𝔸 Λ) (χ : Chars G C) :
    E.val ((algebraMap C A).comp ι) x χ = algebraMap C A (E.val ι x χ) := by
  have ev : ∀ a, ev ((algebraMap C A).comp ι) a χ = algebraMap C A (ev ι a χ) := fun a =>
    (h.map_ev (Algebra.ofId C A) (continuous_algebraMap C A) a χ).symm
  simp only [Edge.val, Bdry.val, ev]
  split_ifs
  · rw [← tsum_alg]; congr 1; funext k; simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self, RingHom.id_apply]
  · simp

theorem per_smul_alg {K : PField p} {S : Type} [NormedCommRing S] [Algebra (Blk.Unr p) S] [Blk.Coef p S] (w : Blk.weil K) (a : S) :
    w.1 • algebraMap S (Blk.Per p S) a = algebraMap S _ a := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

theorem isPeriod_const {K : PField p} {ν S : Type} [Fintype ν] [DecidableEq ν] [NormedCommRing S] [Algebra (Blk.Unr p) S]
    [Blk.Coef p S] {ρ ρ' : Blk.ContinuousWeilRep K S ν} (X : Matrix ν ν S) (h : ∀ w, X * ρ w = ρ' w * X) :
    Blk.IsPeriod (X.map (algebraMap S (Blk.Per p S))) ρ ρ' := by
  intro w i k
  have e := congrFun (congrFun (h w) i) k
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.map_apply, per_smul_alg, Algebra.smul_def, ← map_mul, ← map_sum]
  congr 1
  rw [← e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exists_wRep_twist {K : PField p} {ν Λ S C' : Type} [Fintype ν] [DecidableEq ν] [CommRing Λ] [IsCNL Λ]
    [NormedField C'] [NormedCommRing S] [NormedAlgebra C' S] [Algebra (Blk.Unr p) S] [Blk.Coef p S]
    (V : MatRep K.fixingSubgroup ν Λ) (hV : V.Cont Λ) {e : Λ →+* S} (pt : IsPoint e) (δ : K.fixingSubgroup →ₜ* C'ˣ) :
    ∃ ρ : Blk.ContinuousWeilRep K S ν, ∀ w, ((δ (weilToGalois w) : C') • (V (weilToGalois w)).map e) = ρ w := by
  have hc : ∀ i k, Continuous fun g : K.fixingSubgroup => e (V g i k) := fun i k =>
    Metric.continuous_iff'.2 fun g ε pos => by
      obtain ⟨M, ρ, r0, r1, b⟩ := pt
      obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const
        ((mul_zero M).trans_lt pos)).exists
      filter_upwards [MC.CohomologyPosition.Fn.cont_pow (hV i k) n g] with y m
      have := (b n _ m).trans_lt lt
      rwa [map_sub, ← dist_eq_norm] at this
  refine ⟨⟨⟨⟨fun w => (δ (weilToGalois w) : C') • (V (weilToGalois w)).map e, ?_⟩, ?_⟩, ?_⟩, fun _ => rfl⟩
  · simp
  · intro a b; simp only [map_mul, Units.val_mul, Matrix.map_mul, smul_mul_smul_comm]
  · refine continuous_matrix fun i k => ?_
    exact (Units.continuous_val.comp (δ.continuous.comp (map_continuous weilToGalois))).smul ((hc i k).comp (map_continuous weilToGalois))

theorem cycle_mv {G ι R0 : Type} [CommRing R0] [Fintype ι] [DecidableEq ι] (c : Form G ι R0)
    (M0 : G → Matrix ι ι R0) (hc : ∀ v : ι → R0, c.val (fun g => M0 g *ᵥ v - v) = 0)
    (J2 : Matrix ι ι (PowerSeries R0)) (M1 : G → Matrix ι ι (PowerSeries R0))
    (hJ : ∀ g, J2 * M1 g = (M0 g).map PowerSeries.C * J2) (v : ι → PowerSeries R0) :
    ((c.map PowerSeries.C).comp J2).val (fun g => M1 g *ᵥ v - v) = 0 := by
  rw [MC.CohomologyPosition.Fn.val_comp]
  have e : ∀ g, J2 *ᵥ (M1 g *ᵥ v - v) = (M0 g).map PowerSeries.C *ᵥ (J2 *ᵥ v) - J2 *ᵥ v := fun g => by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec]
  simp only [e]
  generalize J2 *ᵥ v = w
  ext k
  have h2 : ∀ g i, PowerSeries.coeff k (((M0 g).map PowerSeries.C *ᵥ w - w) i) =
      (M0 g *ᵥ (fun i => PowerSeries.coeff k (w i)) - fun i => PowerSeries.coeff k (w i)) i := by
    intro g i; simp [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_C_mul]
  have := hc (fun i => PowerSeries.coeff k (w i))
  rw [MC.CohomologyPosition.Fn.val_map]
  simp only [Form.val, Finsupp.sum] at this
  simp only [Finsupp.sum, map_sum, PowerSeries.coeff_C_mul, h2, map_zero]
  exact this

def mv {G ι R0 : Type} [CommRing R0] [Fintype ι] [DecidableEq ι] (J : Matrix ι ι (PowerSeries R0))
    (c : Form G ι (PowerSeries R0)) : Form G ι (PowerSeries (PowerSeries R0)) :=
  (c.map PowerSeries.C).comp (J.map (PowerSeries.map PowerSeries.C))

theorem mv_const {G ι R0 : Type} [CommRing R0] [Fintype ι] [DecidableEq ι] {J : Matrix ι ι (PowerSeries R0)}
    (hJ : J.map PowerSeries.constantCoeff = 1) (c : Form G ι (PowerSeries R0)) :
    (mv J c).map PowerSeries.constantCoeff = c := by
  unfold mv
  rw [MC.CohomologyPosition.Fn.map_comp, MC.CohomologyPosition.Fn.map_map]
  have e1 : (c.map (PowerSeries.constantCoeff.comp PowerSeries.C)) = c := by
    ext a; simp [Form.map]
  have e2 : (J.map (PowerSeries.map PowerSeries.C)).map PowerSeries.constantCoeff = (1 : Matrix ι ι _) := by
    ext i k
    have := congrFun (congrFun hJ i) k
    simp only [Matrix.map_apply] at this ⊢
    rw [show PowerSeries.constantCoeff (PowerSeries.map PowerSeries.C (J i k)) = PowerSeries.C (PowerSeries.constantCoeff (J i k)) by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply], this]
    simp [Matrix.one_apply]
  rw [e1, e2, form_comp_one]

theorem holOn_const' {G C A : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup A] [NormedSpace C A]
    {X : Set (Chars G C)} (a : A) : HolOn X fun _ => a := by
  intro U _ _ ε ε0
  refine ⟨Finsupp.single 1 a, fun χ _ => ?_⟩
  simp [Chars.poly, Finsupp.sum_single_index, ε0.le]

theorem holOn_sum {G C A ι' : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup A] [NormedSpace C A]
    {X : Set (Chars G C)} (s : Finset ι') {f : ι' → Chars G C → A} (h : ∀ l, HolOn X (f l)) :
    HolOn X fun χ => ∑ l ∈ s, f l χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holOn_const' (X := X) (0 : A)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem jet_comb {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
    {A ι' : Type} [Fintype ι'] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A]
    (γ : Companions₂.Path 𝒯 t C m) {f : ι' → Chars 𝒯.G C → C} (hf : ∀ l, HolOn (𝒯.hyp t C m) (f l)) (b : ι' → A) :
    γ.jet (fun χ => ∑ l, algebraMap C A (f l χ) * b l) =
      ∑ l, PowerSeries.map (algebraMap C A) (γ.jet (f l)) * PowerSeries.C (b l) := by
  apply Companions₂.Path.jet_eq
  filter_upwards [Filter.eventually_all.2 fun l => γ.hasSum_jet (hf l)] with x hx
  have := hasSum_sum (s := Finset.univ) fun l _ =>
    ((hx l).map (Algebra.linearMap C A) (continuous_algebraMap C A)).mul_right (b l)
  simpa [PowerSeries.coeff_map, Function.comp_def, map_smul, Algebra.smul_def, map_sum, Finset.mul_sum,
    PowerSeries.coeff_mul_C, mul_assoc] using this

theorem finsuppLinearForm_eq_sum_basis {G ι V C A β : Type} [Field C] [CommRing A] [Algebra C A] [Fintype β] [Zero V]
    (b : Module.Basis β C A) (c : G × ι →₀ V) (φ : V → C) (w : G → ι → A) :
    finsuppLinearForm c (fun v => algebraMap C A (φ v)) w = ∑ k, finsuppLinearForm c φ (fun g i => b.repr (w g i) k) • b k := by
  simp only [finsuppLinearForm, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum]
  conv_lhs => enter [2, a]; rw [← b.sum_repr (w a.1 a.2), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, mul_left_comm, ← Algebra.smul_def, mul_comm]

def liftFormComp {G ι C A : Type} [Fintype ι] [CommRing C] [CommRing A] [Algebra C A] (h : Form G ι C) (Jq : Matrix ι ι A) :
    Form G ι A := (h.map (algebraMap C A)).comp Jq

theorem liftFormComp_apply {G ι C A : Type} [Fintype ι] [CommRing C] [CommRing A] [Algebra C A] (h : Form G ι C)
    (Jq : Matrix ι ι A) (b : G × ι) : liftFormComp h Jq b = ∑ l, algebraMap C A (h (b.1, l)) * Jq l b.2 := by
  classical
  rw [liftFormComp, form_comp_apply]; rfl

theorem liftFormComp_support {G ι C A : Type} [DecidableEq G] [Fintype ι] [CommRing C] [CommRing A] [Algebra C A] (h : Form G ι C)
    (Jq : Matrix ι ι A) {s : Finset (G × ι)} (hs : h.support ⊆ s) : (liftFormComp h Jq).support ⊆ s.image Prod.fst ×ˢ Finset.univ :=
  form_support_comp _ _ fun _ hb => hs (Finsupp.support_mapRange hb)

end ArtinAllFieldsProofs.PowerSeriesAlongArc

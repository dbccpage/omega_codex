import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSumRiemannSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open Vec.CoefficientExtension₂
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
set_option linter.unusedSectionVars false

open IsLocalRing
open ArtinSoluble.L.Fam.LaurentCoefficients (cf)
open scoped ArtinAllFields.EF.Op.Weak

section Main
variable (hρ : P.IsSub ρ) (approx : ∀ e : ℕ, ∃ g : GL (Fin N) K → B, IsCc g ∧ ∀ x, (p : B) ^ e ∣ P.hk ρ 1 x - g x)
include hρ approx

theorem tendsto_x : Tendsto (fun α => mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α)
    cofinite (𝓝 0) := by
  refine ArtinAllFields.EF.Op.Weak.tendsto_iff.2 fun e j => ?_
  obtain ⟨g, hg, hd⟩ := approx e
  have hfin : ∀ᶠ β in cofinite, ∀ v ∈ (IsCc.isSch_univ_of_isCc hg).finite.toFinset,
      EF.Op.meas F P.s S Λ β (g ⁻¹' {v}) ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) e j :=
    (Filter.eventually_all_finset _).2 fun v _ => meas_small F S P.s e j _
  filter_upwards [hfin] with α hα
  rw [zero_sub, neg_mem_iff]
  have h1 := ArtinAllFields.EF.Op.Weak.mem_nbd_of_mem_ideal_pow (j := j) (mu_approx (S := S) (Z := Z) hρ α hg hd)
  have h2 : ∑ v ∈ (IsCc.isSch_univ_of_isCc hg).finite.toFinset, EF.Op.meas F P.s S Λ α (g ⁻¹' {v}) * algebraMap _ (E.𝔸 Λ) (poleMeasure Z α v)
      ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) e j := Submodule.sum_mem _ fun v hv => by
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hα v hv)
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

theorem key {θ : E.𝔸 Λ} (h : HasBdry F P ρ S Z θ) {y : E.𝔸 Λ}
    (hy : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α) y)
    (i : ArtinSoluble.L.Fam.LaurentCoefficients.Idx G) (k : ℕ) : cf Λ E i θ - cf Λ E i y ∈ maximalIdeal Λ ^ k := by
  classical
  obtain ⟨N₁, hN₁⟩ := (ArtinSoluble.L.Fam.LaurentCoefficients.eventually_cf_mem_maximalIdeal_pow Λ E i k).exists
  obtain ⟨g, hg, hd⟩ := approx (max k N₁)
  have pK : (p : Λ) ^ (max k N₁) ∈ maximalIdeal Λ ^ k :=
    Ideal.pow_le_pow_right (le_max_left _ _) (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p Λ) _)
  have dvdK : ∀ z : Λ, (p : Λ) ^ (max k N₁) ∣ z → z ∈ maximalIdeal Λ ^ k := fun z ⟨c, hc⟩ =>
    hc ▸ Ideal.mul_mem_right _ _ pK
  have inK : ∀ z ∈ E.𝕀 Λ ^ (max k N₁), cf Λ E i z ∈ maximalIdeal Λ ^ k := fun z hz =>
    hN₁ z (Ideal.pow_le_pow_right (le_max_right _ _) hz)
  set Vs := (IsCc.isSch_univ_of_isCc hg).finite.toFinset with hVs
  obtain ⟨e, j, hej⟩ := laurentCoeff_mem_maximalIdeal_pow_near_zero E Λ i k
  have ht := ArtinAllFields.EF.Op.Weak.tendsto_iff.1 hy.hasSum e j
  have hz : ∀ᶠ β in cofinite, ∀ v ∈ Vs, ∀ c : G, (p : Z2 p) ^ (max k N₁) ∣
      cf (Z2 p) E i ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) β (g ⁻¹' {v})) :=
    (Filter.eventually_all_finset _).2 fun v _ => tail_small F S P.s i _ _
  obtain ⟨s, hs1, hs2⟩ := (ht.and (eventually_ge_atTop (Filter.eventually_cofinite.1 hz).toFinset)).exists
  choose U₀ hU₀ using fun αv : Pole p (F.Idx N) × B =>
    Z_single (Z := Z) i (EF.Op.meas F P.s S (Z2 p) αv.1 (g ⁻¹' {αv.2})) αv.1 αv.2 (max k N₁)
  obtain ⟨U, hU⟩ := ((Filter.eventually_all_finset (s ×ˢ Vs)).2 fun αv _ =>
    (cf_measure_riemannSum_mem_maximalIdeal_pow (Λ := Λ) i (EF.Op.meas F P.s S (Z2 p) αv.1 (g ⁻¹' {αv.2})) k).and (eventually_le_atBot (U₀ αv))).exists
  have := finite_quot U
  let _ : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let a : G → Pole p (F.Idx N) → B → Z2 p := fun c β v =>
    cf (Z2 p) E i ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) β (g ⁻¹' {v}))
  let t' : G → Pole p (F.Idx N) → B := fun c β => ∑ v ∈ Vs, integersToAlgebraHom K B (a c β v) * v
  let δ : Pole p (F.Idx N) → B → G → Pole p (F.Idx N) → B := fun α v c β => if β = α then integersToAlgebraHom K B (a c α v) * v else 0
  let A : Pole p (F.Idx N) → B → Λ := fun α v => ∑ q : G ⧸ U.toSubgroup,
    algebraMap (Z2 p) Λ (cf (Z2 p) E i (algebraMap _ _ (Iwasawa.of (Z2 p) q.out) * EF.Op.meas F P.s S (Z2 p) α (g ⁻¹' {v}))) *
      Z (PoleMeasureCoefficients.ind (F := F) (K := K) U q.out α v)
  let mk := Ideal.Quotient.mk (maximalIdeal Λ ^ k)
  have step1 := h (cf Λ E i) (cf (Z2 p) E i) (isCts_laurentCoeff E Λ i) (isCts_laurentCoeff E (Z2 p) i)
    (fun x => ArtinSoluble.L.Fam.LaurentCoefficients.laurentCoeff_specialisation E i (algebraMap (Z2 p) Λ) x)
  have step2 : mk (cf Λ E i θ) = mk (Z t') := by
    rw [step1]
    refine Ideal.Quotient.eq.2 (dvdK _ ?_)
    rw [← map_sub]
    exact Z_dvd Z fun c β => t_approx hρ approx (cf (Z2 p) E i) c β hg hd
  have step3 : mk (Z t') = ∑ α ∈ s, ∑ v ∈ Vs, mk (Z (δ α v)) := by
    simp only [← map_sum]
    refine Ideal.Quotient.eq.2 (dvdK _ ?_)
    rw [← map_sub]
    refine Z_dvd Z fun c β => ?_
    have e1 : (∑ α ∈ s, ∑ v ∈ Vs, δ α v) c β = if β ∈ s then t' c β else 0 := by
      rw [Finset.sum_apply, Finset.sum_apply]
      simp only [Finset.sum_apply]
      rw [← Finset.sum_ite_eq s β (fun α => t' c α)]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hβ : β = α
      · simp only [δ, t', hβ, if_true]
      · simp only [δ, hβ, if_false, Finset.sum_const_zero]
    rw [Pi.sub_apply, Pi.sub_apply, e1]
    by_cases hβ : β ∈ s
    · rw [if_pos hβ, sub_self]; exact dvd_zero _
    · rw [if_neg hβ, sub_zero]
      have hβ2 : β ∉ (Filter.eventually_cofinite.1 hz).toFinset := fun m => hβ (hs2 m)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hβ2
      refine Finset.dvd_sum fun v hv => ?_
      obtain ⟨b, hb⟩ := hβ2 v hv c
      exact ⟨integersToAlgebraHom K B b * v, by simp only [a]; rw [hb, map_mul, map_pow, map_natCast, mul_assoc]⟩
  have step4 : ∀ α ∈ s, ∀ v ∈ Vs, mk (Z (δ α v)) = mk (A α v) := fun α hα v hv => by
    have hm : (α, v) ∈ s ×ˢ Vs := Finset.mem_product.2 ⟨hα, hv⟩
    exact Ideal.Quotient.eq.2 (dvdK _ (hU₀ (α, v) U (hU (α, v) hm).2))
  have step5 : ∀ α ∈ s, ∀ v ∈ Vs, mk (A α v) =
      mk (cf Λ E i (algebraMap _ _ (poleMeasure Z α v) * E.spec (algebraMap (Z2 p) Λ) (EF.Op.meas F P.s S (Z2 p) α (g ⁻¹' {v})))) :=
    fun α hα v hv => by
    have hm : (α, v) ∈ s ×ˢ Vs := Finset.mem_product.2 ⟨hα, hv⟩
    have := (hU (α, v) hm).1 (poleMeasure Z α v)
    refine (Ideal.Quotient.eq.2 ?_).symm
    convert this using 2
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_proj_poleMeasure, mul_comm]
  have step6 : ∀ α, ∑ v ∈ Vs, mk (cf Λ E i (algebraMap _ _ (poleMeasure Z α v) *
      E.spec (algebraMap (Z2 p) Λ) (EF.Op.meas F P.s S (Z2 p) α (g ⁻¹' {v})))) =
      mk (cf Λ E i (mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α)) := fun α => by
    rw [← map_sum]
    refine (Ideal.Quotient.eq.2 ?_).symm
    have := inK _ (mu_approx (S := S) (Z := Z) hρ α hg hd)
    rw [map_sub, map_sum] at this
    have e : ∑ v ∈ Vs, cf Λ E i (algebraMap _ _ (poleMeasure Z α v) *
        E.spec (algebraMap (Z2 p) Λ) (EF.Op.meas F P.s S (Z2 p) α (g ⁻¹' {v}))) =
        ∑ v ∈ Vs, cf Λ E i (EF.Op.meas F P.s S Λ α (g ⁻¹' {v}) * algebraMap _ (E.𝔸 Λ) (poleMeasure Z α v)) :=
      Finset.sum_congr rfl fun v _ => by rw [spec_meas, mul_comm]
    rw [e]
    exact this
  have step7 : ∑ α ∈ s, mk (cf Λ E i (mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α)) =
      mk (cf Λ E i y) := by
    rw [← map_sum]
    refine (Ideal.Quotient.eq.2 ?_).symm
    have := hej _ hs1
    rwa [map_sub, map_sum] at this
  refine Ideal.Quotient.eq.1 ?_
  rw [step2, step3, ← step7]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← step6 α]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [step4 α hα v hv, step5 α hα v hv]

theorem weakSum_mu_poleMeasure_of_hasBdry {θ : E.𝔸 Λ} (h : HasBdry F P ρ S Z θ) :
    HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α) θ := by
  have hx := ArtinAllFields.EF.Op.HasAdicSumModPowers.of_tendsto (tendsto_x (S := S) (Z := Z) hρ approx)
  have e : θ = ∑' α, mu F P.s S Λ (fun x => algebraMap _ (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x))) α :=
    ArtinSoluble.L.Fam.LaurentCoefficients.ext_of_laurentCoeff E fun i => ArtinSoluble.L.Fam.LaurentCoefficients.eq_of_pow fun k => key hρ approx h hx i k
  rw [e]
  exact hx

end Main

end ThetaMeasures.MeasureCoefficientBound.WeakSum

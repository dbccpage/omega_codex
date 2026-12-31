import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre.Hensel
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SmallDiscValues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre
open Filter Topology Polynomial MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.W

variable {n p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]}

variable (io) in
structure IsBranchRing (Γ : Subring (Fn n)) : Prop where
  convergent : Γ ≤ GermsWithSeriesIn io (Cv n p)
  exists_eq : ∀ c, ∃ F ∈ Γ, F 0 = c
  eventually_zero : ∀ F ∈ Γ, F 0 = 0 → F =ᶠ[𝓝 0] 0
  congr : ∀ {F G}, F ∈ Γ → F =ᶠ[𝓝 0] G → G ∈ Γ
  closed : ∀ F, AnalyticAt ℂ F 0 → Γ.subtype.IsIntegralElem F → F ∈ Γ

theorem exists_algebraicClosure {P O : Type} [CommRing P] [IsDomain P] [CommRing O] [IsDomain O]
    (f : P →+* O) : ∃ Λ : Subring O, (∀ x, ∀ Q ≠ (0 : P[X]), Q.eval₂ f x = 0 → x ∈ Λ) ∧
      (∀ r, f r ∈ Λ) ∧ (∀ x, Λ.subtype.IsIntegralElem x → x ∈ Λ) ∧ ∀ x ∈ Λ, x ≠ 0 → ∃ r ≠ 0, x ∣ f r := by
  let _ := f.toAlgebra
  exact ⟨(Subalgebra.algebraicClosure P O).toSubring, fun x Q h0 h => ⟨Q, h0, h⟩,
    fun r => isAlgebraic_algebraMap (A := O) r,
    fun x h => IsIntegral.trans_isAlgebraic P (S := Subalgebra.algebraicClosure P O) (a := x) h,
    fun x h h0 => IsAlgebraic.exists_nonzero_dvd (R := P) h (mem_nonZeroDivisors_of_ne_zero h0)⟩

theorem exists_simple_root {P : Type} [CommRing P] [IsDomain P] [CharZero P] {e : P →+* ℂ}
    (he : Function.Injective e) {c : ℂ} (Q : P[X]) (h0 : Q ≠ 0) (h : Q.eval₂ e c = 0) :
    ∃ Q : P[X], Q.eval₂ e c = 0 ∧ Q.derivative.eval₂ e c ≠ 0 := by
  induction hk : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ k ih =>
    by_cases h' : Q.derivative.eval₂ e c = 0
    · have := (natDegree_pos_of_eval₂_root h0 e h fun x => (map_eq_zero_iff e he).1).ne'
      exact ih _ (hk ▸ natDegree_derivative_lt this) _ (by simpa using this) h' rfl
    · exact ⟨Q, h, h'⟩

theorem exists_isBranchRing_of_basis {B : Type} (t : B → GermsWithSeriesIn io (Cv n p))
    (ht : IsTranscendenceBasis ℤ fun b => (t b).1 0) : ∃ Γ, IsBranchRing io Γ ∧ ∀ b, (t b).1 ∈ Γ := by
  have : IsDomain (PS n p) := NoZeroDivisors.to_isDomain _
  let θ : MvPolynomial B ℤ →+* GermsWithSeriesIn io (Cv n p) := MvPolynomial.eval₂Hom (Int.castRingHom _) t
  have hθ : (valueAt _ 0).comp θ = (MvPolynomial.aeval fun b => (t b).1 0).toRingHom :=
    MvPolynomial.ringHom_ext (by simp) (by simp [θ, valueAt])
  have inj : Function.Injective ((valueAt _ 0).comp θ) := hθ ▸ ht.1
  obtain ⟨Λ, root, base, closed, dvd⟩ :=
    exists_algebraicClosure (((Cv n p).subtype.comp (W.GermTaylorHom io _)).comp θ)
  have lift (c : ℂ) : ∃ F ∈ GermsWithSeriesIn io Λ, F 0 = c ∧ F ∈ GermsWithSeriesIn io (Cv n p) := by
    obtain ⟨Q, h0, h⟩ := ht.isAlgebraic.1 c
    obtain ⟨Q, rfl⟩ := map_surjective ht.1.aevalEquiv.toRingHom ht.1.aevalEquiv.surjective Q
    rw [aeval_def, eval₂_map] at h
    obtain ⟨Q, h, h'⟩ := exists_simple_root (c := c) inj Q (by rintro rfl; simp at h0)
      (by rw [hθ]; exact h)
    obtain ⟨F, hF, F0, e⟩ := exists_root (c := c) (Q.map θ) (by rwa [eval₂_map])
      (by rwa [derivative_map, eval₂_map])
    rw [eval₂_map, eval₂_map] at e
    exact ⟨F, ⟨hF.1, root _ Q (by rintro rfl; simp at h') e⟩, F0, hF⟩
  have zero (F) (hF : F ∈ GermsWithSeriesIn io Λ) (F0 : F 0 = 0) : F =ᶠ[𝓝 0] 0 := by
    refine eventually_zero_of_series (io := io) hF.1 (by_contra fun h => ?_)
    obtain ⟨r, r0, (hr : _ ∣ W.T io (θ r).1)⟩ := dvd _ hF.2 h
    have := _root_.map_dvd MvPowerSeries.constantCoeff hr
    simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, T_zero, F0, map_zero,
      zero_dvd_iff, _root_.map_eq_zero] at this
    exact r0 ((map_eq_zero_iff _ inj).1 this)
  refine ⟨GermsWithSeriesIn io Λ, ⟨fun F hF => ?_, fun c => (lift c).imp fun _ h => ⟨h.1, h.2.1⟩, zero, of_congr, ?_⟩,
    fun b => ⟨(t b).2.1, ?_⟩⟩
  · obtain ⟨G, hG, G0, h⟩ := lift (F 0)
    exact of_congr h ((zero _ (sub_mem hG hF) (sub_eq_zero.2 G0)).mono fun _ h => sub_eq_zero.1 h)
  · rintro F aF ⟨Q, hQ, h⟩
    exact ⟨aF, closed _ ⟨_, hQ.map (W.GermTaylorHom io Λ), by rw [series_eval₂ Q aF, h, series_zero]⟩⟩
  · have : W.T io (θ (.X b)).1 ∈ Λ := base (.X b)
    simpa [θ] using this

theorem coordinate_mem (i : Fin n) : (fun ξ : Fin n → ℂ => ξ i) ∈ GermsWithSeriesIn io (Cv n p) :=
  ⟨analyticAt_pi_iff.1 analyticAt_id i, by rw [T_X]; exact mem_convergentSeries_of_polynomialGrowth (hasPolynomialGrowthCoeff_X i)⟩

variable (io) in
theorem exists_isBranchRing (y : Fin n → ℂ) : ∃ (Γ : Subring (Fn n)) (I : Set ℂ), IsBranchRing io Γ ∧
    (∀ c ∈ I, ∃ i, y i = c ∧ (fun ξ => y i + ξ i) ∈ Γ) ∧ ∀ i, IsAlgebraic (Algebra.adjoin ℤ I) (y i) := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℤ ℂ).exists_isBasis (Set.range y) (by simp)
  obtain ⟨indep, sub, alg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  obtain ⟨B, hIB, hB⟩ := exists_isTranscendenceBasis_superset indep
  have (c : ℂ) : ∃ F : GermsWithSeriesIn io (Cv n p), F.1 0 = c ∧ (c ∈ I → ∃ i, y i = c ∧ F.1 = fun ξ => y i + ξ i) := by
    by_cases h : c ∈ I
    · obtain ⟨i, rfl⟩ := sub h
      exact ⟨⟨_, add_mem (const_mem_convergentGerms (y i)) (coordinate_mem i)⟩, add_zero _, fun _ => ⟨i, rfl, rfl⟩⟩
    · exact ⟨⟨_, const_mem_convergentGerms c⟩, rfl, fun k => (h k).elim⟩
  choose t t0 ht using this
  obtain ⟨Γ, hΓ, mem⟩ := exists_isBranchRing_of_basis (fun b : B => t b) (by simpa only [t0] using hB)
  refine ⟨Γ, I, hΓ, fun c h => ?_, fun i => alg _ ⟨i, rfl⟩⟩
  obtain ⟨i, hi, e⟩ := ht c h
  exact ⟨i, hi, e ▸ mem ⟨c, hIB h⟩⟩

namespace IsBranchRing
variable {Γ : Subring (Fn n)} (h : IsBranchRing io Γ) {F G : Fn n}
include h

theorem eventuallyEq (hF : F ∈ Γ) (hG : G ∈ Γ) (e : F 0 = G 0) : F =ᶠ[𝓝 0] G :=
  (h.eventually_zero _ (sub_mem hF hG) (sub_eq_zero.2 e)).mono fun _ h => sub_eq_zero.1 h

theorem inv_mem (hF : F ∈ Γ) (h0 : F 0 ≠ 0) : F⁻¹ ∈ Γ := by
  obtain ⟨G, hG, G0⟩ := h.exists_eq (F 0)⁻¹
  exact h.congr hG ((h.eventuallyEq (mul_mem hG hF) (one_mem _) (by simp [G0, h0])).mono
    fun ξ e => eq_inv_of_mul_eq_one_left (a := G ξ) (b := F ξ) e)

theorem mem_of_monic {R : Type} [CommRing R] (θ : R →+* Fn n) (hθ : ∀ r, θ r ∈ Γ) {Q : R[X]}
    (hQ : Q.Monic) (aF : AnalyticAt ℂ F 0)
    (e : ∀ ξ, Q.eval₂ ((Pi.evalRingHom _ ξ).comp θ) (F ξ) = 0) : F ∈ Γ :=
  h.closed F aF ⟨_, hQ.map (θ.codRestrict Γ hθ), funext fun ξ => by
    rw [eval₂_apply, eval₂_map]; exact e ξ⟩

theorem const_mem {c : ℂ} (hc : IsIntegral ℚ c) : (fun _ => c) ∈ Γ := by
  obtain ⟨Q, hQ, e⟩ := hc
  refine h.mem_of_monic (algebraMap ℚ (Fn n)) (fun q => ?_) hQ analyticAt_const fun _ => e
  refine mem_eq (mul_mem (intCast_mem Γ q.num) (h.inv_mem (natCast_mem Γ q.den) (by simp))) ?_
  ext
  simp [Rat.cast_def, div_eq_mul_inv]

end IsBranchRing

def Takes {R : Subring ℂ} (ψ : R →+* ℂ) (c c' : ℂ) : Prop := ∃ h : c ∈ R, ψ ⟨c, h⟩ = c'

theorem Takes.unique {R : Subring ℂ} {ψ : R →+* ℂ} {c a b : ℂ} (h : Takes ψ c a) (k : Takes ψ c b) :
    a = b := h.snd.symm.trans k.snd

theorem exists_takes {B : Type} [CommRing B] (e χ : B →+* ℂ) (h : ∀ b, e b = 0 → χ b = 0) :
    ∃ (R : Subring ℂ) (ψ : R →+* ℂ), ∀ b, Takes ψ (e b) (χ b) :=
  ⟨e.range, e.rangeRestrict.liftOfSurjective e.rangeRestrict_surjective
    ⟨χ, fun b k => h b (congrArg Subtype.val (RingHom.mem_ker.1 k))⟩,
    fun b => ⟨⟨b, rfl⟩, e.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ b⟩⟩

theorem IsBranchRing.eventually_takes {Γ : Subring (Fn n)} (h : IsBranchRing io Γ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {E : Set (Fn n)} (hE : E.Finite) (hΓ : E ⊆ Γ) :
    ∀ᶠ ξ in 𝓝 0, ∃ (R : Subring ℂ) (ψ : R →+* ℂ), ∀ F ∈ Algebra.adjoin K E, Takes ψ (F 0) (F ξ) := by
  let B := (Algebra.adjoin K E).toSubring
  have : IsNoetherianRing B := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨E, hE, rfl⟩)
  have le : B ≤ Γ := fun F hF => Algebra.adjoin_induction (p := fun F _ => F ∈ Γ) hΓ
    (fun c : K => h.const_mem ((IsIntegral.of_finite ℚ c).map K.val)) (fun _ _ _ _ => add_mem)
    (fun _ _ _ _ => mul_mem) hF
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (valueAt B 0))
  filter_upwards [s.eventually_all.2 fun F hF =>
    h.eventually_zero F.1 (le F.2) (hs.le (Submodule.subset_span hF))] with ξ hξ
  have : RingHom.ker (valueAt B 0) ≤ RingHom.ker (valueAt B ξ) := hs.ge.trans (Submodule.span_le.2 hξ)
  obtain ⟨R, ψ, k⟩ := exists_takes (valueAt B 0) (valueAt B ξ) fun _ e => this e
  exact ⟨R, ψ, fun F hF => k ⟨F, hF⟩⟩

theorem IsBranchRing.exists_takes_sum {ι : ℂ ≃+* ℂ_[p]} {Γ : Subring (Fn n)}
    (h : IsBranchRing ι.toRingHom Γ) (q : ℂ) {ξ : Fin n → ℂ_[p]} (hξ : ‖ξ‖ < 1) :
    ∃ (R : Subring ℂ) (ψ : R →+* ℂ), ∀ F ∈ Γ, F ∘ (q • ·) ∈ BB ι.toRingHom n →
      Takes ψ (F 0) (ι.symm (S.ev ξ (W.T ι.toRingHom (F ∘ (q • ·))))) := by
  let s : Fn n →+* Fn n := RingHom.pi fun ξ => Pi.evalRingHom (fun _ => ℂ) (q • ξ)
  let B := Γ ⊓ (BB ι.toRingHom n).comap s
  let t := (W.GermTaylorHom ι.toRingHom _).comp (s.restrict B (BB ι.toRingHom n) fun _ h => h.2)
  let χ : (S.BoundedPowerSeries ℂ_[p] n).toSubring →+* ℂ := ι.symm.toRingHom.comp (S.evB (F := ℂ_[p]) hξ).toRingHom
  obtain ⟨R, ψ, k⟩ := exists_takes (valueAt B 0) (χ.comp t) fun F e => by
    have : t F = 0 := Subtype.ext ((T_congr _ ((h.eventually_zero _ F.2.1 e).comp_tendsto
      (tend (analyticAt_const_smul_id q 0) (smul_zero q)))).trans series_zero)
    rw [RingHom.comp_apply, this, map_zero]
  exact ⟨R, ψ, fun F hF hB => k ⟨F, hF, hB⟩⟩

theorem exists_forall_algebraic {I : Set ℂ} {c : ℂ} (h : IsAlgebraic (Algebra.adjoin ℤ I) c) :
    ∃ d : ℂ, ∀ (R : Subring ℂ) (ψ : R →+* ℂ) c', d ∈ R → (∀ t ∈ I, ∃ t' ∈ Qb, Takes ψ t t') →
      Takes ψ c c' → c' ∈ Qb := by
  obtain ⟨Q, Q0, hQ⟩ := h
  refine ⟨(Q.leadingCoeff : ℂ)⁻¹, ?_⟩
  rintro R ψ _ hd hI ⟨hc, rfl⟩
  have le : Algebra.adjoin ℤ I ≤ subalgebraOfSubring ((Qb.toSubfield.toSubring.comap ψ).map R.subtype) :=
    Algebra.adjoin_le fun t ht => by
      obtain ⟨_, k, m, rfl⟩ := hI t ht
      exact ⟨⟨t, m⟩, k, rfl⟩
  have mem (a : Algebra.adjoin ℤ I) : ∃ h : a.1 ∈ R, ψ ⟨_, h⟩ ∈ Qb := by
    obtain ⟨r, k, e⟩ := le a.2
    exact e ▸ ⟨r.2, k⟩
  let j := (algebraMap (Algebra.adjoin ℤ I) ℂ).codRestrict R fun a => (mem a).fst
  let f := (ψ.comp j).codRestrict Qb fun a => (mem a).snd
  have unit : IsUnit (j Q.leadingCoeff) := IsUnit.of_mul_eq_one ⟨_, hd⟩
    (Subtype.ext (mul_inv_cancel₀ (a := (Q.leadingCoeff : ℂ)) (by simpa using Q0)))
  have root : Q.eval₂ j ⟨c, hc⟩ = 0 := Subtype.ext ((hom_eval₂ Q j R.subtype _).trans hQ)
  have : IsAlgebraic Qb (ψ ⟨c, hc⟩) := by
    refine ⟨Q.map f, fun e => (unit.map ψ).ne_zero ?_, ?_⟩
    · exact congrArg Subtype.val ((coeff_map f _).symm.trans (congrArg (coeff · Q.natDegree) e))
    · rw [aeval_def, eval₂_map]
      exact (hom_eval₂ Q j ψ _).symm.trans (by rw [root, map_zero])
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans (A := Qb) _ this.isIntegral)

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre

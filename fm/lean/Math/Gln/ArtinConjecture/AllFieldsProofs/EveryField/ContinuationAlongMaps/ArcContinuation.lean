import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ValueAlgebraMaps
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.PowerSeriesTruncation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarCancellation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarRules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF ArtinAllFields.EF.Companions₂ Filter Topology PowerSeries
open An (HolOn IsPt)
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
  [Algebra (Z2 p) Λ] {j : CompletedUnramifiedIntegers p K →+* Λ} {M : Loc.Model 𝔈 K} {w : Fin N → ℤ} {ω a : Λ} {θ : 𝒯.E.𝔸 Λ} {b : ℤ}

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem hyp_of_far : ∀ᶠ y in Torus.far 𝔈 𝒯 t C m, y.2 ∈ 𝒯.hyp t C m := by
  unfold Torus.far
  exact mem_inf_of_right (mem_principal.2 fun y hy => hy.2.1)

theorem arc_aux [IsDomain Λ] (h : Continues t j M w ω (a • θ) b) (hb : ∀ σ ∈ cmType K t, b ≤ m σ)
    {ι : Λ →+* C⟦X⟧} (ne : ι a ≠ 0) (anti : StrictAnti w) (hi : High t m w)
    (trunc : ∀ n : ℕ, ∃ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C.C] A.A), Function.Surjective q ∧ ∀ y, q y = 0 ↔ X ^ (n + 1) ∣ y)
    (wpt : ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C.C] A.A), IsCoefficientCompatiblePoint j (q.toRingHom.comp ι))
    (uniq : ∀ (A : FiniteBanachAlgebra C) (ι' : Λ →+* A.A) (f f' : Chars 𝒯.G C.C → A.A), IsPt p ι' →
      Ext t m M w ω (a • θ) ι' 1 f → Ext t m M w ω (a • θ) ι' 1 f' → ∀ χ ∈ 𝒯.hyp t C m, f χ = f' χ) :
    ∃ f, ArcExt t m M w ω θ ι f := by
  classical
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have a0 : a ≠ 0 := fun h0 => ne (by rw [h0, map_zero])
  have ex : ∃ n, coeff n (ι a) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ne (PowerSeries.ext fun i => by simpa using hc i)
  set e := Nat.find ex with he_def
  have he : coeff e (ι a) ≠ 0 := Nat.find_spec ex
  have lt0 : ∀ i < e, coeff i (ι a) = 0 := fun i hi => not_not.1 (Nat.find_min ex hi)
  set u := dv e (ι a) with hu_def
  have hια : ι a = X ^ e * u := eq_X_pow_mul_divXPow lt0
  have hu : IsUnit u := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hu_def, coeff_divXPow, zero_add]
    exact isUnit_iff_ne_zero.2 he
  set v : C⟦X⟧ := ↑(hu.unit⁻¹) with hv_def
  have hvu : v * u = 1 := hu.unit.inv_mul
  choose A q qs qk using trunc
  have pt : ∀ n, IsCoefficientCompatiblePoint j ((q n).toRingHom.comp ι) := fun n => wpt (A n) (q n)
  choose F hF using fun n => h.ext m hb C (A n) ((q n).toRingHom.comp ι) (pt n)
  let Lf : ∀ n, (A n).A →ₗ[C.C] C⟦X⟧ := fun n => lift (qs n) (qk n)
  let Dv : ∀ n, (A n).A →ₗ[C.C] C⟦X⟧ := fun n => LinearMap.mulLeft C.C v ∘ₗ dv e ∘ₗ Lf n
  let Co : ∀ n k, (A n).A →ₗ[C.C] C.C := fun n k => coeff k ∘ₗ Dv n
  have qX : ∀ n, q n (X ^ (n + 1)) = 0 := fun n => (qk n _).2 dvd_rfl
  have ovθ : ∀ n, ∃ b0 l0 c0, (∀ σ ∈ cmType K t, b0 ≤ m σ) ∧
      An.IsScal C.C M 𝒯.S t b0 ((q n).toRingHom.comp ι) l0 c0 (An.ref Λ w) ∧ (l0 * θ).IsOver ∧
      ∀ᶠ y in Torus.far 𝔈 𝒯 t C m, F n y.2 = q n (ι a) *
        ((((y.2 (𝒯.S.π Blk.primeUnit₂) : C.C)) ^ N • (q n (ι ω))) ^ (y.1.n / 2) * c0 y.1 *
          𝒯.E.val ((q n).toRingHom.comp ι) (l0 * θ) y.2) := by
    intro n
    obtain ⟨-, -, b0, l0, c0, hb0, sc0, ov0, ev0⟩ := hF n
    have ov0' : (l0 * θ).IsOver := by
      rw [mul_smul_comm] at ov0
      exact isOver_of_smul a0 ov0
    refine ⟨b0, l0, c0, hb0, sc0, ov0', ?_⟩
    filter_upwards [ev0, Torus.far_near.eventually (val_smul (E := 𝒯.E) (pt n).toIsPt.point ov0' a)] with y hy hv
    rw [hy, mul_smul_comm, hv]
    simp only [Pi.one_apply, one_smul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have low : ∀ n, ∀ χ ∈ 𝒯.hyp t C m, ∀ i < e, coeff i (Lf n (F n χ)) = 0 := by
    intro n χ hχ i hi
    obtain ⟨K0, hK0, hL0⟩ := exists_bound_linearMap_of_finiteAlgebra (coeff i ∘ₗ Lf n)
    have hol : HolOn (𝒯.hyp t C m) fun χ => (coeff i ∘ₗ Lf n) (F n χ) := holOn_clm _ K0 hK0 hL0 (hF n).2.1
    obtain ⟨b0, l0, c0, -, -, -, ev⟩ := ovθ n
    refine Torus.eqOn_of_far (𝔈 := 𝔈) hol (Torus.holOn_const 0) ?_ hχ
    filter_upwards [ev] with y hy
    simp only [LinearMap.coe_comp, Function.comp_apply]
    have mulq : ∀ W : (A n).A, q n (ι a) * W = q n (ι a * Lf n W) := fun W => by
      rw [map_mul]; exact congrArg (q n (ι a) * ·) (q_lift (qs n) (qk n) W).symm
    rw [hy, mulq]
    change coeff i (lift (qs n) (qk n) (q n (ι a * Lf n _))) = 0
    rw [lift_q, coeff_tr, hια, mul_assoc, coeff_X_pow_mul']
    simp [show ¬ e ≤ i by omega]
  have qXle : ∀ {n n' : ℕ}, n ≤ n' → q n (X ^ (n' + 1)) = 0 := fun {n n'} hle => by
    rw [show n' + 1 = (n + 1) + (n' - n) by omega, pow_add, map_mul, qX, zero_mul]
  have compat : ∀ n n' (hle : n ≤ n'), ∀ χ ∈ 𝒯.hyp t C m,
      F n χ = induced (qs n') (qk n') (q n) (qXle hle) (F n' χ) := by
    intro n n' hle χ hχ
    have hpt : (induced (qs n') (qk n') (q n) (qXle hle)).toRingHom.comp ((q n').toRingHom.comp ι) =
        (q n).toRingHom.comp ι := RingHom.ext fun x => induced_q (qs n') (qk n') (q n) (qXle hle) (ι x)
    have e2 := ext_comp (induced (qs n') (qk n') (q n) (qXle hle)) (pt n').toIsPt anti hi (hF n')
    rw [hpt] at e2
    exact uniq (A n) _ _ _ (pt n).toIsPt (hF n) e2 χ hχ
  have coeffc : ∀ n n', n ≤ n' → ∀ k, k + e ≤ n → ∀ χ ∈ 𝒯.hyp t C m,
      coeff k (Dv n (F n χ)) = coeff k (Dv n' (F n' χ)) := by
    intro n n' hle k hk χ hχ
    rw [compat n n' hle χ hχ]
    set P := Lf n' (F n' χ) with hP
    have hq : q n' P = F n' χ := q_lift (qs n') (qk n') (F n' χ)
    have h1 : Lf n (induced (qs n') (qk n') (q n) (qXle hle) (F n' χ)) = tr (n + 1) P := by
      rw [← hq, induced_q]
      exact lift_q (qs n) (qk n) P
    have h2 : X ^ (k + 1) ∣ v * dv e (tr (n + 1) P) - v * dv e P := by
      rw [← mul_sub, ← map_sub]
      exact Dvd.dvd.mul_left (X_pow_dvd_divXPow ((pow_dvd_pow X (by omega : k + 1 + e ≤ n + 1)).trans
        (dvd_sub_comm.1 (X_pow_dvd_sub_tr (n + 1) P)))) v
    have h3 := (X_pow_dvd_iff.1 h2) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at h3
    change coeff k (v * dv e (Lf n _)) = coeff k (v * dv e P)
    rw [h1]
    exact h3
  refine ⟨fun k χ => Co (k + e) k (F (k + e) χ), fun k => ?_, fun A' q' => ?_⟩
  · obtain ⟨K0, hK0, hL0⟩ := exists_bound_linearMap_of_finiteAlgebra (Co (k + e) k)
    exact holOn_clm _ K0 hK0 hL0 (hF (k + e)).2.1
  obtain ⟨k0, hk0⟩ := exists_pow_X_eq_zero q'
  have h' : q' (X ^ (k0 + e + 1)) = 0 := by
    rw [show k0 + e + 1 = k0 + (e + 1) by omega, pow_add, map_mul, hk0, zero_mul]
  have k0X : ∀ y y', X ^ k0 ∣ y - y' → q' y = q' y' := fun y y' hd => by
    obtain ⟨s, hs⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hs, map_mul, hk0, zero_mul]
  have hpt : (induced (qs (k0 + e)) (qk (k0 + e)) q' h').toRingHom.comp ((q (k0 + e)).toRingHom.comp ι) =
      q'.toRingHom.comp ι := RingHom.ext fun x => induced_q (qs (k0 + e)) (qk (k0 + e)) q' h' (ι x)
  have keyid : ∀ χ ∈ 𝒯.hyp t C m, q' (mk fun x => Co (x + e) x (F (x + e) χ)) =
      induced (qs (k0 + e)) (qk (k0 + e)) q' h' (q (k0 + e) (Dv (k0 + e) (F (k0 + e) χ))) := by
    intro χ hχ
    rw [induced_q]
    apply k0X
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_mk, sub_eq_zero]
    exact coeffc (k + e) (k0 + e) (by omega) k le_rfl χ hχ
  have divid : ∀ W : (A (k0 + e)).A, induced (qs (k0 + e)) (qk (k0 + e)) q' h'
      (q (k0 + e) (Dv (k0 + e) (q (k0 + e) (ι a) * W))) = induced (qs (k0 + e)) (qk (k0 + e)) q' h' W := by
    intro W
    set w := Lf (k0 + e) W with hw_def
    have hw : q (k0 + e) w = W := q_lift (qs (k0 + e)) (qk (k0 + e)) W
    rw [← hw, ← map_mul, induced_q, induced_q]
    apply k0X
    change X ^ k0 ∣ v * dv e (Lf (k0 + e) (q (k0 + e) (ι a * w))) - w
    rw [lift_q]
    have h1 : X ^ (k0 + 1) ∣ dv e (tr (k0 + e + 1) (ι a * w)) - u * w := by
      have hd : dv e (ι a * w) = u * w := by rw [hια, mul_assoc, dv_X_pow_mul_eq_self]
      rw [← hd, ← map_sub]
      apply X_pow_dvd_divXPow
      rw [show k0 + 1 + e = k0 + e + 1 by omega]
      exact dvd_sub_comm.1 (X_pow_dvd_sub_tr _ _)
    have h2 : v * dv e (tr (k0 + e + 1) (ι a * w)) - w = v * (dv e (tr (k0 + e + 1) (ι a * w)) - u * w) := by
      rw [mul_sub, ← mul_assoc, hvu, one_mul]
    rw [h2]
    exact Dvd.dvd.mul_left ((pow_dvd_pow X (Nat.le_succ k0)).trans h1) v
  obtain ⟨b0, l0, c0, hb0, sc0, ov0', ev⟩ := ovθ (k0 + e)
  obtain ⟨b', hbb', hb', hwb⟩ := exists_level anti hi b0 hb0
  have sc' := isScal_comp (induced (qs (k0 + e)) (qk (k0 + e)) q' h') (pt (k0 + e)).toIsPt anti hwb (sc0.mono hbb')
  rw [hpt] at sc'
  have hr : Continuous (induced (qs (k0 + e)) (qk (k0 + e)) q' h') := continuous_linearMap_of_finiteAlgebra (induced (qs (k0 + e)) (qk (k0 + e)) q' h').toLinearMap
  obtain ⟨K1, hK1, hr1⟩ := exists_bound_linearMap_of_finiteAlgebra (induced (qs (k0 + e)) (qk (k0 + e)) q' h').toLinearMap
  obtain ⟨K2, hK2, hL2⟩ := exists_bound_linearMap_of_finiteAlgebra ((induced (qs (k0 + e)) (qk (k0 + e)) q' h').toLinearMap ∘ₗ
    (q (k0 + e)).toLinearMap ∘ₗ Dv (k0 + e))
  refine ⟨Torus.holOn_const 1, holOn_congr (holOn_clm _ K2 hK2 hL2 (hF (k0 + e)).2.1) (fun χ hχ => (keyid χ hχ).symm),
    b', l0, _, hb', sc', ov0', ?_⟩
  have hv := (Torus.far_near (𝔈 := 𝔈) (t := t) (m := m)).eventually (val_comp (pt (k0 + e)).toIsPt.point (induced (qs (k0 + e)) (qk (k0 + e)) q' h')
    hr K1 hK1 hr1 ov0')
  filter_upwards [ev, hyp_of_far, hv] with y hy hχ hvy
  rw [keyid y.2 hχ, hy, divid, ← hpt, hvy]
  simp [map_mul, map_smul, map_pow, induced_q]

end ArtinAllFieldsProofs.OverconvergentValueMap

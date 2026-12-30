import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TaylorMomentDivisibility
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields

theorem exists_unif {K : Type} [CommRing K] [IsDomain K] [IsNoetherianRing K] [IsIntegrallyClosed K] (Q : Ideal K) [Q.IsPrime]
    (hQ : Q.height ≤ 1) : ∃ π ∈ Q, ∀ y ∈ Q, ∃ s ∉ Q, ∃ y', s * y = π * y' := by
  let L := Localization.AtPrime Q
  have hle : Q.primeCompl ≤ nonZeroDivisors K := Q.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L Q.primeCompl hle
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
  have hp : (maximalIdeal L).IsPrincipal := by
    suffices H : IsIntegrallyClosed L ∧ ∀ J : Ideal L, J ≠ ⊥ → J.IsPrime → J = maximalIdeal L from
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := L)).out 4 5).mp H
    refine ⟨inferInstance, fun J hJ hJ' => ?_⟩
    by_contra hne
    have hlt : J < maximalIdeal L := (le_maximalIdeal hJ'.ne_top).lt_of_ne hne
    let J' := J.comap (algebraMap K L)
    have : J'.IsPrime := Ideal.comap_isPrime _ _
    have h1 : J' ≠ ⊥ := fun h => hJ (by
      rw [← IsLocalization.map_under Q.primeCompl L J, show J.under K = ⊥ from h, Ideal.map_bot])
    have h2 : J' < Q := by
      refine lt_of_le_of_ne ((Ideal.comap_mono hlt.le).trans (IsLocalization.AtPrime.under_maximalIdeal L Q).le) fun h => hne ?_
      rw [← IsLocalization.map_under Q.primeCompl L J, show J.under K = Q from h, Localization.AtPrime.map_eq_maximalIdeal]
    have a : (⊥ : Ideal K).height < J'.height := Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.2 h1)
    have b : J'.height < Q.height := Ideal.height_strict_mono_of_isPrime h2
    have c : J'.height < 1 := b.trans_le hQ
    rw [Order.lt_one_iff] at c
    rw [c] at a
    exact not_lt_bot a
  obtain ⟨g, hg⟩ := hp.principal
  obtain ⟨⟨π, t⟩, ht⟩ := IsLocalization.surj Q.primeCompl g
  have hπ : maximalIdeal L = Ideal.span {algebraMap K L π} := by
    rw [show algebraMap K L π = g * algebraMap K L t from ht.symm, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units L t)]
    exact hg
  refine ⟨π, (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q π).1 (hπ.ge (Ideal.mem_span_singleton_self _)), fun y hy => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hπ.le ((IsLocalization.AtPrime.to_map_mem_maximal_iff L Q y).2 hy))
  obtain ⟨⟨y', s⟩, hs⟩ := IsLocalization.surj Q.primeCompl w
  refine ⟨s, s.2, y', IsLocalization.injective L hle ?_⟩
  rw [map_mul, map_mul, hw, ← hs]
  ring

section core
variable {R K : Type} [CommRing R] [CommRing K] (red : R →+* K) (D : R →+ K) (ϖ : R)

structure IsRed : Prop where
  surj : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ ϖ ∣ x
  mul : ∀ a b, D (a * b) = D a * red b + red a * D b
  zero : D ϖ = 0

variable {red D ϖ} (h : IsRed red D ϖ)
include h

theorem IsRed.congr {a b : R} (e : red a = red b) : D a = D b := by
  obtain ⟨c, hc⟩ := (h.ker (a - b)).1 (by rw [map_sub, e, sub_self])
  have : red ϖ = 0 := (h.ker ϖ).2 dvd_rfl
  rw [← sub_eq_zero, ← map_sub, hc, h.mul, h.zero, this, zero_mul, zero_mul, add_zero]

theorem IsRed.exists_span [IsDomain K] [IsNoetherianRing K] [IsIntegrallyClosed K] {Q : Ideal K} [Q.IsPrime] (hQ : Q.height ≤ 1) {z : R}
    (hz : red z ∈ Q) (hDz : D z ∉ Q) {y : R} (hy : red y ∈ Q) : ∃ s, red s ∉ Q ∧ ∃ a, red (s * y) = red (a * z) := by
  obtain ⟨π, hπ, hgen⟩ := exists_unif Q hQ
  obtain ⟨π, rfl⟩ := h.surj π
  obtain ⟨s, hs, w, hw⟩ := hgen _ hz
  obtain ⟨s, rfl⟩ := h.surj s
  obtain ⟨w, rfl⟩ := h.surj w
  have hwQ : red w ∉ Q := fun hw' => by
    have e := h.congr (a := s * z) (b := π * w) (by simpa using hw)
    rw [h.mul, h.mul] at e
    have : red s * D z ∈ Q := by
      rw [eq_sub_of_add_eq' e]
      exact Q.sub_mem (Q.add_mem (Q.mul_mem_left _ hw') (Q.mul_mem_right _ hπ)) (Q.mul_mem_left _ hz)
    exact (Ideal.IsPrime.mem_or_mem inferInstance this).elim hs hDz
  obtain ⟨t, ht, y', hy'⟩ := hgen _ hy
  obtain ⟨t, rfl⟩ := h.surj t
  obtain ⟨y', rfl⟩ := h.surj y'
  refine ⟨w * t, ?_, y' * s, ?_⟩
  · rw [map_mul]
    exact fun h' => (Ideal.IsPrime.mem_or_mem inferInstance h').elim hwQ ht
  · simp only [map_mul]
    linear_combination (red w) * hy' - (red y') * hw

theorem IsRed.D_pow (a : R) (e : ℕ) : D (a ^ (e + 1)) = (e + 1 : ℕ) * red a ^ e * D a := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ a, h.mul, ih, map_pow]; push_cast; ring

theorem IsRed.dvd [IsDomain R] [IsNoetherianRing R] [IsDomain K] [IsNoetherianRing K] [IsIntegrallyClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hϖ : ϖ ≠ 0) {Q : Ideal K} [Q.IsPrime] (hQ : Q.height ≤ 1) {z : R} (hz : red z ∈ Q) (hDz : D z ∉ Q)
    {R₀ : Set R} (h₀ : ∀ x ∈ R₀, D x = 0)
    (hcomp : ∀ s x y a b, x ∈ R₀ → y ∈ R₀ → red s ∉ Q → s * x = y * a + ϖ * b →
      ∃ s' a' b', red s' ∉ Q ∧ b' ∈ R₀ ∧ s' * x = y * a' + ϖ * b')
    {θ Θ u u' : R} (hu : red u ∉ Q) (hu' : red u' ∉ Q) (hθ : red θ = red u * red z) (hΘ : red Θ = red u' * red z ^ p)
    (hΘ₀ : Θ ∈ R₀) (hd : ∃ t, red t ∉ Q ∧ θ ∣ t * Θ) {x : R} (hx₀ : x ∈ R₀) (hx : ∃ t, red t ∉ Q ∧ θ ∣ t * x) :
    ∃ s, red s ∉ Q ∧ Θ ∣ s * x := by
  have mulQ : ∀ {a b : R}, red a ∉ Q → red b ∉ Q → red (a * b) ∉ Q := fun ha hb h' => by
    rw [map_mul] at h'
    exact (Ideal.IsPrime.mem_or_mem inferInstance h').elim ha hb
  have ne {a : K} (ha : a ∉ Q) : a ≠ 0 := fun e => ha (e ▸ Q.zero_mem)
  have hz0 : red z ≠ 0 := fun e => ne hDz ((h.congr (e.trans (map_zero red).symm)).trans (map_zero D))
  have stepA : ∀ x ∈ R₀, (∃ t, red t ∉ Q ∧ θ ∣ t * x) → ∀ e, e < p → ∃ s, red s ∉ Q ∧ ∃ a, red (s * x) = a * red z ^ (e + 1) := by
    intro x hx₀ hx e
    induction e with
    | zero =>
      intro _
      obtain ⟨t, ht, c, hc⟩ := hx
      exact ⟨t, ht, red u * red c, by rw [hc, map_mul, hθ, zero_add, pow_one]; ring⟩
    | succ e ih =>
      intro he
      obtain ⟨s, hs, a, ha⟩ := ih (by omega)
      obtain ⟨a, rfl⟩ := h.surj a
      have e' := h.congr (a := s * x) (b := a * z ^ (e + 1)) (by rw [ha, map_mul, map_pow])
      rw [h.mul, h.mul, h₀ x hx₀, h.D_pow, map_pow, mul_zero, add_zero] at e'
      have key : ((e + 1 : ℕ) : K) * red s * red a * D z = (D s * red a - red s * D a) * red z := by
        refine mul_left_cancel₀ (pow_ne_zero e hz0) ?_
        rw [map_mul] at ha
        linear_combination (D s) * ha - (red s) * e'
      have hunit : IsUnit ((e + 1 : ℕ) : K) := by
        have : IsUnit ((e + 1 : ℕ) : ZMod p) := by
          rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ZMod p) p]
          exact fun h' => absurd (Nat.le_of_dvd e.succ_pos h') (by omega)
        simpa using this.map (ZMod.castHom (dvd_refl p) K)
      have haQ : red a ∈ Q := by
        have : ((e + 1 : ℕ) : K) * (red s * red a * D z) ∈ Q := by
          rw [← mul_assoc, ← mul_assoc, key]; exact Q.mul_mem_left _ hz
        rw [Ideal.unit_mul_mem_iff_mem _ hunit] at this
        rcases Ideal.IsPrime.mem_or_mem inferInstance this with h1 | h1
        · exact (Ideal.IsPrime.mem_or_mem inferInstance h1).resolve_left hs
        · exact absurd h1 hDz
      obtain ⟨t, ht, b, hb⟩ := h.exists_span hQ hz hDz haQ
      refine ⟨t * s, mulQ ht hs, red b, ?_⟩
      simp only [map_mul] at hb ha ⊢
      linear_combination (red t) * ha + (red z ^ (e + 1)) * hb
  have stepB : ∀ x ∈ R₀, (∃ t, red t ∉ Q ∧ θ ∣ t * x) →
      ∃ s a b, red s ∉ Q ∧ b ∈ R₀ ∧ (∃ t, red t ∉ Q ∧ θ ∣ t * b) ∧ s * x = Θ * a + ϖ * b := by
    intro x hx₀ hx
    have hp := (Fact.out : p.Prime).pos
    obtain ⟨s, hs, a, ha⟩ := stepA x hx₀ hx (p - 1) (by omega)
    obtain ⟨a, rfl⟩ := h.surj a
    rw [Nat.sub_add_cancel hp] at ha
    obtain ⟨c, hc⟩ := (h.ker (u' * s * x - Θ * a)).1 (by
      rw [map_mul] at ha
      simp only [map_sub, map_mul, hΘ]; linear_combination (red u') * ha)
    obtain ⟨s', a', b', hs', hb', e⟩ := hcomp (u' * s) x Θ a c hx₀ hΘ₀ (mulQ hu' hs) (by linear_combination hc)
    refine ⟨s', a', b', hs', hb', ?_, e⟩
    obtain ⟨t, ht, f, hf⟩ := hx
    obtain ⟨t₀, ht₀, f₀, hf₀⟩ := hd
    have eq : θ * (t₀ * s' * f - t * a' * f₀) = ϖ * (t * t₀ * b') := by
      linear_combination (-(t₀ * s')) * hf + (t * a') * hf₀ + (t * t₀) * e
    obtain ⟨g, hg⟩ := (h.ker _).1 ((mul_eq_zero.1 (show red θ * red (t₀ * s' * f - t * a' * f₀) = 0 by
      rw [← map_mul, eq, map_mul, (h.ker ϖ).2 dvd_rfl, zero_mul])).resolve_left (by rw [hθ]; exact mul_ne_zero (ne hu) hz0))
    refine ⟨t * t₀, mulQ ht ht₀, g, mul_left_cancel₀ hϖ ?_⟩
    rw [← eq, hg]; ring
  let P : Ideal R := Q.comap red
  have : P.IsPrime := Ideal.comap_isPrime _ _
  let L := Localization.AtPrime P
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  let M : Ideal L := Ideal.span (algebraMap R L '' {y | y ∈ R₀ ∧ ∃ t, red t ∉ Q ∧ θ ∣ t * y})
  have hM : M ≤ Ideal.span {algebraMap R L Θ} ⊔ Ideal.span {algebraMap R L ϖ} • M := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨y, ⟨hy₀, hy⟩, rfl⟩
    obtain ⟨s, a, b, hs, hb₀, hb, e⟩ := stepB y hy₀ hy
    have hsu : IsUnit (algebraMap R L s) := IsLocalization.map_units L (⟨s, hs⟩ : P.primeCompl)
    rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hsu, ← map_mul, e, map_add, map_mul, map_mul]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span ⟨b, ⟨hb₀, hb⟩, rfl⟩))
  have hJ : Ideal.span {algebraMap R L ϖ} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P ϖ).2 (show red ϖ ∈ Q by rw [(h.ker ϖ).2 dvd_rfl]; exact Q.zero_mem)
  have hle : M ≤ Ideal.span {algebraMap R L Θ} := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian M) hJ hM
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hle (Ideal.subset_span ⟨x, ⟨hx₀, hx⟩, rfl⟩))
  obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj P.primeCompl w
  refine ⟨s, s.2, c, IsLocalization.injective L P.primeCompl_le_nonZeroDivisors ?_⟩
  rw [map_mul, map_mul, hw, ← hs]
  ring

end core

section grading
variable {p : ℕ} [Fact p.Prime] {A G H Q : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p G] [IsFiniteZpModule p H] [IsFiniteZpModule p Q] [PComplete p A]

theorem of_sub_one_mem [IsLocalRing A] (g : G) : of A g - 1 ∈ maximalIdeal (Iwasawa A G) := by
  rw [maximalIdeal_eq, mem_adicIdeal, map_sub, map_one, aug_of, sub_self]
  exact zero_mem _

theorem alg_sub_one_mem [IsLocalRing A] {a : A} (h : a - 1 ∈ maximalIdeal A) :
    algebraMap A (Iwasawa A G) a - 1 ∈ maximalIdeal (Iwasawa A G) := by
  rw [← map_one (algebraMap A (Iwasawa A G)), ← map_sub]
  exact map_nonunit (algebraMap A (Iwasawa A G)) _ h

theorem mul_sub_one_mem {B : Type} [CommRing B] {J : Ideal B} {a b : B} (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) : a * b - 1 ∈ J := by
  simpa [sub_mul] using J.add_mem (J.mul_mem_right b ha) hb

variable (A) in
def gr (q : G →ₜ* Q) : Iwasawa A G →+* Iwasawa (Iwasawa A G) Q :=
  (prodEquiv A G Q).toAlgHom.toRingHom.comp (push A ((ContinuousMonoidHom.id G).prod q)).toRingHom

variable (q : G →ₜ* Q)

theorem gr_apply (x : Iwasawa A G) : gr A q x = prodEquiv A G Q (push A ((ContinuousMonoidHom.id G).prod q) x) := rfl

theorem gr_of (g : G) : gr A q (of A g) = algebraMap (Iwasawa A G) _ (of A g) * of (Iwasawa A G) (q g) := by
  simp [gr_apply, prodEquiv_of]

theorem gr_algebraMap (a : A) : gr A q (algebraMap A _ a) = algebraMap (Iwasawa A G) _ (algebraMap A _ a) := by
  simp [gr_apply, ← IsScalarTower.algebraMap_apply]

theorem gr_push (ν : H →ₜ* G) (hν : ∀ a, q (ν a) = 1) (a : Iwasawa A H) :
    gr A q (push A ν a) = algebraMap (Iwasawa A G) _ (push A ν a) := by
  rw [gr_apply, push_push, ← prodEquiv_push_inl, push_push]
  congr 2
  congr 1
  exact ContinuousMonoidHom.ext fun a => Prod.ext rfl (hν a)

variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

theorem aug_gr (x : Iwasawa A G) : aug (Iwasawa A G) Q (gr A q x) = x := by
  refine RingHom.congr_fun (ringHom_ext' (F := (aug (Iwasawa A G) Q).toRingHom.comp (gr A q)) (F' := RingHom.id _)
    (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) fun g => ?_) x
  · simpa [gr_of] using of_sub_one_mem (A := A) g
  · simp [gr_algebraMap]
  · simp [gr_of]

set_option maxHeartbeats 400000 in
theorem gr_gr (x : Iwasawa A G) : mapCoeff Q (gr A q) (gr A q x) = ArtinAllFields.BaseChange₃.comul (Iwasawa A G) Q (gr A q x) := by
  have comm (r : Iwasawa A G) : ArtinAllFields.BaseChange₃.comul (Iwasawa A G) Q (algebraMap (Iwasawa A G) (Iwasawa (Iwasawa A G) Q) r) =
      algebraMap (Iwasawa (Iwasawa A G) Q) _ (algebraMap (Iwasawa A G) (Iwasawa (Iwasawa A G) Q) r) := by
    rw [AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply (Iwasawa A G) (Iwasawa (Iwasawa A G) Q) (Iwasawa (Iwasawa (Iwasawa A G) Q) Q) r
  have key : (mapCoeff Q (gr A q)).comp (gr A q) = (ArtinAllFields.BaseChange₃.comul (Iwasawa A G) Q).toRingHom.comp (gr A q) := by
    refine ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) fun g => ?_
    · rw [RingHom.comp_apply, gr_of, map_mul, mapCoeff_algebraMap, mapCoeff_of, gr_of]
      refine mul_sub_one_mem (alg_sub_one_mem (mul_sub_one_mem ?_ ?_)) ?_
      · exact alg_sub_one_mem (of_sub_one_mem g)
      · exact of_sub_one_mem _
      · exact of_sub_one_mem _
    · rw [RingHom.comp_apply, gr_algebraMap, mapCoeff_algebraMap, gr_algebraMap, RingHom.comp_apply, gr_algebraMap]
      exact (comm _).symm
    · rw [RingHom.comp_apply, gr_of, map_mul, mapCoeff_algebraMap, mapCoeff_of, gr_of, RingHom.comp_apply, gr_of,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul (ArtinAllFields.BaseChange₃.comul (Iwasawa A G) Q), comm, ArtinAllFields.BaseChange₃.comul_of, map_mul, mul_assoc]
  exact RingHom.congr_fun key x

end grading

section coefficients
variable {p : ℕ} [Fact p.Prime] {A B Q : Type} [CommRing A] [CommRing B] [CommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]

def coe (c : Q) (y : Iwasawa A Q) : A := (toGroupRing A (MonoidHom.id Q) (isOpen_discrete _) y).coeff c

theorem coe_mul (c : Q) (a : A) (y : Iwasawa A Q) : coe c (algebraMap A _ a * y) = a * coe c y := by
  rw [coe, coe, ← Algebra.smul_def, map_smul]
  simp

theorem coe_add (c : Q) (x y : Iwasawa A Q) : coe c (x + y) = coe c x + coe c y := by
  simp [coe]

theorem coe_sum [Fintype Q] (a : Q → A) (d : Q) : coe d (∑ c, algebraMap A (Iwasawa A Q) (a c) * of A c) = a d := by
  classical
  rw [coe]
  simp [map_sum, ← Algebra.smul_def, toGroupRing_of, Finsupp.single_apply]

theorem eq_sum [Fintype Q] (y : Iwasawa A Q) : y = ∑ c, algebraMap A (Iwasawa A Q) (coe c y) * of A c := by
  refine (toGroupRing_bijective (A := A)).1 ?_
  ext d
  exact (coe_sum (fun c => coe c y) d).symm

end coefficients

section homogeneous
variable {p : ℕ} [Fact p.Prime] {A G Q : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup Q] [TopologicalSpace Q]
  [DiscreteTopology Q] [Fintype Q] [IsFiniteZpModule p G] [IsFiniteZpModule p Q] [PComplete p A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] (q : G →ₜ* Q)

theorem gr_coe (x : Iwasawa A G) (c : Q) :
    gr A q (coe c (gr A q x)) = algebraMap (Iwasawa A G) _ (coe c (gr A q x)) * of (Iwasawa A G) c := by
  have h := gr_gr q x
  rw [eq_sum (gr A q x)] at h
  simp only [map_sum, map_mul, mapCoeff_algebraMap, mapCoeff_of, ArtinAllFields.BaseChange₃.comul_of, AlgHom.commutes,
    IsScalarTower.algebraMap_apply (Iwasawa A G) (Iwasawa (Iwasawa A G) Q) (Iwasawa (Iwasawa (Iwasawa A G) Q) Q),
    ← mul_assoc] at h
  simp only [← map_mul] at h
  simpa only [coe_sum] using congrArg (coe c) h

theorem sum_coe (x : Iwasawa A G) : ∑ c, coe c (gr A q x) = x := by
  conv_rhs => rw [← aug_gr q x, eq_sum (gr A q x)]
  simp

theorem exists_homogeneous {P : Ideal (Iwasawa A G)} [P.IsPrime] {s x y a b : Iwasawa A G} (n : ℕ)
    (hx : gr A q x = algebraMap (Iwasawa A G) _ x) (hy : gr A q y = algebraMap (Iwasawa A G) _ y) (hs : s ∉ P)
    (e : s * x = y * a + (n : Iwasawa A G) * b) :
    ∃ s' a' b', s' ∉ P ∧ gr A q b' = algebraMap (Iwasawa A G) _ b' ∧ s' * x = y * a' + (n : Iwasawa A G) * b' := by
  obtain ⟨c, hc⟩ : ∃ c, coe c (gr A q s) ∉ P := by
    by_contra h
    push Not at h
    exact hs (sum_coe q s ▸ P.sum_mem fun c _ => h c)
  have e' : x * coe c (gr A q s) = y * coe c (gr A q a) + (n : Iwasawa A G) * coe c (gr A q b) := by
    have h := congrArg (fun t => coe c (gr A q t)) e
    simp only [mul_comm s x, map_add, map_mul, hx, hy, map_natCast, coe_add] at h
    rw [coe_mul, coe_mul, ← map_natCast (algebraMap (Iwasawa A G) (Iwasawa (Iwasawa A G) Q)) n, coe_mul] at h
    exact h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card Q = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  refine ⟨coe c (gr A q s) ^ (m + 1), coe c (gr A q s) ^ m * coe c (gr A q a), coe c (gr A q s) ^ m * coe c (gr A q b),
    fun h => hc (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h), ?_, by linear_combination (coe c (gr A q s) ^ m) * e'⟩
  rw [map_mul, map_pow, gr_coe, gr_coe, mul_pow, ← map_pow, ← map_pow (of (Iwasawa A G)), mul_mul_mul_comm, ← map_mul, ← map_mul, ← pow_succ,
    ← hm, pow_card_eq_one, map_one, mul_one]

end homogeneous

theorem continuous_toZMod {p : ℕ} [Fact p.Prime] : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  simpa [dist_eq_norm] using hy

section torus
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsCoef p W] {Γ G Q : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup G]
  [TopologicalSpace G] [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Γ] [IsFiniteZpModule p G] [IsFiniteZpModule p Q] (q : G →ₜ* Q) (π : Γ →ₜ* G)

theorem push_taylor (z : Iwasawa ℤ_[p] Γ) :
    push (Iwasawa W G) (q.comp π) (mapCoeff Γ ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W))) ((Pt.univ ℤ_[p] Γ).taylor z))
      = gr W q (push W π (mapCoeff Γ (padicIntHom p W) z)) := by
  refine RingHom.congr_fun (ringHom_ext' (F := (push (Iwasawa W G) (q.comp π)).toRingHom.comp
      ((mapCoeff Γ ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W)))).comp (Pt.univ ℤ_[p] Γ).taylor))
    (F' := (gr W q).comp ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W)))) (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun g => ?_) (fun a => ?_) fun g => ?_) z
  · simpa [Pt.taylor_of, Pt.coe_chr, Pt.univ] using
      mul_sub_one_mem (alg_sub_one_mem (of_sub_one_mem (A := W) (π g))) (of_sub_one_mem (A := Iwasawa W G) (q (π g)))
  · exact (RingHom.congr_fun (padicIntHom_unique (((push (Iwasawa W G) (q.comp π)).toRingHom.comp
      ((mapCoeff Γ ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W)))).comp (Pt.univ ℤ_[p] Γ).taylor)).comp
        (algebraMap ℤ_[p] (Iwasawa ℤ_[p] Γ)))) a).trans (RingHom.congr_fun (padicIntHom_unique (((gr W q).comp
          ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W)))).comp (algebraMap ℤ_[p] (Iwasawa ℤ_[p] Γ)))) a).symm
  · simp [Pt.taylor_of, Pt.coe_chr, Pt.univ, gr_of]

variable (v : Q → ℤ_[p])

theorem dvd_push_moment_taylor_sub_moment [DiscreteTopology Q] (z : Iwasawa ℤ_[p] Γ) {f : Γ → ℤ_[p]} (hf : Continuous f)
    (h : ∀ a, (p : ℤ_[p]) ∣ f a - v (q (π a))) :
    (p : Iwasawa W G) ∣ push W π (mapCoeff Γ (padicIntHom p W) (measureIntegral ((Pt.univ ℤ_[p] Γ).taylor z) f))
      - measureIntegral (gr W q (push W π (mapCoeff Γ (padicIntHom p W) z))) v := by
  rw [← push_taylor q π z, moment_push continuous_of_discreteTopology (q.comp π)]
  rw [show push W π (mapCoeff Γ (padicIntHom p W) (measureIntegral ((Pt.univ ℤ_[p] Γ).taylor z) f)) = _ from
    map_moment _ hf ((push W π).toRingHom.comp (mapCoeff Γ (padicIntHom p W)))]
  rw [← map_natCast (padicIntHom p (Iwasawa W G))]
  exact dvd_moment_sub _ hf (continuous_of_discreteTopology.comp (q.comp π).continuous) h

end torus

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {T : F.Lev} {W : Type} [CommRing W] [IsCoef p W]
  {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)}

theorem dvdAt_of_invariant {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) {υ θ Θ Θ' u u' : Iwasawa W T.LevelClassGroup}
    (h𝔓 : ArtinAllFields.BaseChange₃.IsGood T ψ υ 𝔓) (hu : u ∉ 𝔓) (hu' : u' ∉ 𝔓)
    (hθ : θ - u * ArtinAllFields.BaseChange₃.coef T W T.zeta ∈ ArtinAllFields.BaseChange₃.fib T W) (hΘ : Θ - u' * ArtinAllFields.BaseChange₃.coef T W T.zeta ^ p ∈ ArtinAllFields.BaseChange₃.fib T W)
    {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (ν : Γ →ₜ* T.LevelClassGroup) (hν : ∀ g, ArtinAllFields.BaseChange₃.bar ψ (T.out (ν g)) = 0)
    (i : Θ ∈ (push W ν).range) (i' : Θ' ∈ (push W ν).range) (d : ArtinAllFields.BaseChange₃.DvdAt T 𝔓 θ Θ) (d' : ArtinAllFields.BaseChange₃.DvdAt T 𝔓 θ Θ') :
    ArtinAllFields.BaseChange₃.DvdAt T 𝔓 Θ Θ' := by
  classical
  have : CharP (ResidueField W) p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
    rw [← map_natCast (residue W), residue_eq_zero_iff, IsCoef.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self _
  have : IsClosed (CommGroup.torsion T.LevelClassGroup : Set T.LevelClassGroup) := IsFiniteZpModule.isClosed_torsion (p := p)
  let G := T.LevelClassGroup ⧸ CommGroup.torsion T.LevelClassGroup
  have : IsMulTorsionFree G := by
    refine isMulTorsionFree_iff_not_isOfFinOrder.2 fun a ha hfin => ha ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn'
    exact (QuotientGroup.eq_one_iff a).2 (IsOfFinOrder.of_pow hn' hn.ne')
  let π : T.LevelClassGroup →ₜ* G := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have kerπ : RingHom.ker (push W π) = tors W T.LevelClassGroup := by
    rw [ker_push, tors]
    congr 1
    ext g
    exact QuotientGroup.eq_one_iff g
  let red : Iwasawa W G →+* Iwasawa (ResidueField W) G := mapCoeff G (residue W)
  have hred : ∀ x, red x = 0 ↔ (p : Iwasawa W G) ∣ x := fun x => by
    rw [← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, IsCoef.maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton, map_natCast, Ideal.mem_span_singleton]
  let φ : Iwasawa W T.LevelClassGroup →+* Iwasawa (ResidueField W) G := red.comp (push W π).toRingHom
  have hφ : Function.Surjective φ := (mapCoeff_surjective residue_surjective).comp (push_surjective hπ)
  have kerφ : RingHom.ker φ = ArtinAllFields.BaseChange₃.fib T W := by
    rw [ArtinAllFields.BaseChange₃.fib, IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
    ext x
    rw [RingHom.mem_ker, Submodule.mem_sup]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (hred (push W π x)).1 hx
      obtain ⟨c, rfl⟩ := push_surjective (A := W) hπ c
      refine ⟨_, Ideal.mem_span_singleton.2 (dvd_mul_right _ c), x - (p : Iwasawa W T.LevelClassGroup) * c, ?_, add_sub_cancel _ _⟩
      rw [← kerπ, RingHom.mem_ker, map_sub, map_mul, map_natCast, hc, sub_self]
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [← kerπ, RingHom.mem_ker] at hb
      show red (push W π _) = 0
      rw [map_add (push W π), hb, add_zero, map_mul (push W π), map_natCast]
      exact (hred _).2 (dvd_mul_right _ _)
  have h1 := h𝔓.minimal.1
  have : 𝔓.IsPrime := h1.1
  have hker𝔓 : RingHom.ker φ ≤ 𝔓 := kerφ.le.trans (le_sup_left.trans h1.2)
  let Q := 𝔓.map φ
  have : Q.IsPrime := Ideal.map_isPrime_of_surjective hφ hker𝔓
  have mem (x : Iwasawa W T.LevelClassGroup) : φ x ∈ Q ↔ x ∈ 𝔓 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ, sup_eq_left.2]
    exact hker𝔓
  let ζ := φ (ArtinAllFields.BaseChange₃.coef T W T.zeta)
  have hζQ : ζ ∈ Q := (mem _).2 (h1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hQ : Q.height ≤ 1 := by
    have : (Ideal.span {ζ}).IsPrincipal := ⟨⟨ζ, rfl⟩⟩
    refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {ζ}) Q
      ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 hζQ⟩, fun J hJ hle => Ideal.map_le_iff_le_comap.2 ?_⟩
    have := hJ.1
    refine h𝔓.minimal.2 ⟨Ideal.comap_isPrime φ J, sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 (hJ.2 (Ideal.mem_span_singleton_self ζ)))⟩
      fun y hy => (mem y).1 (hle hy)
    exact kerφ.ge.trans fun y hy => by rw [Ideal.mem_comap]; exact (RingHom.mem_ker.1 hy).symm ▸ J.zero_mem
  obtain ⟨c, hc⟩ := T.isFn_of_mem hψ
  have cout (a : T.LevelClassGroup) : ψ (T.out a) = c a := by rw [hc]; exact congrArg c (T.toCl_out a)
  have cadd (a b : T.LevelClassGroup) : c (a * b) = c a + c b := by
    rw [← cout a, ← cout b, ← hψ.1, hc]
    simp [T.toCl_out]
  have czero : c 1 = 0 := by simpa using cadd 1 1
  have cpow (a : T.LevelClassGroup) (n : ℕ) : c (a ^ n) = n * c a := by
    induction n with
    | zero => simp [czero]
    | succ n ih => rw [pow_succ, cadd, ih]; push_cast; ring
  let q₀ : T.LevelClassGroup →* Multiplicative (ZMod p) :=
    { toFun := fun a => .ofAdd (PadicInt.toZMod (c a))
      map_one' := by simp [czero]
      map_mul' := fun a b => by simp [cadd] }
  have hq₀ : CommGroup.torsion T.LevelClassGroup ≤ q₀.ker := fun a ha => by
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
    have h0 : c a = 0 := by
      have := cpow a n
      rw [hn', czero, eq_comm, mul_eq_zero] at this
      exact this.resolve_left (Nat.cast_ne_zero.2 hn.ne')
    simp [q₀, MonoidHom.mem_ker, h0]
  have : IsFiniteZpModule p (Multiplicative (ZMod p)) := IsFiniteZpModule.of_isPGroup (IsPGroup.of_card (n := 1) (by simp))
  let q : G →ₜ* Multiplicative (ZMod p) :=
    ⟨QuotientGroup.lift _ q₀ hq₀, ((continuous_of_discreteTopology (f := fun a : ZMod p => Multiplicative.ofAdd a)).comp
      ((continuous_toZMod).comp c.continuous)).quotient_lift _⟩
  let v : Multiplicative (ZMod p) → ℤ_[p] := fun a => (a.toAdd.val : ℕ)
  have hv (a : T.LevelClassGroup) : (p : ℤ_[p]) ∣ c a - v (q (π a)) := by
    refine ArtinAllFields.Fld.Lev.Sd.p_dvd ?_
    rw [map_sub, show v (q (π a)) = ((PadicInt.toZMod (c a)).val : ℕ) from rfl, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have vadd (a b : Multiplicative (ZMod p)) : (p : ℤ_[p]) ∣ v (a * b) - ∑ j : Fin 2, ![v, 1] j a * ![1, v] j b := by
    refine ArtinAllFields.Fld.Lev.Sd.p_dvd ?_
    simp [v, Fin.sum_univ_two, -ZMod.natCast_val, ZMod.natCast_zmod_val]
  have vcont : Continuous v := continuous_of_discreteTopology
  let D : Iwasawa W G →+ Iwasawa (ResidueField W) G :=
    AddMonoidHom.mk' (fun x => red (measureIntegral (gr W q x) v)) fun x y => by rw [map_add, moment_add_left _ _ vcont, map_add]
  have D₀ (x : Iwasawa W G) (hx : gr W q x = algebraMap (Iwasawa W G) _ x) : D x = 0 := by
    show red (measureIntegral (gr W q x) v) = 0
    rw [hx, show algebraMap (Iwasawa W G) (Iwasawa (Iwasawa W G) (Multiplicative (ZMod p))) x = x • of (Iwasawa W G) 1 by
      rw [map_one, Algebra.smul_def, mul_one], moment_smul_left _ vcont, measureIntegral_of vcont, map_mul]
    simp [v]
  have hD : IsRed red D (p : Iwasawa W G) := by
    refine ⟨mapCoeff_surjective residue_surjective, hred, fun a b => ?_, D₀ _ (by simp)⟩
    have := dvd_moment_mul_sub_sum (gr W q a) (gr W q b) (u := ![v, 1]) (v := ![1, v]) vcont
      (fun _ => continuous_of_discreteTopology) (fun _ => continuous_of_discreteTopology) vadd
    rw [map_natCast, ← map_mul (gr W q), ← hred, Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, measureIntegral_one, aug_gr, map_sub, map_add, map_mul, sub_eq_zero] at this
    simp only [← map_mul, ← map_add] at this ⊢
    show red (measureIntegral (gr W q (a * b)) v) = red (measureIntegral (gr W q a) v) * red b + red a * red (measureIntegral (gr W q b) v)
    simp only [map_mul, map_add] at this ⊢
    exact this
  have hDζ : D (push W π (ArtinAllFields.BaseChange₃.coef T W T.zeta)) ∉ Q := by
    have := dvd_push_moment_taylor_sub_moment (W := W) q π v T.zeta c.continuous hv
    rw [← hred, map_sub, sub_eq_zero] at this
    show red (measureIntegral (gr W q (push W π (mapCoeff T.LevelClassGroup (padicIntHom p W) T.zeta))) v) ∉ Q
    rw [← this]
    refine fun h => h𝔓.transverse ((mem _).1 ?_)
    rwa [ArtinAllFields.Fld.Lev.zetaMul, hc, ArtinAllFields.Fld.Lev.int_comp]
  have range0 {x : Iwasawa W T.LevelClassGroup} (hx : x ∈ (push W ν).range) : gr W q (push W π x) = algebraMap (Iwasawa W G) _ (push W π x) := by
    obtain ⟨a, rfl⟩ := hx
    show gr W q (push W π (push W ν a)) = algebraMap (Iwasawa W G) _ (push W π (push W ν a))
    rw [push_push]
    refine gr_push q _ (fun g => ?_) a
    show Multiplicative.ofAdd (PadicInt.toZMod (c (ν g))) = 1
    rw [← cout, show PadicInt.toZMod (ψ (T.out (ν g))) = 0 from hν g, ofAdd_zero]
  have dvd {a b : Iwasawa W T.LevelClassGroup} (h : ArtinAllFields.BaseChange₃.DvdAt T 𝔓 a b) : ∃ t, red t ∉ Q ∧ push W π a ∣ t * push W π b := by
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hz
    rw [← kerπ, RingHom.mem_ker] at hy
    exact ⟨push W π s, fun h => hs ((mem s).1 h), push W π z, by rw [← map_mul, ← e, map_add, hy, zero_add, map_mul]⟩
  have hP : ∀ x : Iwasawa W G, x ∈ Q.comap red ↔ red x ∈ Q := fun _ => Iff.rfl
  have : (Q.comap red).IsPrime := Ideal.comap_isPrime _ _
  have hp0 : (p : Iwasawa W G) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have eqφ {a b : Iwasawa W T.LevelClassGroup} (h : a - b ∈ ArtinAllFields.BaseChange₃.fib T W) : φ a = φ b := by
    rw [← sub_eq_zero, ← map_sub]; exact RingHom.mem_ker.1 (kerφ.ge h)
  obtain ⟨s, hs, b, hb⟩ := hD.dvd (p := p) hp0 hQ (z := push W π (ArtinAllFields.BaseChange₃.coef T W T.zeta)) hζQ hDζ
    (R₀ := {x | gr W q x = algebraMap (Iwasawa W G) _ x}) D₀
    (fun s x y a b hx hy hs e => exists_homogeneous q (P := Q.comap red) p hx hy hs e)
    (θ := push W π θ) (Θ := push W π Θ) (u := push W π u) (u' := push W π u') (fun h => hu ((mem u).1 h)) (fun h => hu' ((mem u').1 h))
    (show φ θ = φ u * φ _ by rw [eqφ hθ, map_mul]) (show φ Θ = φ u' * φ _ ^ p by rw [eqφ hΘ, map_mul, map_pow])
    (range0 i) (dvd d) (range0 i') (dvd d')
  obtain ⟨s, rfl⟩ := push_surjective (A := W) hπ s
  obtain ⟨b, rfl⟩ := push_surjective (A := W) hπ b
  refine ⟨s, fun h => hs ((mem s).2 h), Submodule.mem_sup.2 ⟨s * Θ' - Θ * b, ?_, Θ * b, ?_, sub_add_cancel _ _⟩⟩
  · rw [← kerπ, RingHom.mem_ker, map_sub, map_mul, map_mul, hb, sub_self]
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ArtinAllFieldsProofs.TaylorMomentDivisibility

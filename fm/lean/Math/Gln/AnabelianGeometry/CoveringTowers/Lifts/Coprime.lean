import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T₀]
  [TopologicalSpace T₀]

theorem mem_of_aeval_mem [IsFree p T] {q : Ideal (Iwasawa p T)} (hq : q.IsPrime)
    (hp : (p : Iwasawa p T) ∈ q) {y : Iwasawa p T} (hy : Iwasawa.augmentation p T y = 0) {n : ℕ}
    {F : ℤ_[p][X]} (hF : IsUnit (F.coeff n)) (h : aeval y F ∈ q) : y ∈ q := by
  have key : ∀ F : ℤ_[p][X], aeval y F ∈ q → (p : ℤ_[p]) ∣ F.coeff 0 := fun F h => by
    have := Iwasawa.mem_maximalIdeal_iff_dvd.1 (le_maximalIdeal hq.ne_top h)
    rwa [← aeval_algHom_apply, hy, ← coeff_zero_eq_aeval_zero] at this
  induction n generalizing F with
  | zero => exact absurd (isUnit_of_dvd_unit (key F h) hF) PadicInt.prime_p.not_isUnit
  | succ n ih =>
    obtain ⟨c, hc⟩ := key F h
    rw [← X_mul_divX_add F, hc, map_add, aeval_C, map_mul, map_mul, map_natCast, aeval_X,
      q.add_mem_iff_left (q.mul_mem_right _ hp)] at h
    exact (hq.mem_or_mem h).elim id (ih (by rwa [coeff_divX]))

theorem isRelPrime_aeval (K : Crowell p T) {i i' : Fin K.rank} (hi : i ≠ i') {F F' : ℤ_[p][X]}
    (hF : F.Monic) (hF' : F'.Monic) : IsRelPrime (aeval (K.param i) F) (aeval (K.param i') F') := by
  have := K.isFree
  intro d hd hd'
  by_contra hu
  have hle : Ideal.span {(p : Iwasawa p T), d} ≤ maximalIdeal _ :=
    Ideal.span_le.2 (Set.pair_subset (Iwasawa.p_mem_maximalIdeal p T) hu)
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hprime : q.IsPrime := hq.1.1
  have hp : (p : Iwasawa p T) ∈ q := hq.1.2 (Ideal.subset_span (by simp))
  have hdq : d ∈ q := hq.1.2 (Ideal.subset_span (by simp))
  have h₁ := mem_of_aeval_mem hprime hp (K.param_mem i) (hF.coeff_natDegree ▸ isUnit_one)
    (q.mem_of_dvd hd hdq)
  have h₂ := mem_of_aeval_mem hprime hp (K.param_mem i') (hF'.coeff_natDegree ▸ isUnit_one)
    (q.mem_of_dvd hd' hdq)
  have upper : q.height ≤ 2 :=
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.toFinite _) hq).trans
      (by exact_mod_cast (Set.ncard_insert_le _ _).trans (by simp))
  let J (s : Set (Fin K.rank)) := Ideal.span (insert (p : Iwasawa p T) (K.param '' s))
  have hJ (s) : (J s).IsPrime := K.isBasis.isPrime_span_insert_image K.span_param s
  have l₀ : ⊥ < J ∅ := bot_lt_iff_ne_bot.2 (by simp [J, (Fact.out : p.Prime).ne_zero])
  have l₁ : J ∅ < J {i} := SetLike.lt_iff_le_and_exists.2 ⟨Ideal.span_mono (by simp), K.param i,
    Ideal.subset_span (by simp), K.isBasis.notMem_span_insert_image K.span_param (by simp)⟩
  have l₂ : J {i} < q := SetLike.lt_iff_le_and_exists.2
    ⟨Ideal.span_le.2 (by simp [Set.insert_subset_iff, hp, h₁]), K.param i', h₂,
      K.isBasis.notMem_span_insert_image K.span_param (by simpa using hi.symm)⟩
  have lower : (0 : ℕ∞) + 1 + 1 + 1 ≤ q.height := by
    grw [← Ideal.height_add_one_le_of_lt_of_isPrime l₂, ← Ideal.height_add_one_le_of_lt_of_isPrime l₁,
      ← Ideal.height_add_one_le_of_lt_of_isPrime l₀, Ideal.height_bot]
  exact absurd (lower.trans upper) (by decide)

theorem exists_coprime_pair (K₀ : Crowell p T₀) {j : T →ₜ* T₀} (hj : j.toMonoidHom.range.index ≠ 0) :
    ∃ t t' : T, ∀ F F' : ℤ_[p][X], F.Monic → F'.Monic →
      IsRelPrime (aeval (Iwasawa.of p (j t)) F) (aeval (Iwasawa.of p (j t')) F') := by
  have := K₀.four_le
  choose t ht using fun i => j.toMonoidHom.range.pow_index_mem (K₀.basis i)
  have key (i) (F : ℤ_[p][X]) (hF : F.Monic) :
      ∃ F₁ : ℤ_[p][X], F₁.Monic ∧ aeval (Iwasawa.of p (j (t i))) F = aeval (K₀.param i) F₁ := by
    refine ⟨F.comp ((X + C 1) ^ j.toMonoidHom.range.index), hF.comp ((monic_X_add_C 1).pow _) ?_, ?_⟩
    · rwa [natDegree_pow, natDegree_X_add_C, mul_one]
    · rw [aeval_comp, show j (t i) = _ from ht i]
      simp [Crowell.param]
  refine ⟨t ⟨0, by omega⟩, t ⟨1, by omega⟩, fun F F' hF hF' => ?_⟩
  obtain ⟨F₁, h₁, e₁⟩ := key ⟨0, by omega⟩ F hF
  obtain ⟨F₂, h₂, e₂⟩ := key ⟨1, by omega⟩ F' hF'
  rw [e₁, e₂]
  exact isRelPrime_aeval K₀ (by simp) h₁ h₂

theorem exists_coprime_annihilators {K : Crowell p T} {K₀ : Crowell p T₀} {j : T →ₜ* T₀}
    (f : K.Transition K₀ j) (hj : j.toMonoidHom.range.index ≠ 0) :
    ∃ a b : Iwasawa p T, IsRelPrime (Iwasawa.map p j a) (Iwasawa.map p j b) ∧
      (∀ w, ∃ v, f.hom v = Iwasawa.map p j a • w) ∧ ∀ w, ∃ v, f.hom v = Iwasawa.map p j b • w := by
  have := f.finite
  have key (t : T) : ∃ F : ℤ_[p][X], F.Monic ∧
      ∀ w, ∃ v, f.hom v = aeval (Iwasawa.of p (j t)) F • w := by
    let A : Module.End ℤ_[p] (K₀.module ⧸ LinearMap.range f.hom) :=
      Submodule.mapQ _ _ (Algebra.lsmul ℤ_[p] ℤ_[p] K₀.module (Iwasawa.of p (j t))) (by
        rintro _ ⟨v, rfl⟩
        exact ⟨Iwasawa.of p t • v, by rw [f.semilinear, Iwasawa.map_of]; rfl⟩)
    have hA (F : ℤ_[p][X]) (w : K₀.module) : aeval A F (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (aeval (Iwasawa.of p (j t)) F • w) := by
      induction F using Polynomial.induction_on generalizing w with
      | C c => simp
      | add F F' h h' => simp [h, h', add_smul]
      | monomial n c h =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, mul_smul, ← h]
        rfl
    obtain ⟨F, hF, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ_[p] A
    exact ⟨F, hF, fun w => (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom)).1
      (by rw [← hA, h]; rfl)⟩
  obtain ⟨t, t', h⟩ := exists_coprime_pair K₀ hj
  obtain ⟨F, hF, e⟩ := key t
  obtain ⟨F', hF', e'⟩ := key t'
  refine ⟨aeval (Iwasawa.of p t) F, aeval (Iwasawa.of p t') F', ?_⟩
  simp only [← aeval_algHom_apply, Iwasawa.map_of]
  exact ⟨h F F' hF hF', e, e'⟩

theorem eq_of_isRelPrime {K : Crowell p T} {a b : Iwasawa p T} (h : IsRelPrime a b) {v w : K.module}
    (ha : a • v = a • w) (hb : b • v = b • w) : v = w := by
  have := K.isFree
  rcases h.ne_zero_or_ne_zero with h | h
  exacts [smul_right_injective _ h ha, smul_right_injective _ h hb]

end Lifts

end MainClauses.AnabelianReciprocity.Tower

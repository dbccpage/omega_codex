import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.EigenspaceProjection

noncomputable section

open Classical Finset

namespace PadicSections.G.ThetaNormalForm

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation PadicSections.G.TranslationProjectors

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Gd (T : ThetaVarietyData K Ω) (a : ℕ) (d : T.M) (q : Ω) (X : T.M) : Ω :=
  T.ϑ (a • X + d) / (q * T.χx (a • d) X)

def IsNormalFormTerm (p : ℕ) (T : ThetaVarietyData K Ω) (a : ℕ) (t : Ω × T.M × Ω) : Prop :=
  (∃ N, ¬ p ∣ N ∧ t.1 ^ N = 1) ∧ IsNormalisingRoot p T t.2.1 t.2.2 ∧ a • t.2.1 ∈ T.Λ

def IsSumOfNormalisedTranslates (p : ℕ) (T : ThetaVarietyData K Ω) (a : ℕ) (f : T.M → Ω) : Prop :=
  ∃ L : List (Ω × T.M × Ω), (∀ t ∈ L, IsNormalFormTerm p T a t) ∧
    ∀ X, f X = (L.map fun t => t.1 * Gd T a t.2.1 t.2.2 X).sum

theorem NF_add {p : ℕ} {T : ThetaVarietyData K Ω} {a : ℕ} {f g : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f) (hg : IsSumOfNormalisedTranslates p T a g) :
    IsSumOfNormalisedTranslates p T a (f + g) := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨L', hL', hg⟩ := hg
  refine ⟨L ++ L', fun t ht => ?_, fun X => ?_⟩
  · rcases List.mem_append.mp ht with h | h
    · exact hL t h
    · exact hL' t h
  · simp [hf, hg]

theorem NF_zero {p : ℕ} {T : ThetaVarietyData K Ω} {a : ℕ} : IsSumOfNormalisedTranslates p T a 0 :=
  ⟨[], by simp, fun X => by simp⟩

theorem NF_smul {p : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} {a : ℕ} {f : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f)
    {ζ : Ω} {N : ℕ} (hN : ¬ p ∣ N) (hζ : ζ ^ N = 1) : IsSumOfNormalisedTranslates p T a (ζ • f) := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨L.map fun t => (ζ * t.1, t.2), fun t ht => ?_, fun X => ?_⟩
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨N', hN', hζ'⟩, h2, h3⟩ := hL t0 ht0
    refine ⟨⟨N * N', fun hd => (hp.dvd_mul.mp hd).elim hN hN', ?_⟩, h2, h3⟩
    rw [mul_pow, pow_mul, hζ, one_pow, one_mul, mul_comm, pow_mul, hζ', one_pow]
  · simp only [Pi.smul_apply, smul_eq_mul, hf X, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [Function.comp, mul_assoc]

theorem NF_sum {p : ℕ} {T : ThetaVarietyData K Ω} {a : ℕ} {ι : Type} (s : Finset ι) (f : ι → T.M → Ω)
    (hf : ∀ i ∈ s, IsSumOfNormalisedTranslates p T a (f i)) : IsSumOfNormalisedTranslates p T a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using NF_zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact NF_add (hf i (mem_insert_self i s)) (ih fun j hj => hf j (mem_insert_of_mem hj))

variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

omit hT in
theorem Tw_sq_Gd {a : ℕ} {w d : T.M} {qw q : Ω} (hw : (a ^ 2) • w ∈ T.Λ) (hd : a • d ∈ T.Λ) :
    NormalisedTranslation T (a ^ 2) w qw (Gd T a d q) = Gd T a (a • w + d) (qw ^ (a ^ 2) * q * T.χx (a • d) w) := by
  funext X
  have e : a • (a • w + d) = (a ^ 2) • w + a • d := by rw [smul_add, smul_smul, sq]
  simp only [Tw_apply, Gd]
  rw [e, χx_add_left T hw hd, χx_add_right T hd, smul_add, add_assoc]
  rw [div_div]
  congr 1
  ring

theorem NF_Tw (hp : p.Prime) {a : ℕ} {w : T.M} {qw : Ω} (hw : (a ^ 2) • w ∈ T.Λ)
    (hqw : IsNormalisingRoot p T w qw) {f : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f) : IsSumOfNormalisedTranslates p T a (NormalisedTranslation T (a ^ 2) w qw f) := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨L.map fun t => (t.1, a • w + t.2.1, qw ^ (a ^ 2) * t.2.2 * T.χx (a • t.2.1) w),
    fun t ht => ?_, fun X => ?_⟩
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1, h2, h3⟩ := hL t0 ht0
    refine ⟨h1, isNormalisingRoot_smul_add hT hp a w t0.2.1 qw t0.2.2 hqw h2 h3, ?_⟩
    show a • (a • w + t0.2.1) ∈ T.Λ
    rw [smul_add, smul_smul, ← sq]
    exact T.Λ.add_mem hw h3
  · have hf' : f = fun X => (L.map fun t => t.1 * Gd T a t.2.1 t.2.2 X).sum := funext hf
    rw [hf']
    simp only [Tw_apply, List.map_map]
    rw [div_eq_mul_inv, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨-, -, h3⟩ := hL t ht
    have := congrFun (Tw_sq_Gd (T := T) (q := t.2.2) (qw := qw) hw h3) X
    simp only [Tw_apply] at this
    simp only [Function.comp]
    rw [mul_assoc, ← div_eq_mul_inv, this]

theorem NF_pow (hp : p.Prime) {a : ℕ} {w : T.M} {qw : Ω} (hw : (a ^ 2) • w ∈ T.Λ)
    (hqw : IsNormalisingRoot p T w qw) {f : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f) (j : ℕ) :
    IsSumOfNormalisedTranslates p T a ((NormalisedTranslation T (a ^ 2) w qw ^ j) f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact NF_Tw hT hp hw hqw ih

theorem isSumOfNormalisedTranslates_eigenProjection (hp : p.Prime) {a : ℕ} {w : T.M} {qw : Ω} (hw : (a ^ 2) • w ∈ T.Λ)
    (hqw : IsNormalisingRoot p T w qw) {f : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f) {N : ℕ} (hN : ¬ p ∣ N) {ζ : Ω}
    (hζ : ζ ^ N = 1) : IsSumOfNormalisedTranslates p T a (EigenspaceProjector₃ (NormalisedTranslation T (a ^ 2) w qw) N ζ f) := by
  unfold EigenspaceProjector₃
  refine NF_sum _ _ fun j _ => NF_smul hp (NF_pow hT hp hw hqw hf j) (N := N) hN ?_
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ, inv_one, one_pow]

theorem NF_base (hp : p.Prime) (a : ℕ) : IsSumOfNormalisedTranslates p T a fun X => T.ϑ (a • X) := by
  refine ⟨[(1, 0, 1)], fun t ht => ?_, fun X => ?_⟩
  · simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨⟨1, hp.not_dvd_one, one_pow _⟩, ⟨1, hp.not_dvd_one, by simp, ?_⟩, by simp⟩
    rw [one_smul, thetaMultiplier_of_mem_lattice T T.Λ.zero_mem]
    have : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
    rw [this, c_zero hT]; simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, Gd,
      smul_zero, add_zero, one_mul]
    rw [χx_mem T T.Λ.zero_mem]
    have : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
    rw [this]
    simp [chU]

end PadicSections.G.ThetaNormalForm

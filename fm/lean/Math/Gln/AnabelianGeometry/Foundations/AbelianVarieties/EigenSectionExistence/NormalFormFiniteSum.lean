import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.TranslationPreservesSections

noncomputable section

open Classical Finset

namespace PadicSections.G.TranslationCommutation

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation PadicSections.G.TranslationProjectors
  PadicSections.G.ThetaNormalForm PadicSections.G.TranslationPreservesSections

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem Tw_pow_comm (T : ThetaVarietyData K Ω) (ν : ℕ) {A B : T.M} (hA : ν • A ∈ T.Λ) (hB : ν • B ∈ T.Λ)
    (hee : T.χx (ν • A) B = T.χx (ν • B) A) (qA qB : Ω) (j : ℕ) (f : T.M → Ω) :
    NormalisedTranslation T ν A qA ((NormalisedTranslation T ν B qB ^ j) f) = (NormalisedTranslation T ν B qB ^ j) (NormalisedTranslation T ν A qA f) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, Tw_comm T ν hA hB hee, ih]

theorem normalisedTranslation_eigenProjection_comm (T : ThetaVarietyData K Ω) (ν : ℕ) {A B : T.M} (hA : ν • A ∈ T.Λ) (hB : ν • B ∈ T.Λ)
    (hee : T.χx (ν • A) B = T.χx (ν • B) A) (qA qB : Ω) (N : ℕ) (ζ : Ω) (f : T.M → Ω) :
    NormalisedTranslation T ν A qA (EigenspaceProjector₃ (NormalisedTranslation T ν B qB) N ζ f) = EigenspaceProjector₃ (NormalisedTranslation T ν B qB) N ζ (NormalisedTranslation T ν A qA f) := by
  unfold EigenspaceProjector₃
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, Tw_pow_comm T ν hA hB hee]

theorem eigenProjection_smul {V : Type} [AddCommGroup V] [Module Ω V] (U : Module.End Ω V) (N : ℕ) (ζ c : Ω)
    (v : V) : EigenspaceProjector₃ U N ζ (c • v) = c • EigenspaceProjector₃ U N ζ v := by
  unfold EigenspaceProjector₃
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm]

theorem Tr_eq_Tw (T : ThetaVarietyData K Ω) (ν : ℕ) (w : T.M) {qw : Ω} (hq : qw ≠ 0) (f : T.M → Ω) :
    T.Tr ν w f = (qw ^ ν) • NormalisedTranslation T ν w qw f := by
  funext X
  simp only [ThetaVarietyData.Tr, Tw_apply, Pi.smul_apply, smul_eq_mul]
  have := pow_ne_zero ν hq
  field_simp

theorem Tr_add_lam (T : ThetaVarietyData K Ω) {ν : ℕ} {w y : T.M} (hw : ν • w ∈ T.Λ) (hy : y ∈ T.Λ)
    {f : T.M → Ω} (hf : SatisfiesTranslationLaw T ν f) :
    T.Tr ν (w + y) f = (T.cx y ^ ν * T.χx y (ν • w)) • T.Tr ν w f := by
  funext X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  rw [← add_assoc, hf (X + w) y hy, smul_add, χx_add_right T hy, smul_add,
    χx_add_left T hw (T.Λ.nsmul_mem hy ν), χx_nsmul_left T hy, ← χx_nsmul_right T hy]
  have h1 := χx_ne T (ν • w) X
  have h2 := χx_ne T y (ν • X)
  field_simp

theorem fin_of_NF {p : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} {a : ℕ} {f : T.M → Ω} (hf : IsSumOfNormalisedTranslates p T a f) :
    ∃ (r N : ℕ) (ζ : Fin r → Ω) (d : Fin r → T.M) (q : Fin r → Ω),
      ¬ p ∣ N ∧ (∀ i, ζ i ^ N = 1) ∧ (∀ i, IsNormalisingRoot p T (d i) (q i)) ∧ (∀ i, a • d i ∈ T.Λ) ∧
      ∀ X, f X = ∑ i, ζ i * T.ϑ (a • X + d i) / (q i * T.χx (a • d i) X) := by
  obtain ⟨L, hL, hfL⟩ := hf
  have key : ∀ L : List (Ω × T.M × Ω), (∀ t ∈ L, IsNormalFormTerm p T a t) →
      ∃ (r N : ℕ) (ζ : Fin r → Ω) (d : Fin r → T.M) (q : Fin r → Ω),
        ¬ p ∣ N ∧ (∀ i, ζ i ^ N = 1) ∧ (∀ i, IsNormalisingRoot p T (d i) (q i)) ∧ (∀ i, a • d i ∈ T.Λ) ∧
        ∀ X, (L.map fun t => t.1 * Gd T a t.2.1 t.2.2 X).sum =
          ∑ i, ζ i * T.ϑ (a • X + d i) / (q i * T.χx (a • d i) X) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨0, 1, Fin.elim0, Fin.elim0, Fin.elim0, hp.not_dvd_one, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun X => by simp⟩
    | cons t L ih =>
      intro hL
      obtain ⟨r, N, ζ, d, q, hN, hζ, hq, hd, hs⟩ := ih fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')
      obtain ⟨⟨N', hN', hζ'⟩, hq', hd'⟩ := hL t (List.mem_cons_self)
      refine ⟨r + 1, N * N', Fin.cons t.1 ζ, Fin.cons t.2.1 d, Fin.cons t.2.2 q,
        fun hdv => (hp.dvd_mul.mp hdv).elim hN hN', fun i => ?_, fun i => ?_, fun i => ?_,
        fun X => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]; rw [mul_comm, pow_mul, hζ', one_pow]
        · simp only [Fin.cons_succ]; rw [pow_mul, hζ, one_pow]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hq'
        · simpa using hq i
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hd'
        · simpa using hd i
      · rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, hs X]
        simp only [Fin.cons_zero, Fin.cons_succ, Gd]
        congr 1
        ring
  obtain ⟨r, N, ζ, d, q, hN, hζ, hq, hd, hs⟩ := key L hL
  exact ⟨r, N, ζ, d, q, hN, hζ, hq, hd, fun X => by rw [hfL X, hs X]⟩

end PadicSections.G.TranslationCommutation

import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.ChartPoints
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Centre
noncomputable section
open Classical Filter PadicSections.B IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.SpecializationResidueSurjectivity
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCommonPoints SpecializationCoordinateChart LocalSystemEquidistribution HE
theorem act_iff {K : Type} [Field K] (h : GK K) (w₀ w₁ : ValuationSubring (Cl K)) : act h w₁ = w₀ ↔ ∀ x, h x ∈ w₀ ↔ x ∈ w₁ := by
  refine ⟨fun e x => ?_, fun H => ValuationSubring.ext _ _ fun y => ?_⟩
  · rw [← e]
    show h.symm (h x) ∈ w₁ ↔ x ∈ w₁
    rw [AlgEquiv.symm_apply_apply]
  · show h.symm y ∈ w₁ ↔ y ∈ w₀
    rw [← H, AlgEquiv.apply_symm_apply]
theorem under {L M : Type} [Field L] [Field M] [Algebra L M] [IsAlgClosure L M] (w : ValuationSubring M) (G V : ValuationSubring L)
    (hG : ∀ a, algebraMap L M a ∈ w ↔ a ∈ G) (hV : V ≤ G) : ∃ O : ValuationSubring M, O ≤ w ∧ ∀ a, algebraMap L M a ∈ O ↔ a ∈ V := by
  have hres : ∀ a : G, residue G a = 0 ↔ G.valuation a.1 < 1 := fun a => by
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  obtain ⟨s, -, hs, e⟩ := SpecializationValuationComparison.ext (A' := AlgebraicClosure (ResidueField G)) w G hG (residue G) residue_surjective hres
  obtain ⟨W, hW⟩ := SpecializationValuationComparison.img (residue G) residue_surjective hres V hV
  obtain ⟨W', hW'⟩ := SpecializationValuationComparison.ext_ex (algebraMap _ (AlgebraicClosure (ResidueField G))) W
  obtain ⟨O, hO, h⟩ := SpecializationValuationComparison.pre s hs W'
  refine ⟨O, hO, fun a => ?_⟩
  by_cases ha : a ∈ G
  · rw [h ⟨_, (hG a).2 ha⟩, e ⟨a, ha⟩, hW', ← hW]
  · exact ⟨fun h => absurd ((hG a).1 (hO h)) ha, fun h => absurd (hV h) ha⟩
theorem exists_algEquiv_conj_valuationSubring_le {L M : Type} [Field L] [Field M] [Algebra L M] [IsAlgClosure L M] {w O O' : ValuationSubring M} (h : O ≤ w) (h' : O' ≤ w)
    (e : ∀ a, algebraMap L M a ∈ O ↔ algebraMap L M a ∈ O') : ∃ n : M ≃ₐ[L] M, (∀ a, n a ∈ w ↔ a ∈ w) ∧ ∀ a, n a ∈ O ↔ a ∈ O' := by
  obtain ⟨n, hn⟩ := SpecializationValuationComparison.conj O O' e
  have h1 : O' ≤ w.comap (n : M →+* M) := fun a ha => h ((hn a).2 ha)
  have h2 : ∀ a, algebraMap L M a ∈ w.comap (n : M →+* M) ↔ algebraMap L M a ∈ w := fun a => by
    change n _ ∈ w ↔ _; rw [n.commutes]
  have : w.comap (n : M →+* M) = w := by
    rcases (O'.linearOrderOverring).le_total ⟨_, h1⟩ ⟨w, h'⟩ with a | a
    exacts [SpecializationValuationComparison.inc _ _ a h2, (SpecializationValuationComparison.inc _ _ a fun x => (h2 x).symm).symm]
  exact ⟨n, fun a => SetLike.ext_iff.1 this a, hn⟩
theorem frob {Ω N R σ : Type} [CommRing Ω] [CommRing N] [CommRing R] (p n : ℕ) [ExpChar Ω p] [ExpChar N p] (k : Ω →+* R) (Φ : R →+* N) (f : Ω →+* N)
    (hf : ∀ c, Φ (k c) = f c) (Q : σ → R) (v : σ → N) (hv : ∀ i, Φ (Q i) = v i ^ p ^ n) (P : MvPolynomial σ Ω) :
    Φ (MvPolynomial.eval₂ (k.comp (iterateFrobenius Ω p n)) Q P) = MvPolynomial.eval₂ f v P ^ p ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hf, iterateFrobenius_def]
  | add a b ha hb => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, ha, hb, add_pow_expChar_pow]
  | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, map_mul, ha, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv, mul_pow]
theorem root_lt {N : Type} [Field N] (p n : ℕ) [ExpChar N p] (V : ValuationSubring N) {a b : N} (h : V.valuation (a ^ p ^ n - b ^ p ^ n) < 1) :
    V.valuation (a - b) < 1 := by
  rwa [← sub_pow_expChar_pow, map_pow, pow_lt_one_iff (expChar_pow_pos N p n).ne'] at h
theorem lt_trans' {N : Type} [Field N] {V : ValuationSubring N} {a b c : N} (h : V.valuation (a - b) < 1) (h' : V.valuation (b - c) < 1) :
    V.valuation (a - c) < 1 := by simpa using Valuation.map_add_lt _ h h'
theorem lt_symm {N : Type} [Field N] {V : ValuationSubring N} {a b : N} (h : V.valuation (a - b) < 1) : V.valuation (b - a) < 1 := by
  rwa [Valuation.map_sub_swap]
theorem mem_of_lt {N : Type} [Field N] {V : ValuationSubring N} {a b : N} (h : V.valuation (a - b) < 1) (hb : b ∈ V) : a ∈ V := by
  simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 h.le) hb
theorem lt_mul {N : Type} [Field N] {V : ValuationSubring N} {a b c d : N} (h : V.valuation (a - b) < 1) (h' : V.valuation (c - d) < 1) (hb : b ∈ V) (hd : d ∈ V) :
    V.valuation (a * c - b * d) < 1 := by
  rw [show a * c - b * d = (a - b) * c + (c - d) * b by ring]
  refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
  exacts [mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 (mem_of_lt h' hd)), mul_lt_one_of_lt_of_le h' ((V.valuation_le_one_iff _).2 hb)]
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B]
theorem exists_map_eq_of_monic_eval_eq_zero (ph : Ab A →+* kb) (c : kb) (n : ℕ) : ∀ P : Polynomial (Ab A), P.natDegree = n → P.Monic → P.eval₂ ph c = 0 → ∃ r, ph r = c := by
  induction n with
  | zero => intro P h hP e; rw [Polynomial.eq_one_of_monic_natDegree_zero hP h] at e; simp at e
  | succ n ih =>
    intro P h hP e
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap (Ab A) (FractionFieldClosure A)) Subtype.val_injective P
      (by rw [Polynomial.degree_eq_natDegree hP.ne_zero, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hi : IsIntegral A r := isIntegral_trans (A := Ab A) r ⟨P, hP, hr⟩
    have h0 : P.IsRoot ⟨r, hi⟩ := by
      apply Subtype.val_injective
      exact (Polynomial.eval₂_at_apply (algebraMap (Ab A) (FractionFieldClosure A)) ⟨r, hi⟩).symm.trans hr
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h0
    have hQ := (Polynomial.monic_X_sub_C _).of_mul_monic_left hP
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul hQ, Polynomial.natDegree_X_sub_C] at h
    rw [Polynomial.eval₂_mul, mul_eq_zero] at e
    exact e.elim (fun e => ⟨⟨r, hi⟩, (sub_eq_zero.1 (by simpa using e)).symm⟩) (ih Q (by omega) hQ)
theorem onto [Algebra.IsAlgebraic ka kb] (ph : Ab A →+* kb) (h : ∀ r, ph (algebraMap A _ (algebraMap ka A r)) = algebraMap ka kb r) : Function.Surjective ph := fun c => by
  obtain ⟨P, hP, e⟩ := Algebra.IsIntegral.isIntegral (R := ka) c
  refine exists_map_eq_of_monic_eval_eq_zero ph c _ (P.map ((algebraMap A _).comp (algebraMap ka A))) rfl (hP.map _) ?_
  rw [Polynomial.eval₂_map, ← e]; congr 1; exact RingHom.ext h
end PadicSections.G.FunctionFieldLanglands.SpecializationResidueSurjectivity

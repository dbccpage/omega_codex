import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.SameValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.ValuationExtensionConjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
noncomputable section
open Classical Polynomial IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.SpecializationValuationComparison
theorem lt_iff {K : Type} [Field K] (W : ValuationSubring K) (z : K) : W.valuation z < 1 ↔ (z = 0 ∨ z⁻¹ ∉ W) := by
  rw [← ValuationSubring.mem_nonunits_iff]; exact ValConjTrans.nonunits_iff' W
theorem eq_iff {K : Type} [Field K] (W : ValuationSubring K) (z : K) : W.valuation z = 1 ↔ (z ∈ W ∧ ¬ W.valuation z < 1) := by
  rw [← W.valuation_le_one_iff]; exact ⟨fun h => ⟨h.le, by simp [h]⟩, fun h => le_antisymm h.1 (not_lt.1 h.2)⟩
theorem lt_of {K M : Type} [Field K] [Field M] (f : K →+* M) {V : ValuationSubring K} {W : ValuationSubring M}
    (h : ∀ a, f a ∈ W ↔ a ∈ V) (z : K) : W.valuation (f z) < 1 ↔ V.valuation z < 1 := by
  rw [lt_iff, lt_iff, ← map_inv₀, h, _root_.map_eq_zero]
theorem eq_of {K M : Type} [Field K] [Field M] (f : K →+* M) {V : ValuationSubring K} {W : ValuationSubring M}
    (h : ∀ a, f a ∈ W ↔ a ∈ V) (z : K) : W.valuation (f z) = 1 ↔ V.valuation z = 1 := by
  rw [eq_iff, eq_iff, h, lt_of f h]
theorem lt_mono {K : Type} [Field K] {V W : ValuationSubring K} (h : V ≤ W) {z : K} (hz : W.valuation z < 1) : V.valuation z < 1 := by
  rw [lt_iff] at *; exact hz.imp id fun a b => a (h b)
theorem pow_mem_iff {K : Type} [Field K] (W : ValuationSubring K) (z : K) {n : ℕ} (hn : n ≠ 0) : z ^ n ∈ W ↔ z ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hn]
theorem ext_ex {K M : Type} [Field K] [Field M] (f : K →+* M) (V : ValuationSubring K) :
    ∃ W : ValuationSubring M, ∀ a, f a ∈ W ↔ a ∈ V := by
  obtain ⟨w, rfl⟩ := FiniteSupportSections.facInDExt_holds K M f V
  exact ⟨w, fun a => Iff.rfl⟩
section
variable {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosure L A]
theorem gal : IsGalois (perfectClosure L A) A := by
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed L
  haveI : Algebra.IsAlgebraic (perfectClosure L A) A := Algebra.IsAlgebraic.tower_top (K := L) _
  haveI : IsAlgClosure (perfectClosure L A) A := ⟨inferInstance, inferInstance⟩
  exact {}
theorem perf (y : perfectClosure L A) : ∃ (n : ℕ) (x : L), algebraMap L A x = (y : A) ^ ringExpChar L ^ n := by
  obtain ⟨n, x, hx⟩ := mem_perfectClosure_iff.1 y.2
  exact ⟨n, x, hx⟩
theorem conj (W₁ W₂ : ValuationSubring A) (h : ∀ x : L, algebraMap L A x ∈ W₁ ↔ algebraMap L A x ∈ W₂) :
    ∃ ρ : A ≃ₐ[L] A, ∀ b, ρ b ∈ W₁ ↔ b ∈ W₂ := by
  haveI := gal (L := L) (A := A)
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := perfectClosure L A) W₁ W₂ (by
    ext y
    obtain ⟨n, x, hx⟩ := perf y
    have hn : ringExpChar L ^ n ≠ 0 := (expChar_pow_pos L _ n).ne'
    change (y : A) ∈ W₁ ↔ (y : A) ∈ W₂
    rw [← pow_mem_iff W₁ _ hn, ← pow_mem_iff W₂ _ hn, ← hx, h])
  exact ⟨ρ.restrictScalars L, hρ⟩
theorem loc {K Ω : Type} [Field K] [Field Ω] {W : ValuationSubring K} (r : W →+* Ω) (hr : ∀ a, r a = 0 ↔ W.valuation a.1 < 1) :
    IsLocalHom r := ⟨fun a ha => by
  rw [W.valuation_eq_one_iff, eq_iff]; exact ⟨a.2, fun h => ha.ne_zero ((hr a).2 h)⟩⟩
theorem surj {Ω : Type} [Field Ω] (W : ValuationSubring A) (π₁ π₂ : W →+* Ω) (h1 : ∀ a, π₁ a = 0 ↔ W.valuation a.1 < 1)
    (h2 : ∀ a, π₂ a = 0 ↔ W.valuation a.1 < 1) (h : ∀ (x : L) (hx : algebraMap L A x ∈ W), π₁ ⟨_, hx⟩ = π₂ ⟨_, hx⟩) :
    ∃ g : A ≃ₐ[L] A, (∀ x, g x ∈ W ↔ x ∈ W) ∧ ∀ (x : W) (h' : g x ∈ W), π₂ ⟨g x, h'⟩ = π₁ x := by
  haveI := gal (L := L) (A := A)
  haveI := loc π₁ h1
  haveI := loc π₂ h2
  obtain ⟨g, hg, hg'⟩ := HR.exists_algEquiv_stabilizer_conj_residue_maps (perfectClosure L A) A Ω W π₁ π₂ (by
    rintro a ha ⟨-, y, rfl⟩
    obtain ⟨n, x, hx⟩ := perf y
    have hx' : algebraMap L A x ∈ W := hx ▸ pow_mem ha _
    have e : (⟨_, hx'⟩ : W) = (⟨_, ha⟩ : W) ^ ringExpChar L ^ n := Subtype.ext hx
    have h3 := h x hx'
    rw [e, map_pow, map_pow] at h3
    rcases (inferInstance : ExpChar L (ringExpChar L)) |> fun i => expChar_is_prime_or_one L (ringExpChar L) with hp | hp
    · haveI : CharP L (ringExpChar L) := by
        generalize_proofs
        have i : ExpChar L (ringExpChar L) := inferInstance
        generalize ringExpChar L = q at *
        cases i with
        | zero => exact absurd hp Nat.not_prime_one
        | prime => assumption
      have h0 : ((ringExpChar L : ℕ) : Ω) = 0 := by
        rw [← map_natCast π₁, show ((ringExpChar L : ℕ) : W) = 0 from Subtype.ext (by
          have : ((ringExpChar L : ℕ) : A) = 0 := by rw [← map_natCast (algebraMap L A), CharP.cast_eq_zero, map_zero]
          simpa using this), map_zero]
      haveI := Fact.mk hp
      haveI : CharP Ω (ringExpChar L) := (CharP.charP_iff_prime_eq_zero hp).2 h0
      rw [← sub_eq_zero, ← sub_pow_char_pow] at h3
      exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 h3)
    · simpa [hp] using h3)
  exact ⟨g.restrictScalars L, fun x => (hg x).symm, fun x h' => hg' x x.2 h'⟩
theorem inc (W₁ W₂ : ValuationSubring A) (hle : W₁ ≤ W₂) (h : ∀ x : L, algebraMap L A x ∈ W₁ ↔ algebraMap L A x ∈ W₂) : W₁ = W₂ := by
  obtain ⟨ρ, hρ⟩ := conj W₁ W₂ h
  refine le_antisymm hle fun x hx => ?_
  have h1 : ∀ n, (ρ ^ (n + 1)) x ∈ W₁ := by
    intro n
    induction n with
    | zero => simpa using (hρ x).2 hx
    | succ n ih => rw [pow_succ']; exact (hρ _).2 (hle ih)
  have hint : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hf : (Set.range fun n : ℕ => (ρ ^ n) x).Finite :=
    ((minpoly L x).rootSet_finite A).subset (by
      rintro _ ⟨n, rfl⟩
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero hint, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
  obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo (f := fun n : ℕ => (ρ ^ n) x) (fun n _ => Set.mem_range_self n) hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  simp only [add_assoc, pow_add ρ m, AlgEquiv.mul_apply] at e
  rw [(ρ ^ m).injective e]; exact h1 k
theorem alg (u : ValuationSubring A) (V : ValuationSubring L) (hV : ∀ a, algebraMap L A a ∈ u ↔ a ∈ V) (x : A) :
    ∃ (P : V[X]) (j : ℕ), P.coeff j = 1 ∧ P.eval₂ ((algebraMap L A).comp V.subtype) x = 0 := by
  set f := minpoly L x with hf
  have hint : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.2 (minpoly.ne_zero hint)
  obtain ⟨j, hj, hmax⟩ := f.support.exists_max_image (fun i => V.valuation (f.coeff i)) hsupp
  set c := f.coeff j
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.1 hj
  set g := C c⁻¹ * f with hg
  have hgc : ∀ i, g.coeff i ∈ V := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, hg, coeff_C_mul, map_mul, map_inv₀]
    by_cases hi : f.coeff i = 0
    · rw [hi, map_zero, mul_zero]; exact zero_le
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc0)), mul_one]
      exact hmax i (Polynomial.mem_support_iff.2 hi)
  obtain ⟨P, hP⟩ : g ∈ Polynomial.lifts V.subtype := (lifts_iff_coeff_lifts g).2 fun i => ⟨⟨_, hgc i⟩, rfl⟩
  have hP' : P.map V.subtype = g := hP
  refine ⟨P, j, Subtype.ext ?_, ?_⟩
  · have := congrArg (fun Q => Q.coeff j) hP'
    simp only [coeff_map] at this
    exact this.trans (by simp [hg, c, hc0])
  · rw [← eval₂_map, hP', ← aeval_def, hg, map_mul, hf, minpoly.aeval, mul_zero]
theorem ext {T' A' : Type} [Field T'] [Field A'] [Algebra T' A'] [IsAlgClosure T' A'] (w : ValuationSubring A) (V : ValuationSubring L)
    (hV : ∀ a, algebraMap L A a ∈ w ↔ a ∈ V) (r : V →+* T') (hs : Function.Surjective r) (hr : ∀ a, r a = 0 ↔ V.valuation a.1 < 1) :
    ∃ s : w →+* A', Function.Surjective s ∧ (∀ a, s a = 0 ↔ w.valuation a.1 < 1) ∧
      ∀ (a : V) (h : algebraMap L A a ∈ w), s ⟨_, h⟩ = algebraMap T' A' (r a) := by
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed L
  let ι : V →+* w := (algebraMap L A).restrict V w (fun x hx => (hV x).2 hx)
  have hres : ∀ a : w, residue w a = 0 ↔ w.valuation a.1 < 1 := fun a => by
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  let φ : T' →+* ResidueField w := r.liftOfSurjective hs ⟨(residue w).comp ι, fun a ha =>
    (hres _).2 ((lt_of _ hV _).2 ((hr a).1 ha))⟩
  have hφ : ∀ a, φ (r a) = residue w (ι a) := fun a => r.liftOfRightInverse_comp_apply _ _ _ a
  letI := φ.toAlgebra
  haveI : IsAlgClosure T' (ResidueField w) := ⟨GrdNineADropBasic_res_algClosed w, ⟨fun y => by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨P, j, hj, hP⟩ := alg w V hV x
    refine ⟨P.map r, fun h => by simpa [hj] using congrArg (fun Q => Q.coeff j) h, ?_⟩
    have h1 : P.eval₂ ι x = 0 := by
      apply w.subtype_injective; rw [hom_eval₂, map_zero]; exact hP
    rw [aeval_def, eval₂_map, show (algebraMap T' (ResidueField w)).comp r = (residue w).comp ι from RingHom.ext hφ,
      ← hom_eval₂, h1, map_zero]⟩⟩
  let e := IsAlgClosure.equiv T' (ResidueField w) A'
  refine ⟨(e : ResidueField w →+* A').comp (residue w), e.surjective.comp residue_surjective, fun a => ?_, fun a h => ?_⟩
  · rw [← hres]; simp
  · rw [← e.commutes]; exact congrArg e (hφ a).symm
end
section
variable {M A' : Type} [Field M] [Field A'] {w : ValuationSubring M} (r : w →+* A') (hs : Function.Surjective r)
  (hr : ∀ a, r a = 0 ↔ w.valuation a.1 < 1)
include hr
theorem inv_res (a : w) (h : r a ≠ 0) : ∃ h' : (a : M)⁻¹ ∈ w, r ⟨_, h'⟩ = (r a)⁻¹ := by
  have h1 := mt (hr a).2 h
  rw [lt_iff, not_or, not_not] at h1
  refine ⟨h1.2, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_one r]; congr 1; exact Subtype.ext (inv_mul_cancel₀ h1.1)
theorem pre (W : ValuationSubring A') : ∃ O : ValuationSubring M, O ≤ w ∧ ∀ a : w, a.1 ∈ O ↔ r a ∈ W := by
  refine ⟨⟨(W.toSubring.comap r).map w.subtype, fun x => ?_⟩, ?_, fun a => ⟨?_, fun h => ⟨a, h, rfl⟩⟩⟩
  · by_cases hx : x ∈ w
    · by_cases h : r ⟨x, hx⟩ ∈ W
      · exact Or.inl ⟨_, h, rfl⟩
      · obtain ⟨h', e⟩ := inv_res r hr ⟨x, hx⟩ (fun h0 => h (h0 ▸ W.zero_mem))
        exact Or.inr ⟨⟨_, h'⟩, show r _ ∈ W from e ▸ (W.mem_or_inv_mem _).resolve_left h, rfl⟩
    · have h' := (w.mem_or_inv_mem x).resolve_left hx
      have : r ⟨_, h'⟩ = 0 := (hr _).2 ((lt_iff _ _).2 (Or.inr (by simpa using hx)))
      exact Or.inr ⟨⟨_, h'⟩, show r _ ∈ W from this ▸ W.zero_mem, rfl⟩
  · rintro _ ⟨a, -, rfl⟩; exact a.2
  · rintro ⟨b, hb, e⟩; rwa [← show b = a from Subtype.ext e]
include hs in
theorem img (O : ValuationSubring M) (hO : O ≤ w) : ∃ W : ValuationSubring A', ∀ a : w, a.1 ∈ O ↔ r a ∈ W := by
  refine ⟨⟨(O.toSubring.comap w.subtype).map r, fun x => ?_⟩, fun a => ⟨fun h => ⟨a, h, rfl⟩, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hs x
    by_cases h0 : r a = 0
    · left; rw [h0]; exact Subring.zero_mem _
    obtain ⟨h', e⟩ := inv_res r hr a h0
    exact (O.mem_or_inv_mem a).imp (fun h => ⟨a, h, rfl⟩) fun h => ⟨_, h, e⟩
  · rintro ⟨b, hb, e⟩
    have h1 : O.valuation (a - b : w).1 < 1 := lt_mono hO ((hr _).1 (by rw [map_sub, e, sub_self]))
    have h2 := O.add_mem _ _ ((O.valuation_le_one_iff _).1 h1.le) hb
    simpa using h2
theorem rel_lt {O : ValuationSubring M} (hO : O ≤ w) {W : ValuationSubring A'} (h : ∀ a : w, a.1 ∈ O ↔ r a ∈ W) (a : w) :
    O.valuation a.1 < 1 ↔ W.valuation (r a) < 1 := by
  by_cases h0 : r a = 0
  · simp [h0, lt_mono hO ((hr a).1 h0)]
  obtain ⟨h', e⟩ := inv_res r hr a h0
  have : a.1 ≠ 0 := fun h1 => h0 (by rw [show a = 0 from Subtype.ext h1, map_zero])
  rw [lt_iff, lt_iff, ← e, ← h]; simp [this, h0]
end
end PadicSections.G.FunctionFieldLanglands.SpecializationValuationComparison

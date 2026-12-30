import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.DeterminedByCentre
noncomputable section
open Classical Filter IsLocalRing Polynomial
namespace PadicSections.G.FunctionFieldLanglands.GenericValuationFilter
def gen (Ω : Type) [Field Ω] : Filter (ValuationSubring Ω) where
  sets := {p | ∃ C : Finset Ω, 0 ∉ C ∧ ∀ O : ValuationSubring Ω, (∀ c ∈ C, O.valuation c = 1) → O ∈ p}
  univ_sets := ⟨∅, by simp, by simp⟩
  sets_of_superset := fun ⟨C, h, h'⟩ s => ⟨C, h, fun O hO => s (h' O hO)⟩
  inter_sets := fun ⟨C, h, h'⟩ ⟨D, k, k'⟩ => ⟨C ∪ D, by simp [h, k], fun O hO =>
    ⟨h' O fun c hc => hO c (by simp [hc]), k' O fun c hc => hO c (by simp [hc])⟩⟩
variable {Ω M : Type} [Field Ω] [Field M]
theorem ev_iff {p : ValuationSubring Ω → Prop} : (∀ᶠ O in gen Ω, p O) ↔
    ∃ C : Finset Ω, 0 ∉ C ∧ ∀ O : ValuationSubring Ω, (∀ c ∈ C, O.valuation c = 1) → p O := Iff.rfl
theorem ev_unit {c : Ω} (hc : c ≠ 0) : ∀ᶠ O in gen Ω, O.valuation c = 1 := ⟨{c}, by simpa using hc.symm, by simp⟩
theorem ev_mem (c : Ω) : ∀ᶠ O in gen Ω, c ∈ O := by
  by_cases hc : c = 0
  · exact Eventually.of_forall fun O => hc ▸ O.zero_mem
  · exact (ev_unit hc).mono fun O h => (O.valuation_le_one_iff _).1 h.le
theorem ev_top {p : ValuationSubring Ω → Prop} (h : ∀ᶠ O in gen Ω, p O) : p ⊤ := by
  obtain ⟨C, h0, h⟩ := h
  refine h _ fun c hc => (SpecializationValuationComparison.eq_iff _ _).2 ⟨trivial, ?_⟩
  rw [SpecializationValuationComparison.lt_iff]; rintro (rfl | h); exacts [h0 hc, h trivial]
theorem int_of (R : Subring M) (y : M) (h : ∀ V : ValuationSubring M, R ≤ V.toSubring → y ∈ V) : IsIntegral R y := by
  have := iInf_valuationSubring_superset (s := (R : Set M))
  rw [Subring.closure_eq] at this
  exact (show y ∈ (integralClosure R M).toSubring from this ▸ Subring.mem_iInf.2 fun V => h V.1 V.2)
theorem eventually_mem_valuationSubring_generic (f : Ω →+* M) (s : Set M) (y : M) (h : ∀ V : ValuationSubring M, (∀ c, f c ∈ V) → (∀ t ∈ s, t ∈ V) → y ∈ V) :
    ∀ᶠ O in gen Ω, ∀ V : ValuationSubring M, (∀ c ∈ O, f c ∈ V) → (∀ t ∈ s, t ∈ V) → y ∈ V := by
  let p : M → ValuationSubring Ω → Prop := fun y O => ∀ V : ValuationSubring M, (∀ c ∈ O, f c ∈ V) → (∀ t ∈ s, t ∈ V) → y ∈ V
  let R : Subring M :=
    { carrier := {y | Filter.Eventually (p y) (gen Ω)}
      one_mem' := Eventually.of_forall (f := gen Ω) (p := p 1) fun _ V _ _ => V.one_mem
      zero_mem' := Eventually.of_forall (f := gen Ω) (p := p 0) fun _ V _ _ => V.zero_mem
      mul_mem' := fun {x y} ha hb => (Eventually.and (f := gen Ω) (p := p x) (q := p y) ha hb).mono (q := p (x * y)) fun _ h V a b => V.mul_mem _ _ (h.1 V a b) (h.2 V a b)
      add_mem' := fun {x y} ha hb => (Eventually.and (f := gen Ω) (p := p x) (q := p y) ha hb).mono (q := p (x + y)) fun _ h V a b => V.add_mem _ _ (h.1 V a b) (h.2 V a b)
      neg_mem' := fun {x} ha => Eventually.mono (f := gen Ω) (p := p x) (q := p (-x)) ha fun _ h V a b => V.neg_mem _ (h V a b) }
  obtain ⟨P, hP, hy⟩ := int_of R y fun V hV => h V (fun c => hV ((ev_mem c).mono (q := p (f c)) fun O h V a _ => a c h))
    fun t ht => hV (Eventually.of_forall (f := gen Ω) (p := p t) fun _ V _ b => b t ht)
  have := (eventually_all_finset P.support).2 fun i _ => (show Filter.Eventually (p (P.coeff i)) (gen Ω) from (P.coeff i).2)
  refine this.mono fun O hO V a b => ?_
  have h1 : P.map R.subtype ∈ Polynomial.lifts V.toSubring.subtype := (lifts_iff_coeff_lifts _).2 fun i => by
    by_cases hi : i ∈ P.support
    · exact ⟨⟨_, hO i hi V a b⟩, by simp⟩
    · exact ⟨0, by simp [notMem_support_iff.1 hi]⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic h1 (hP.map _)
  refine ValConjDet.mem_of_int V.toSubring V le_rfl ⟨Q, hQm, ?_⟩
  rw [eval₂_eq_eval_map]
  change eval y (Q.map V.toSubring.subtype) = 0
  rw [hQ, ← eval₂_eq_eval_map]; exact hy
theorem const_of [IsAlgClosed Ω] (f : Ω →+* M) (y : M) (h : ∀ V : ValuationSubring M, (∀ c, f c ∈ V) → y ∈ V) : ∃ c, f c = y := by
  letI := f.toAlgebra
  have h1 : IsIntegral f.range y := int_of _ _ fun V hV => h V fun c => hV ⟨c, rfl⟩
  have h2 : IsIntegral Ω y := by
    obtain ⟨P, hP, hy⟩ := h1
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic (f := f.rangeRestrict) (map_surjective _ f.rangeRestrict_surjective P) hP
    exact ⟨Q, hQm, by rw [← hQ, eval₂_map] at hy; exact hy⟩
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h2))
theorem cst [IsAlgClosed Ω] (f : Ω →+* M) {O : ValuationSubring Ω} {w : ValuationSubring M} (hw : ∀ c, f c ∈ w ↔ c ∈ O) (y : M) :
    (∃ c ∈ O, w.valuation (y - f c) < 1) ↔ ∀ V : ValuationSubring M, V ≤ w → (∀ c ∈ O, f c ∈ V) → y ∈ V := by
  refine ⟨fun ⟨c, hc, h⟩ V hV hO => ?_, fun h => ?_⟩
  · simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (SpecializationValuationComparison.lt_mono hV h).le) (hO c hc)
  have hres : ∀ a : w, residue w a = 0 ↔ w.valuation a.1 < 1 := fun a => by
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have := GrdNineADropBasic_res_algClosed O
  let ι : O →+* w := f.restrict O w (fun x hx => (hw x).2 hx)
  let φ : ResidueField O →+* ResidueField w := (residue O).liftOfSurjective residue_surjective ⟨(residue w).comp ι, fun a ha =>
    (hres _).2 ((SpecializationValuationComparison.lt_of _ hw _).2 (by rwa [RingHom.mem_ker, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at ha))⟩
  have hφ : ∀ a, φ (residue O a) = residue w (ι a) := fun a => (residue O).liftOfRightInverse_comp_apply _ _ _ a
  have hy := h w le_rfl fun c => (hw c).2
  obtain ⟨c, hc⟩ := const_of φ (residue w ⟨y, hy⟩) fun W hW => by
    obtain ⟨V, hV, h'⟩ := SpecializationValuationComparison.pre (residue w) hres W
    exact (h' _).1 (h V hV fun c hc => (h' (ι ⟨c, hc⟩)).2 (hφ _ ▸ hW _))
  obtain ⟨c, rfl⟩ := residue_surjective c
  exact ⟨c, c.2, (hres (⟨y, hy⟩ - ι c)).1 (by rw [map_sub, ← hc, hφ, sub_self])⟩
theorem pull {M : Type} [Field M] (f : Ω →+* M) {O : ValuationSubring Ω} {w V : ValuationSubring M} (hw : ∀ c, f c ∈ w ↔ c ∈ O) (hV : V ≤ w)
    (h : ∀ c ∈ O, f c ∈ V) (c : Ω) : f c ∈ V ↔ c ∈ O := ⟨fun a => (hw c).1 (hV a), h c⟩
theorem cong {σ : Type} (f : Ω →+* M) (P : MvPolynomial σ Ω) : ∀ᶠ O in gen Ω, ∀ V : ValuationSubring M, (∀ c ∈ O, f c ∈ V) →
    ∀ u v : σ → M, (∀ i, v i ∈ V) → (∀ i, V.valuation (u i - v i) < 1) →
      MvPolynomial.eval₂ f v P ∈ V ∧ V.valuation (MvPolynomial.eval₂ f u P - MvPolynomial.eval₂ f v P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (ev_mem a).mono fun O h V hV u v _ _ => by simpa using hV a h
  | add p q hp hq =>
    refine (hp.and hq).mono fun O h V hV u v a b => ?_
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact ⟨V.add_mem _ _ (h.1 V hV u v a b).1 (h.2 V hV u v a b).1,
      Valuation.map_add_lt _ (h.1 V hV u v a b).2 (h.2 V hV u v a b).2⟩
  | mul_X p i hp =>
    refine hp.mono fun O h V hV u v a b => ?_
    obtain ⟨h1, h2⟩ := h V hV u v a b
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    refine ⟨V.mul_mem _ _ h1 (a i), ?_⟩
    generalize MvPolynomial.eval₂ f u p = s at *
    generalize MvPolynomial.eval₂ f v p = t at *
    rw [show s * u i - t * v i = (s - t) * (u i - v i) + ((s - t) * v i + t * (u i - v i)) by ring]
    rw [← V.valuation_le_one_iff] at h1
    refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_) <;> rw [map_mul]
    · exact mul_lt_one_of_lt_of_le h2 (b i).le
    · exact mul_lt_one_of_lt_of_le h2 ((V.valuation_le_one_iff _).2 (a i))
    · rw [mul_comm]; exact mul_lt_one_of_lt_of_le (b i) h1
end PadicSections.G.FunctionFieldLanglands.GenericValuationFilter

import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ComponentDecompositionGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise MulAction

variable {q : ℕ} [Fact q.Prime] {G Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] {t s : Ω}
  {R U V V' W : ValuationSubring Ω} {a c : PadicAlgCl q}

private theorem centre_symm (h : SameCentre q t U V) : SameCentre q t V U := fun f hf => (h f hf).symm

private theorem centre_trans (h : SameCentre q t U V) (h' : SameCentre q t V V') : SameCentre q t U V' :=
  fun f hf => (h f hf).trans (h' f hf)

theorem IsEnd.transcendental (h : IsEnd q t V) : Transcendental (PadicAlgCl q) t :=
  transcendental_iff_ne.2 fun c e => (h.lt c (h.constants.lt_one.1 (e ▸ h.lt_one))).ne (e ▸ rfl)

section
variable (e : t * s = algebraMap _ Ω c) (hc : ‖c‖ < 1)
include e hc

private theorem valuation_add (h : ∀ d : PadicAlgCl q, ‖d‖ < 1 →
    V.valuation (algebraMap _ Ω d) < V.valuation t) : V.valuation s < V.valuation t := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  refine lt_of_mul_lt_mul_left' (a := V.valuation t) ?_
  rw [← map_mul, e, ← sq, map_pow, map_pow]
  exact pow_lt_pow_left₀ (h d (by simpa using hc)) zero_le two_ne_zero

theorem isEnd_sum_iff : IsEnd q (t + s) V ↔ IsEnd q t V ∨ IsEnd q s V := by
  wlog le : V.valuation s ≤ V.valuation t
  · rw [add_comm, or_comm]
    exact this ((mul_comm _ _).trans e) hc (le_of_not_ge le)
  refine ⟨fun h => .inl ?_, fun h => h.elim (fun h => ?_)
    fun h => ((valuation_add ((mul_comm _ _).trans e) hc h.lt).not_ge le).elim⟩
  · have k := V.valuation.map_add_eq_of_lt_left
      (valuation_add e hc fun d hd => (h.lt d hd).trans_le (V.valuation.map_add_le le_rfl le))
    exact ⟨h.constants, k ▸ h.lt_one, k ▸ h.lt⟩
  · have k := V.valuation.map_add_eq_of_lt_left (valuation_add e hc h.lt)
    exact ⟨h.constants, k ▸ h.lt_one, k ▸ h.lt⟩

theorem isGauss_of_sum (h : IsGauss q (t + s) R) : IsGauss q t R ∨ IsGauss q s R := by
  wlog small : R.valuation s < 1
  · refine (this ((mul_comm _ _).trans e) hc (add_comm t s ▸ h)
      ((le_mul_of_one_le_right' (not_lt.1 small)).trans_lt ?_)).symm
    rwa [← map_mul, e, h.constants.lt_one]
  exact .inl ⟨h.constants, fun a ha =>
    (R.valuation.map_eq_of_sub_lt (by simpa [h.unit a ha] using small)).trans (h.unit a ha)⟩

end

variable [Group G] [MulSemiringAction G Ω] {P : Subgroup G} {π : G →* LocalGalois q}

theorem IsUnramified.inv (h : IsUnramified q P t a⁻¹) (ha : a ≠ 0) : IsUnramified q P t⁻¹ a :=
  fun W hW => h W (by simpa using hW.inv ha)

variable [TopologicalSpace G]

structure IsAnnulusEnds (π : G →* LocalGalois q) (t : Bool → Ω) (V : Bool → ValuationSubring Ω) : Prop where
  isEnd : ∀ i, IsEnd q (t i) (V i)
  stabilizer : ∀ i, IsStabilizerNearOne π (stabilizer G (V false)) (V i)
  conj : ∀ U U', IsEnd q (t false + t true) U → IsEnd q (t false + t true) U' →
    SameCentre q (t false + t true) U U' → ∃ g ∈ π.ker, ∃ i j, g • V i = U ∧ g • V j = U'

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_end_of_point (discs : DiscCovers) (A : IsArithmetic Ω π) (h : IsTameCover q π.ker t)
    (unr : ∀ a ≠ 0, ‖a‖ < 1 → IsUnramified q π.ker t a) (hW : HasValue q t 0 W) :
    ∃ V, IsEnd q t V ∧ IsStabilizerNearOne π (stabilizer G W) V := by
  obtain ⟨V₀, le, h₀⟩ := exists_extends_le hW.isPlace
  obtain ⟨ends, points⟩ := discs q G Ω _ t h unr
  obtain ⟨⟨V, hV, same⟩, point⟩ := points W V₀ hW le h₀
  refine ⟨V, hV, isClosed_stabilizer h.smooth W, (A.eventually_smul h).mono fun σ hσ e he => ?_⟩
  have semi := A.isSemilinear e
  have ht := hσ e he
  have move {g : G} (k : g • W = e • W) : SameCentre q t (g • V₀) (e • V) := by
    rw [((A.isSemilinear g).constants h₀).eq_of_le_place h.transcendental h.isAlgebraic
      (semi.hasValue ht hW) (semi.constants h₀)
      (k ▸ ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 le)
      (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 le)]
    exact semi.sameCentre ht same
  refine ⟨fun k => ends _ _ (semi.isEnd ht hV) hV (centre_trans (centre_symm ?_) same), fun k => ?_⟩
  · simpa using move (g := 1) (by simpa using Eq.symm k)
  · obtain ⟨g, hg, k'⟩ := h.conj_hasValue hW (semi.hasValue ht hW)
    exact k'.symm.trans (point g hg (centre_trans same (centre_symm (k ▸ move k'))))

theorem eq_one_of_smul_end (discs : DiscCovers) (A : IsArithmetic Ω π) (h : IsTameCover q π.ker t)
    (unr : ∀ a, ‖a‖ < 1 → IsUnramified q π.ker t a) (hU : IsEnd q t U) :
    ∀ g ∈ π.ker, g • U = U → g = 1 := by
  obtain ⟨W, place, lt⟩ := exists_isPlace h.transcendental
  have hW : HasValue q t 0 W := ⟨place, by simpa⟩
  obtain ⟨V, hV, stab⟩ := exists_end_of_point discs A h (fun a _ => unr a) hW
  obtain ⟨y, hy, rfl⟩ := h.conj_isEnd hV hU
  intro g hg e
  simpa [mul_assoc, inv_mul_eq_one] using unr 0 (by simp) W hW (y⁻¹ * g * y)
    (mul_mem (mul_mem (inv_mem hy) hg) hy)
    (mem_conjugate.1 (((stab.conjugate hy).mem_iff.self_of_nhds g hg).2 e))

theorem exists_annulusEnds (annuli : AnnulusCovers) (A : IsArithmetic Ω π) {t : Bool → Ω}
    (h : ∀ i, IsTameCover q π.ker (t i)) (e : t false * t true = algebraMap _ Ω c) (hc : ‖c‖ < 1)
    (unr : ∀ a, ‖c‖ < ‖a‖ → ‖a‖ < 1 → IsUnramified q π.ker (t false) a) : ∃ V, IsAnnulusEnds π t V := by
  have hc0 : c ≠ 0 := fun k => by simp [k, (h _).ne_zero] at e
  have e₀ : algebraMap _ Ω c / t false = t true := by simp [← e, (h _).ne_zero]
  have e₁ : algebraMap _ Ω c / t true = t false := by simp [← e, (h _).ne_zero]
  have outer := annuli q G Ω _ _ c (h false) hc0 hc unr
  have inner := annuli q G Ω _ _ c (h true) hc0 hc fun a ha ha' W hW => by
    have pos := (norm_nonneg c).trans_lt ha
    refine unr (c / a) ?_ (by rwa [norm_div, div_lt_one pos]) W ?_
    · rw [norm_div, lt_div_iff₀ pos]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hc0) ha'
    · simpa only [inv_mul_eq_div, e₁] using (hW.inv (norm_pos_iff.1 pos)).mul c
  rw [e₀] at outer
  rw [e₁, add_comm] at inner
  have unique (i) {U U'} (k : IsEnd q (t i) U) :
      IsEnd q (t i) U' → SameCentre q (t false + t true) U U' → U = U' := by
    cases i
    exacts [(outer U k).1 U', (inner U k).1 U']
  obtain ⟨V, hV, same⟩ : ∃ V : Bool → ValuationSubring Ω, (∀ i, IsEnd q (t i) (V i)) ∧
      ∀ i j, SameCentre q (t false + t true) (V i) (V j) := by
    obtain ⟨R, hR⟩ := exists_isGauss (h false).transcendental
    obtain ⟨V, -, hV⟩ := hR.exists_isEnd
    obtain ⟨V', hV', k⟩ := (outer V hV).2
    refine ⟨(cond · V' V), Bool.forall_bool.2 ⟨hV, hV'⟩, ?_⟩
    rintro (_ | _) (_ | _)
    exacts [fun _ _ => Iff.rfl, k, centre_symm k, fun _ _ => Iff.rfl]
  have key {g : G} (hg : ∀ i, g • t i = t i) {i j U} (hU : IsEnd q (t j) U)
      (k : SameCentre q (t false + t true) (g • V i) U) : g • V j = U :=
    unique j ((A.isSemilinear g).isEnd (hg j) (hV j)) hU
      (centre_trans ((A.isSemilinear g).sameCentre (by simp [hg]) (same j i)) k)
  refine ⟨V, hV, fun i => ⟨isClosed_stabilizer (h i).smooth _, ?_⟩, fun U U' hU hU' k => ?_⟩
  · filter_upwards [Filter.eventually_all.2 fun i => A.eventually_smul (h i)] with σ hσ g hg
    have (i j) (k : g • V i = V i) : g • V j = V j :=
      key (i := i) (hσ · g hg) (hV j) (by rw [k]; exact same i j)
    exact ⟨this _ _, this _ _⟩
  · obtain ⟨i, hi⟩ : ∃ i, IsEnd q (t i) U := Bool.exists_bool.2 ((isEnd_sum_iff e hc).1 hU)
    obtain ⟨j, hj⟩ : ∃ j, IsEnd q (t j) U' := Bool.exists_bool.2 ((isEnd_sum_iff e hc).1 hU')
    obtain ⟨g, hg, rfl⟩ := (h i).conj_isEnd (hV i) hi
    exact ⟨g, hg, i, j, rfl, key (fun i => (h i).smul_self hg) hj k⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line

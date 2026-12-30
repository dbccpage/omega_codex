import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.TameGaloisAction
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.LocalMaximumPrinciple
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.RiemannInequality

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField

namespace Connected
variable {q : ℕ} [Fact q.Prime] {G Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] [Group G]
  [MulSemiringAction G Ω] {t f : Ω} {φ : ValuationSubring Ω → Prop} {W : ValuationSubring Ω}

variable (q) in
def Meet (Z : Set Ω) (R R' : ValuationSubring Ω) : Prop :=
  ∃ z ∈ Z, ∃ V V', IsEnd q z V ∧ IsEnd q z V' ∧ SameCentre q z V V' ∧
    IsGauss q z R ∧ IsGauss q z R' ∧ V ≤ R ∧ V' ≤ R'

variable (q) in
def ReducesTo (t : Ω) (φ : ValuationSubring Ω → Prop) (W : ValuationSubring Ω) : Prop :=
  ∃ V₀ V R, V₀ ≤ W ∧ Extends q V₀ ∧ SameCentre q t V V₀ ∧ IsEnd q t V ∧ IsGauss q t R ∧ V ≤ R ∧ φ R

theorem ReducesTo.smul (h : ReducesTo q t φ W) {g : G} (ht : g • t = t) (hg : IsSemilinear q Ω g)
    (hφ : ∀ R, φ R → φ (g • R)) : ReducesTo q t φ (g • W) := by
  obtain ⟨V₀, V, R, le₀, h₀, same, hV, hR, le, h⟩ := h
  exact ⟨g • V₀, g • V, g • R, by simpa using le₀, hg.constants h₀, hg.sameCentre ht same,
    hg.isEnd ht hV, hg.isGauss ht hR, by simpa using le, hφ R h⟩

theorem lt_one_of_connected [Algebra.IsAlgebraic (PadicAlgCl q)⟮t⟯ Ω]
    (ht : Transcendental (PadicAlgCl q) t) {Z : Set Ω} (htZ : t ∈ Z)
    (hZ : ∀ z ∈ Z, Transcendental (PadicAlgCl q) z) {R₀ R : ValuationSubring Ω}
    (cover : ∀ R, Relation.ReflTransGen (Meet q Z) R₀ R → ∀ V < R, Extends q V →
      ∃ z ∈ Z, IsEnd q z V ∧ IsGauss q z R)
    (integral : ∀ R, Relation.ReflTransGen (Meet q Z) R₀ R → f ∈ R)
    (regular : ∀ z ∈ Z, ∀ W, IsPlace (PadicAlgCl q) W →
      ReducesTo q z (Relation.ReflTransGen (Meet q Z) R₀) W → f ∈ W)
    (hW : ReducesTo q t (· = R₀) W) (small : W.valuation f < 1)
    (h : Relation.ReflTransGen (Meet q Z) R₀ R) : R.valuation f < 1 := by
  have key {R V z} (h : Relation.ReflTransGen (Meet q Z) R₀ R) (hz : z ∈ Z) (hV : IsEnd q z V)
      (hR : IsGauss q z R) (le : V ≤ R) :=
    have := isAlgebraic ht (hZ z hz)
    local_maximum (f := f) (hZ z hz) hV.constants hV.lt_one
      (fun V' R' hV' same hR' le' => integral R' (h.tail ⟨z, hz, V, V', hV, hV', same, hR, hR', le, le'⟩))
      fun V₀ W h₀ same hW le₀ => regular z hz W hW ⟨V₀, V, R, le₀, h₀, same, hV, hR, le, h⟩
  have noPole {R} (h : Relation.ReflTransGen (Meet q Z) R₀ R) (V) (lt : V < R) (hV : Extends q V) :
      f ∈ V := by
    obtain ⟨z, hz, hV, hR⟩ := cover R h V lt hV
    exact (key h hz hV hR lt.le).1
  induction h with
  | refl =>
    obtain ⟨V₀, V, _, le₀, h₀, same, hV, hR, le, rfl⟩ := hW
    exact lt_one_of_no_pole hR.constants (noPole .refl) hV.constants le
      (((key .refl htZ hV hR le).2 V₀ h₀ same).2 (valuation_lt_one_of_le le₀ small))
  | tail h meet ih =>
    have ⟨z, hz, V, V', hV, hV', same, hR, hR', le, le'⟩ := meet
    exact lt_one_of_no_pole hR'.constants (noPole (h.tail meet)) hV'.constants le'
      (((key h hz hV hR le).2 V' hV'.constants same).1 (valuation_lt_one_of_le le ih))

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {P : Subgroup G}

theorem exists_separator (hs : ∀ z : Ω, IsOpen {g : G | g • z = z}) {U : Set G} (hU : IsOpen U)
    (one : 1 ∈ U) (hφ : ∀ g ∈ U, ∀ X, φ X → φ (g • X)) (hW : ¬ φ W) :
    ∃ u, W.valuation (u - 1) < 1 ∧ ∀ g : G, φ (g • W) → (g • W).valuation u < 1 := by
  obtain ⟨Y, hY⟩ := (hU.mul_left (s := {k | k • W = W})).isClosed_compl.isCompact.elim_finite_subcover
    _ (fun a => (isClosed_smul hs (a ∈ W → · ∈ W) a).isOpen_compl) fun g hg => by_contra fun h =>
      hg ⟨g, smul_eq_of_mapsTo hs (by simpa using h), 1, one, mul_one g⟩
  obtain ⟨u, hu, H⟩ := exists_separating hs W Y
  refine ⟨u, hu, fun g hg => ?_⟩
  rw [← smul_inv_smul g u, smul_valuation_lt_one]
  refine (H g⁻¹).1.resolve_left fun e => ?_
  obtain ⟨a, ha, hn⟩ := Set.mem_iUnion₂.1 <| @hY g⁻¹ fun ⟨k, (hk : k • W = W), h, hh, e⟩ => hW <| by
    simpa only [eq_inv_mul_of_mul_eq e, mul_smul, inv_smul_smul, inv_smul_eq_iff.2 hk.symm] using
      hφ h hh _ hg
  refine hn fun haW => W.mem_of_valuation_le_one _ ?_
  simpa only [smul_mul', e, map_mul, valuation_eq_one_of_sub_one hu, one_mul] using
    (W.valuation_le_one_iff _).2 ((H g⁻¹).2 a ha haW)

theorem finite_values (h : IsTameCover q P t) (f : Ω) : ∃ D : Set (PadicAlgCl q), D.Finite ∧
    ∀ R, IsGauss q t R → ∃ c ∈ D, R.valuation f = R.valuation (algebraMap _ Ω c) := by
  obtain ⟨R₀, h₀⟩ := exists_isGauss h.transcendental
  choose c hc using fun y => h₀.exists_valuation_eq (h.isAlgebraic.1 y)
  refine ⟨_, (finite_orbit h.smooth f).image c, fun R hR => ?_⟩
  obtain ⟨g, hg, rfl⟩ := h.conj_isGauss hR h₀
  refine ⟨c (g • f), ⟨_, ⟨g, rfl⟩, rfl⟩, ?_⟩
  have := hc (g • f)
  rw [← h.smul_const hg] at this
  exact ((smul_valuation_le g).1 this.le).antisymm ((smul_valuation_le g).1 this.ge)

theorem exists_scale {T : Set Ω} (fin : T.Finite) (hT : ∀ s ∈ T, IsTameCover q P s)
    (hφ : ∀ R, φ R → ∃ s ∈ T, IsGauss q s R) {R₀ : ValuationSubring Ω} (h₀ : φ R₀) (hf : f ≠ 0) :
    ∃ c : PadicAlgCl q, (∀ R, φ R → algebraMap _ Ω c * f ∈ R) ∧
      ∃ R, φ R ∧ R.valuation (algebraMap _ Ω c * f) = 1 := by
  choose! D hD H using fun s hs => finite_values (hT s hs) f
  let E := {c ∈ ⋃ s ∈ T, D s | ∃ R, φ R ∧ R.valuation f = R.valuation (algebraMap _ Ω c)}
  have hE (R) (h : φ R) : ∃ c ∈ E, Extends q R ∧ R.valuation f = R.valuation (algebraMap _ Ω c) := by
    obtain ⟨s, hs, hR⟩ := hφ R h
    obtain ⟨c, hc, e⟩ := H s hs R hR
    exact ⟨c, ⟨Set.mem_biUnion hs hc, R, h, e⟩, hR.constants, e⟩
  obtain ⟨c, ⟨-, R, h, e⟩, max⟩ :=
    E.exists_max_image (‖·‖) ((fin.biUnion hD).sep _) ((hE R₀ h₀).imp fun _ => And.left)
  have hc : algebraMap _ Ω c ≠ 0 := fun h => hf (by simpa [h] using e)
  refine ⟨c⁻¹, fun R h => ?_, R, h, by simp [← e, hf]⟩
  obtain ⟨d, hd, hR, e⟩ := hE R h
  rw [map_inv₀, inv_mul_eq_div, ← valuation_le_iff_div_mem hc, e, hR.le_iff]
  exact max d hd

theorem exists_vanishing (h : IsTameCover q P t) (O : OpenNormalSubgroup G)
    (hφ : ∀ g ∈ P, g ∈ O → ∀ X, φ X → φ (g • X)) {W' : ValuationSubring Ω} (hW : HasValue q t 0 W)
    (hW' : HasValue q t 0 W') (yes : φ W) (no : ¬ φ W') :
    ∃ f ≠ 0, (∀ X, IsPlace (PadicAlgCl q) X → ¬ HasValue q t 0 X → f ∈ X) ∧
      ∀ X, HasValue q t 0 X → φ X → X.valuation f < 1 := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have := h.isAlgebraic
  have zero {X} (hX : HasValue q t 0 X) : X.valuation t < 1 := by simpa using hX.lt_one
  obtain ⟨u, hu, H⟩ := exists_separator (h.smooth_subgroup P)
    (O.isOpen.preimage continuous_subtype_val) (one_mem O) (fun g => hφ g g.2) no
  have small {X} (hX : HasValue q t 0 X) (yes : φ X) : X.valuation u < 1 := by
    obtain ⟨g, hg, rfl⟩ := h.conj_hasValue hW' hX
    exact H ⟨g, hg⟩ yes
  obtain ⟨f, h0, hf⟩ := exists_function h.ne_zero hW'.isPlace.2 (zero hW') (e := u / (1 - u)) <| by
    have := Domination.ne_zero_of_unit (W.valuation.map_one_sub_of_lt (small hW yes))
    rwa [map_div₀, one_lt_div₀ (W'.valuation.pos_iff.2 this), valuation_eq_one_of_sub_one hu,
      Valuation.map_sub_swap]
  refine ⟨f, h0, fun X hX hn => (hf X hX.2).1 (by_contra fun k => hn ⟨hX, ?_⟩),
    fun X hX yes => (hf X hX.isPlace.2).2 (zero hX) ?_⟩
  · simpa using (Domination.lt_one_iff X).2 (.inr k)
  · simpa [X.valuation.map_one_sub_of_lt (small hX yes)] using small hX yes

end Connected

open Connected in
theorem connectedness : Connectedness := by
  intro q _ G Ω _ _ _ _ _ _ _ _ _ P t T Z O φ h fin htZ hT hZ gauss cover zeros stable meet R R' hR hR' yes
  by_contra no
  have := h.isAlgebraic
  have ht := h.transcendental
  obtain ⟨V, le, hV⟩ := hR.exists_isEnd
  obtain ⟨V', le', hV'⟩ := hR'.exists_isEnd
  obtain ⟨W, V₀, hW, le₀, h₀, same⟩ := exists_zero ht hV.constants hV.lt_one
  obtain ⟨W', V₀', hW', le₀', h₀', same'⟩ := exists_zero ht hV'.constants hV'.lt_one
  have reduces {ψ : ValuationSubring Ω → Prop} (h : ψ R) : ReducesTo q t ψ W :=
    ⟨V₀, V, R, le₀, h₀, same, hV, hR, le, h⟩
  obtain ⟨f, hf, regular, vanishes⟩ := exists_vanishing (φ := ReducesTo q t φ) h O
    (fun g hg hO X hX => hX.smul (h.smul_self hg) (h.isSemilinear hg) (stable g hg hO))
    hW hW' (reduces yes) fun ⟨U₀, U, S, le₀, h₀, same, hU, hS, le, yes⟩ => by
      obtain rfl := h₀.eq_of_le_place ht h.isAlgebraic hW' h₀' le₀ le₀'
      exact no (meet t htZ U V' S R' hU hV' (fun f hf => (same f hf).trans (same' f hf).symm)
        hS hR' le le' yes)
  have part (S) (hS : Relation.ReflTransGen (Meet q Z) R S) : φ S ∧ ∃ s ∈ T, IsGauss q s S := by
    induction hS with
    | refl => exact ⟨yes, gauss t htZ R hR⟩
    | tail _ m ih =>
      obtain ⟨z, hz, V, V', hV, hV', same, hR, hR', le, le'⟩ := m
      exact ⟨meet z hz V V' _ _ hV hV' same hR hR' le le' ih.1, gauss z hz _ hR'⟩
  obtain ⟨c, integral, S, hS, unit⟩ := exists_scale fin hT (fun S hS => (part S hS).2) .refl hf
  refine unit.not_lt (lt_one_of_connected ht htZ (fun z hz => (hZ z hz).1) (fun S hS U lt hU => ?_)
    integral ?_ (reduces rfl) (Domination.mul_lt_one (hW.isPlace.2 c) (vanishes W hW (reduces yes))) hS)
  · obtain ⟨s, hs, hS⟩ := (part S hS).2
    obtain ⟨z, hz, hU⟩ := cover s hs S U hS lt hU
    have := (hT s hs).isAlgebraic
    exact ⟨z, hz, hU, isGauss_of_isEnd hS hU lt.le⟩
  · rintro z hz X hX ⟨U₀, U, S, le₀, h₀, same, hU, hS, le, k⟩
    refine mul_mem (hX.2 c) ((em _).elim (fun zero => ?_) (regular X hX))
    have lt := lt_one_of_sameCentre same hU.lt_one
    obtain ⟨a, ha⟩ := exists_residue ht hX (le₀ (U₀.nonunits_subset lt))
    rw [zeros z hz X a zero ((lt_one_iff_of_value h₀ le₀ ha).1 lt) ⟨hX, ha⟩] at same hU hS
    exact X.nonunits_subset (vanishes X zero ⟨U₀, U, S, le₀, h₀, same, hU, hS, le, (part S k).1⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line

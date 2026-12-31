import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.DegreeCount
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.Part02
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.TransferReduction
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace ReductionValueUniqueness
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_inv (M : GaussModel b F) {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (hx' : x⁻¹ ∈ M.V i) (hx0 : x ≠ 0) :
    M.red i x⁻¹ = (M.red i x)⁻¹ := by
  have h := (mul_mem_and_red_mul₂ M hx hx').2
  rw [mul_inv_cancel₀ hx0, ReductionAddSub.red_one'] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem val_one (M : GaussModel b F) {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (hr : M.red i x ≠ 0) :
    (M.V i).valuation x = 1 := by
  have : IsLocalHom (M.R i) := (M.rd i).2.1
  have e : M.R i ⟨x, hx⟩ = M.red i x := by simp [GaussModel.red, hx]
  have hu : IsUnit (⟨x, hx⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (by rw [e]; exact hr.isUnit)
  exact ((M.V i).valuation_eq_one_iff _).1 hu

theorem tr_t (M : GaussModel b F) (i : Fin M.n) : Transcendental κ (M.red i M.t) := by
  rintro ⟨p, hp, h0⟩
  apply aeval_reduced_param_ne_zero M i p hp
  have e : M.red i M.t = M.R i ⟨M.t, param_mem_partValuationRing M i⟩ := by simp [GaussModel.red, param_mem_partValuationRing M i]
  rwa [e] at h0

theorem val_sub {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {x : L} {c : k} :
    Val V (x - algebraMap k L c) 0 ↔ Val V x c := by
  rw [DivisorOfZerosDegree.val_zero_iff_valuation_lt_one]; rfl

theorem mem_of_val_ne {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {y : L} {c : k}
    (h : Val V y c) (hc : c ≠ 0) : V.1.valuation y = 1 := by
  have hc1 : V.1.valuation (algebraMap k L c) = 1 := by
    have h1 : algebraMap k L c ∈ V.1 := V.2.1 c
    have h2 : algebraMap k L c⁻¹ ∈ V.1 := V.2.1 c⁻¹
    have e : algebraMap k L c * algebraMap k L c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    exact ReductionAddSub.v1_of_mul V h1 h2 e
  have e : y = algebraMap k L c + (y - algebraMap k L c) := by ring
  have hlt : V.1.valuation (y - algebraMap k L c) < V.1.valuation (algebraMap k L c) := by
    rw [hc1]; exact h
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, hc1]

end ReductionValueUniqueness

namespace ReductionValueUniqueness
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem val_uniq {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {f : L} {x y : k}
    (hx : Val V f x) (hy : Val V f y) : x = y := by
  by_contra hne
  have h1 : Val V (f - algebraMap k L y) (x - y) := by
    show V.1.valuation (f - algebraMap k L y - algebraMap k L (x - y)) < 1
    have e : f - algebraMap k L y - algebraMap k L (x - y) = f - algebraMap k L x := by rw [map_sub]; ring
    rw [e]; exact hx
  have h2 := mem_of_val_ne h1 (sub_ne_zero.2 hne)
  have h3 : V.1.valuation (f - algebraMap k L y) < 1 := hy
  rw [h2] at h3; exact lt_irrefl _ h3

theorem rp (hM2 : M2) (hM3 : M3) (hCn : ModelConstantsStatement) (hND : NoDefect₂) : ChartChangeCoordinateRegularity := by
  intro l _ Ω κ F _ _ _ _ b M t' h w Q hQ
  have : IsAlgClosed Ω := isAlgClosed_of_Bs b
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := M.ff.1
  set M' : GaussModel b F := {M with t := t', ff := h} with hM'
  have htV : ∀ i, t' ∈ M.V i := fun i => param_mem_partValuationRing M' i
  have ht0 : t' ≠ 0 := fun e => h.2.1 (e ▸ isAlgebraic_zero)
  have hv1 : ∀ i, (M.V i).valuation t' = 1 := fun i => by
    have := (gs_param_V M' i).2 0 b.O.zero_mem
    simpa using this
  have htiV : ∀ i, t'⁻¹ ∈ M.V i := fun i => by
    apply ((M.V i).valuation_le_one_iff _).1
    rw [map_inv₀, hv1, inv_one]
  have hrinv : ∀ i, M.red i t'⁻¹ = (M.red i t')⁻¹ := fun i => red_inv M (htV i) (htiV i) ht0
  have htr1 : ∀ i, Transcendental κ (M.red i t') := fun i => tr_t M' i
  set u := M'.ch w with hu
  have hor : u = t' ∨ u = t'⁻¹ := GoodPlaceMembership.chart_eq_coordinate_or_inv M' w
  have huV : ∀ i, u ∈ M.V i := fun i => by
    rcases hor with e | e <;> rw [e]
    exacts [htV i, htiV i]
  have hutr : Transcendental Ω u := by
    rcases hor with e | e <;> rw [e]
    exacts [h.2.1, DivisorOfZerosDegree.tr_inv h.2.1]
  have hutr' : ∀ i, Transcendental κ (M.red i u) := fun i => by
    rcases hor with e | e <;> rw [e]
    · exact htr1 i
    · rw [hrinv]; exact DivisorOfZerosDegree.tr_inv (htr1 i)
  have hadj : Ω⟮u⟯ = Ω⟮t'⟯ := by
    rcases hor with e | e <;> rw [e]
    exact DivisorOfZerosDegree.adj_inv t'
  have hadj' : ∀ i, κ⟮M.red i u⟯ = κ⟮M.red i t'⟯ := fun i => by
    rcases hor with e | e <;> rw [e]
    rw [hrinv]; exact DivisorOfZerosDegree.adj_inv _
  have huw : M.red w.1 u ∈ w.2.1 := by
    rw [hu]; unfold GaussModel.ch; split_ifs with hc
    · exact hc
    · show M.red w.1 t'⁻¹ ∈ w.2.1
      rw [hrinv]; exact (w.2.1.mem_or_inv_mem _).resolve_left hc
  obtain ⟨hbadfin, _⟩ := hM3 l Ω κ F b M
  obtain ⟨heq, hex, hw2⟩ := hM2 l Ω κ F b M
  have hcls : ∀ w1 : M.SpecialFibrePlace, {w0 | M.SameChartValues w1 w0} ⊆ insert w1 {w0 | ¬ M.Gd w0} := by
    intro w1 w0 hs
    by_cases hg : M.Gd w0
    · exact Or.inl (hg.1 w1 (heq.symm hs)).symm
    · exact Or.inr hg
  have hu0 : u ≠ 0 := fun e => hutr (e ▸ isAlgebraic_zero)
  have polarization_condition : {Q' : HPlace Ω F | u ∉ Q'.1}.Finite := (ZeroSetFiniteness.finite_valuation_ne_one₂ hF hu0).subset fun Q' hQ' h1 =>
    hQ' ((Q'.1.valuation_le_one_iff _).1 (le_of_eq h1))
  choose ws hws using hex
  set B : Set M.SpecialFibrePlace := ({w0 | ¬ M.Gd w0} ∪ {w0 | M.SameChartValues w w0}) ∪ {w0 | ∃ Q', M.PlaceReducesTo₂ Q' w0 ∧ u ∉ Q'.1} with hB
  have hBfin : B.Finite := by
    refine (hbadfin.union ((hbadfin.insert w).subset (hcls w))).union ?_
    refine (polarization_condition.biUnion fun Q' _ => (hbadfin.insert (ws Q'))).subset ?_
    rintro w0 ⟨Q', hQ'1, hQ'2⟩
    exact Set.mem_biUnion hQ'2 (hcls (ws Q') (((hw2 (ws Q')).2.1 Q' w0 (hws Q')).1 hQ'1))
  set Vals : Set κ := ⋃ w0 ∈ B, {β | Val w0.2 (M.red w0.1 u) β} with hVals
  have hVfin : Vals.Finite := hBfin.biUnion fun w0 _ =>
    Set.Subsingleton.finite fun x hx y hy => val_uniq hx hy
  obtain ⟨cb, hcb⟩ := hVfin.infinite_compl.nonempty
  obtain ⟨c0, hc0⟩ := b.ok.2.1 cb
  set a := u - algebraMap Ω F (c0 : Ω) with ha
  have homologyReduction_a : ∀ i, M.red i a = M.red i u - algebraMap κ (M.Fb i) cb := fun i => by
    rw [ha, ReductionAddSub.red_sub' M (huV i) (algebraMap_mem_and_red_algebraMap M i c0).1, (algebraMap_mem_and_red_algebraMap M i c0).2, hc0]
  have haV : ∀ i, a ∈ M.V i := fun i => sub_mem (huV i) (algebraMap_mem_and_red_algebraMap M i c0).1
  have htra : Transcendental Ω a := DivisorOfZerosDegree.tr_sub hutr _
  have htra' : ∀ i, Transcendental κ (M.red i a) := fun i => by
    rw [homologyReduction_a]; exact DivisorOfZerosDegree.tr_sub (hutr' i) _
  have hN : ∑ i, Module.finrank κ⟮M.red i a⟯ (M.Fb i) = Module.finrank Ω⟮a⟯ F := by
    have hnd := hND l Ω κ F b M'
    have e1 : ∀ i, κ⟮M.red i a⟯ = κ⟮M.red i t'⟯ := fun i => by rw [homologyReduction_a, DivisorOfZerosDegree.adj_sub, hadj']
    have e2 : Ω⟮a⟯ = Ω⟮t'⟯ := by rw [ha, DivisorOfZerosDegree.adj_sub, hadj]
    calc ∑ i, Module.finrank κ⟮M.red i a⟯ (M.Fb i) = ∑ i, Module.finrank κ⟮M.red i t'⟯ (M.Fb i) :=
          Finset.sum_congr rfl fun i _ =>
            congrArg (fun K : IntermediateField κ (M.Fb i) => Module.finrank K (M.Fb i)) (e1 i)
      _ = Module.finrank Ω⟮t'⟯ F := hnd
      _ = Module.finrank Ω⟮a⟯ F := (congrArg (fun K : IntermediateField Ω F => Module.finrank K F) e2).symm
  have hzero : ∀ w0 : M.SpecialFibrePlace, Val w0.2 (M.red w0.1 a) 0 → w0 ∉ B := by
    intro w0 hz hB0
    apply hcb
    rw [homologyReduction_a] at hz
    exact Set.mem_biUnion hB0 (val_sub.1 hz)
  have hcore := ChartChangeDegreeCount.core hM2 hCn M htra htra' hN (fun w0 hz => by
      have hn := hzero w0 hz
      simp only [hB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
      exact ⟨hn.1.1, fun Q' hQ' => sub_mem (hn.2 Q' hQ') (Q'.2.1 _)⟩)
    w (fun w0 hz hs => hzero w0 hz (Or.inl (Or.inr hs)))
  have ha0 : a ≠ 0 := fun e => htra (e ▸ isAlgebraic_zero)
  have hainvV : ∀ i, a⁻¹ ∈ M.V i := fun i => by
    have hv := val_one M (haV i) (fun e => htra' i (e ▸ isAlgebraic_zero))
    apply ((M.V i).valuation_le_one_iff _).1; rw [map_inv₀, hv, inv_one]
  obtain ⟨c, hc1, hc2⟩ := (hw2 w).2.2 a⁻¹ hcore (fun w' _ => hainvV w'.1)
  have hcw := hc1 w (heq.refl w)
  have hc0' : c ≠ 0 := by
    rintro rfl
    have h1 := DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 hcw
    rw [red_inv M (haV w.1) (hainvV w.1) ha0, map_inv₀] at h1
    have h2 : w.2.1.valuation (M.red w.1 a) ≤ 1 := by
      apply (w.2.1.valuation_le_one_iff _).2
      rw [homologyReduction_a]; exact sub_mem huw (w.2.2.1 _)
    have hx0 : 0 < w.2.1.valuation (M.red w.1 a) := zero_lt_iff.2 (by
      rw [_root_.Ne, Valuation.zero_iff]; exact fun e => htra' w.1 (e ▸ isAlgebraic_zero))
    exact absurd h2 (not_le.2 ((inv_lt_one₀ hx0).1 h1))
  obtain ⟨c', hv', hrc⟩ := hc2 Q hQ
  have hc'0 : (c' : Ω) ≠ 0 := by
    intro e; apply hc0'; rw [← hrc]
    have : c' = 0 := Subtype.ext e
    rw [this, map_zero]
  have hva := mem_of_val_ne hv' hc'0
  have haQ : a ∈ Q.1 := by
    apply (Q.1.valuation_le_one_iff _).1
    rw [map_inv₀] at hva; rw [inv_eq_one.1 hva]
  have e : u = a + algebraMap Ω F (c0 : Ω) := by rw [ha]; ring
  show u ∈ Q.1
  rw [e]; exact add_mem haQ (Q.2.1 _)

end ReductionValueUniqueness
end PadicSections.G.LocalCurveModels

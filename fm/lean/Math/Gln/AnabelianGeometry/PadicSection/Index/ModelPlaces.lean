import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.Index.ModelDefs
import Gln.AnabelianGeometry.PadicSection.Index.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Curve
open SectionsAndComplements.FunctionField₂ (IsPlace)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} {M : GaloisModel Y} {X : Curve p}
  {K : X.Cover} {j : Y.F →+* X.Ω} {w w' : ValuationSubring X.Ω} {V V' : Place (PadicAlgCl p) Y.F}

structure LiesOver (j : Y.F →+* X.Ω) (w : ValuationSubring X.Ω) (V : Place (PadicAlgCl p) Y.F) :
    Prop where
  isPlace : IsPlace X.k w
  mem_iff : ∀ f, j f ∈ w ↔ f ∈ V.1

namespace LiesOver

theorem unique (h : LiesOver j w V) (h' : LiesOver j w V') : V = V' :=
  Subtype.ext (SetLike.ext fun f => (h.mem_iff f).symm.trans (h'.mem_iff f))

theorem smul (h : LiesOver j w V) {σ : X.Galois} {γ : M.Γ} (hσ : ∀ f, σ (j f) = j (M.ρ γ f)) :
    LiesOver j (σ • w) (M.actPlace γ V) := by
  refine ⟨(isPlace_smul_iff σ).2 h.isPlace, fun f => ?_⟩
  obtain ⟨g, rfl⟩ := (M.ρ γ).surjective f
  rw [← hσ, apply_mem_smul, M.mem_actPlace, h.mem_iff]

theorem isEquiv (h : LiesOver j w V) : V.1.valuation.IsEquiv (w.valuation.comap j) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {f} => by
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.valuation_le_one_iff, h.mem_iff]

end LiesOver

namespace GaloisModel.IsModelOf
variable (h : M.IsModelOf X K j)
include h

theorem mem_geometric (f : Y.F) : j f ∈ X.geometric := (h.range _).2 ⟨f, rfl⟩

theorem mem_universalCover (f : Y.F) : j f ∈ X.universalCover :=
  X.geometric_le_universalCover (h.mem_geometric f)

theorem exists_hasOrder_one (hw : IsPlace X.k w) : ∃ t, X.HasOrder w (j t) 1 := by
  obtain ⟨π, hπ, h1⟩ := exists_uniformizer hw
  obtain ⟨t, rfl⟩ := (h.range π).1 (bot_le (a := X.geometric) hπ)
  exact ⟨t, h1⟩

theorem exists_under (hw : IsPlace X.k w) : ∃ V, LiesOver j w V := by
  refine ⟨⟨w.comap j, fun c => hw.mem_of_isAlgebraic ((h.constants _).2 ⟨c, rfl⟩), fun htop => ?_⟩,
    hw, fun _ => Iff.rfl⟩
  obtain ⟨t, ht⟩ := h.exists_hasOrder_one hw
  have : j t⁻¹ ∈ w := htop.ge (ValuationSubring.mem_top t⁻¹)
  rw [map_inv₀, ht.inv.mem_iff hw] at this
  omega

theorem exists_over (V : Place (PadicAlgCl p) Y.F) : ∃ w, LiesOver j w V := by
  obtain ⟨w, hle, hloc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp V.1.subtype)
  have key (f : Y.F) : j f ∈ w ↔ f ∈ V.1 := by
    refine ⟨fun hf => ?_, fun hf => hle ⟨f, hf⟩⟩
    obtain rfl | h0 := eq_or_ne f 0
    · exact zero_mem _
    refine (V.1.mem_or_inv_mem f).elim id fun hi => ?_
    obtain ⟨g, hg⟩ := (hloc.map_nonunit ⟨f⁻¹, hi⟩ (isUnit_iff_exists_inv.2 ⟨⟨j f, hf⟩,
      Subtype.ext (show j f⁻¹ * j f = 1 by simp [h0])⟩)).exists_right_inv
    rw [(inv_mul_eq_one₀ h0).1 (congrArg Subtype.val hg)]
    exact g.2
  refine ⟨w, ⟨fun htop => V.2.2 (eq_top_iff.2 fun f _ => (key f).1 (htop.ge trivial)), fun a => ?_⟩,
    key⟩
  obtain ⟨c, hc⟩ := (h.constants _).1 (isAlgebraic_algebraMap a)
  exact hc ▸ (key _).2 (V.2.1 c)

theorem mem_fibre_geometric_iff (hw : LiesOver j w V) (hw' : LiesOver j w' V') :
    w' ∈ X.fibre X.geometric w ↔ V = V' := by
  constructor
  · exact fun e => LiesOver.unique
      ⟨hw'.isPlace, fun f => (e _ (h.mem_geometric f)).trans (hw.mem_iff f)⟩ hw'
  · rintro rfl a ha
    obtain ⟨f, rfl⟩ := (h.range a).1 ha
    rw [hw.mem_iff, hw'.mem_iff]

theorem hasOrder (hw : LiesOver j w V) {f : Y.F} (hf : f ≠ 0) : X.HasOrder w (j f) (ord V f) := by
  obtain ⟨t, ht⟩ := h.exists_hasOrder_one hw.isPlace
  have hlt (a : Y.F) : V.1.valuation a < 1 ↔ j a ∈ w.nonunits := hw.isEquiv.lt_one_iff_lt_one
  have hunif : IsUnif V t := by
    refine ⟨(map_ne_zero j).1 (ht.ne_zero hw.isPlace),
      (hlt t).2 ((ht.mem_nonunits_iff hw.isPlace).2 one_pos), fun a ha => ?_⟩
    obtain rfl | h0 := eq_or_ne a 0
    · simp
    obtain ⟨m, hm⟩ := exists_hasOrder hw.isPlace (h.mem_universalCover a) ((map_ne_zero j).2 h0)
    exact (hw.isEquiv a t).2
      ((hm.le_iff ht hw.isPlace).2 ((hm.mem_nonunits_iff hw.isPlace).1 ((hlt a).1 ha)))
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V hunif hf
  rw [← map_zpow₀, hw.isEquiv.eq_iff, map_zpow₀] at this
  exact (hasOrder_iff ht).2 this

end GaloisModel.IsModelOf
end MainClauses.AnabelianReciprocity.PadicSection.Index

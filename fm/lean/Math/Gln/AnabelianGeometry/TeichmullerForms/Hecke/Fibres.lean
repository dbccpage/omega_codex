import Gln.AnabelianGeometry.TeichmullerForms.Hecke.EtalePoints
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Interior
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CompactLevel
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Moduli Function

variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {X : IntermediateField Qbar 𝒳.F} {t : Set 𝒳.F} {ι : Qbar →+* ℂ}

variable (𝒳 N X t) in
structure EtaleModel extends 𝒳.LocalModel N where
  s : 𝒳.F
  mem : s ∈ t
  pullback : Transfer.chart X t s →ₐ[Qbar] A
  etale_pullback : pullback.toRingHom.Etale
  embed_pullback : ∀ f, embed (pullback f) = 𝒳.val f

namespace EtaleModel
variable (M : EtaleModel 𝒳 N X t)

structure LiesOver (u : M.A →+* ℂ) (y : ComplexPoint ι X t) : Prop where
  inChart : y.InChart M.s
  value_eq : ∀ f, u (M.pullback f) = y f

theorem exists_extension {L : Type} [Field L] [IsAlgClosed L] {u : M.A →+* L} (hu : Injective u) :
    ∃ η : 𝒳.K →+* L, η.comp (M.embed : M.A →+* 𝒳.K) = u := by
  let e := AlgEquiv.ofInjective M.embed M.injective
  have := M.isAlgebraic
  obtain ⟨η, -, h⟩ := EtalePoints.exists_embedding 𝒳.K (x := u.comp e.symm.toRingHom) (hu.comp e.symm.injective)
  exact ⟨η, RingHom.ext fun a => (h (e a)).trans (congrArg u (e.symm_apply_apply a))⟩

variable (hg : 2 ≤ g) (hX : 𝒳.IsCompactLevel N X t)
include hg hX

theorem nonempty_presentation_generic {u : M.A →+* 𝒳.K} (hu : ∀ f, u (M.pullback f) = 𝒳.val f) :
    Nonempty ((𝒳.curve.level N).Presentation (M.cover.map u)) := by
  obtain ⟨σ, rfl⟩ := M.exists_extension <| EtalePoints.injective_of_etale M.etale_pullback (u := u)
    fun a b e => Subtype.ext (𝒳.val.injective ((hu a).symm.trans (Eq.trans e (hu b))))
  replace hu : ∀ f ∈ Transfer.chart X t M.s, σ (𝒳.val f) = 𝒳.val f := fun f hf => by
    simpa [M.embed_pullback] using hu ⟨f, hf⟩
  obtain ⟨w, hw⟩ := M.exists_hasCentre M.centre
  have hs : (w.comap 𝒳.val).InChart t M.s := ⟨M.mem, fun _ hs' =>
    (M.embed_pullback ⟨_, Transfer.div_mem_chart hX.isLinearSystem M.mem hs'⟩ ▸ (hw _).1 :)⟩
  have hσ : ∀ a ∈ 𝒳.moduliField N, σ a = a := fun a ha => by
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 (𝒳.fieldRange_val.ge (le_iSup 𝒳.moduliField N ha))
    obtain ⟨b, hb, h0, hbf⟩ := hX.exists_mul_mem_chart hg hs (hX.le ha)
    simpa [hu b hb, h0] using hu _ hbf
  have := 𝒳.isAlgebraic_moduliField N hg
  let τ : 𝒳.K →ₐ[𝒳.moduliField N] 𝒳.K := ⟨σ, fun a => hσ a a.2⟩
  rw [← Cover.map_map]
  exact ((𝒳.mapsTo_iff_fixes N hg ((AlgEquiv.ofBijective τ
    (Algebra.IsAlgebraic.algHom_bijective τ)).restrictScalars Qbar)).2 hσ).nonempty_presentation M.presentation

theorem exists_liesOver {y : ComplexPoint ι X t} (hy : y ∈ complexPoints ι X t 𝒳.interior) :
    ∃ (M : EtaleModel 𝒳 N X t) (u : M.A →+* ℂ), M.LiesOver u y ∧ u M.boundary ≠ 0 := by
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨w, rfl⟩ := Transfer.Point.comap_surjective 𝒳.val z
  obtain ⟨M₀, h₀⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨M, s, hw, hs, -, φ, hφ, e⟩ := hX.exists_isEtaleOver hg h₀
  replace e : ∀ f, M.embed (φ f) = 𝒳.val f := DFunLike.congr_fun e
  have hy : y.InChart s := ⟨hs.1, fun _ hf => hzy (hs.mem_stalk hf)⟩
  obtain ⟨u, hu, h⟩ := EtalePoints.exists_lift hφ (y.evalOn hy.2) M.centre.toRingHom fun f =>
    not_imp_not.1 fun (h : M.centre (φ f) ≠ 0) => by
      rw [← (hw _).2, e, ← Transfer.Point.value_comap] at h
      exact y.value_ne_zero (Transfer.Point.ne_zero_of_value_ne_zero _ h) (hy.2 f.2)
        (hzy (Transfer.Point.inv_mem_stalk (hs.mem_stalk f.2) h))
  exact ⟨⟨M, s, hs.1, φ, hφ, e⟩, u, ⟨hy, hu⟩,
    mt (h _) ((GenericCurve.mem_interior_iff hg (z := w.comap 𝒳.val) (fun _ => .rfl) hw).1 hz)⟩

variable {M} {M' : EtaleModel 𝒳 N X t} {u : M.A →+* ℂ} {u' : M'.A →+* ℂ} {y : ComplexPoint ι X t}

theorem LiesOver.nonempty_presentation (h : M.LiesOver u y) (h' : M'.LiesOver u' y)
    (hs : (M.cover.map u).IsSmooth g) (hs' : (M'.cover.map u').IsSmooth g) {C : GaloisCurve ℂ g (Deck N)}
    (j : C.Presentation (M.cover.map u)) : Nonempty (C.Presentation (M'.cover.map u')) := by
  have := 𝒳.isAlgebraic_moduliField N hg
  have := Prym.Embeddings.countable_of_fg (𝒳.fg_moduliField N hg)
  obtain ⟨O, x, _, hO⟩ := Prym.Embeddings.exists_place (M.embed : M.A →+* 𝒳.K) M.injective u
  let i : M.A →+* O := RingHom.codRestrict _ O fun a => (hO a).1
  have hi : ∀ f, x (i (M.pullback f)) = y f := fun f => (hO _).2.trans (h.value_eq f)
  have hy : ∀ f : Transfer.chart X t M'.s, ∃ h : 𝒳.val f ∈ O, x ⟨_, h⟩ = y f := fun f => by
    obtain ⟨b, hb, h0, hbf⟩ := (h.inChart.mem_ring_iff hX.isLinearSystem).1 (h'.inChart.2 f.2)
    obtain ⟨⟨c, hc⟩, e⟩ := (IsUnit.of_map x _ ((hi ⟨b, hb⟩).trans_ne h0).isUnit).dvd (a := i (M.pullback ⟨_, hbf⟩))
    obtain rfl : 𝒳.val f = c := by
      simpa [i, M.embed_pullback, y.ne_zero_of_value_ne_zero h0] using congrArg Subtype.val e
    refine ⟨hc, mul_left_cancel₀ h0 ?_⟩
    simpa only [map_mul, hi, y.value_mul b (h.inChart.2 hb) f (h'.inChart.2 f.2)] using congrArg x e.symm
  obtain ⟨T, _, l, r, η, v, hv, hlr, hl, rfl, rfl⟩ := EtalePoints.exists_component M'.etale_pullback
    ((𝒳.val.comp (Transfer.chart X t M'.s).val).toRingHom.codRestrict O fun f => (hy f).1)
    (e := O.subtype) Subtype.val_injective (x := x) (u := u') fun f => (h'.value_eq f).trans (hy f).2.symm
  obtain ⟨j'⟩ := M'.nonempty_presentation_generic hg hX (u := η.comp r) fun f =>
    (congrArg η (hlr f)).trans (RingHom.congr_fun hl _)
  have e : v.comp (l.comp i) = u := RingHom.ext fun a => (hO a).2
  rw [← e, ← Cover.map_map] at hs j
  rw [← Cover.map_map] at hs' j' ⊢
  obtain ⟨Δ, hΔ, -⟩ := hs'
  refine (GaloisCurve.Presentation.specialize hg hv ?_ j' hs hΔ j).2
  rw [Cover.map_map, ← RingHom.comp_assoc, hl]
  exact M.presentation

end EtaleModel
end MainClauses.AnabelianReciprocity.Forms.Hecke

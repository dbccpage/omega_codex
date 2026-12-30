import Gln.AlgebraicGeometry.Flattening.OpenBlowupPieces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory.Blowup

variable {S S' : Scheme.{u}}

lemma piece {I : S.IdealSheafData} {b : S' ⟶ S} (h : IsBlowup I b) : Piece I b := by
  refine ⟨h.cartier, fun Y a a' hc e => (h.univ Y _ hc).unique rfl e.symm,
    fun Y Z g k a hg _ _ z => ?_⟩
  obtain ⟨m, hm, -⟩ := h.univ Y g hg
  exact ⟨⊤, trivial, Scheme.Opens.ι ⊤ ≫ m, by rw [Category.assoc, hm]⟩

lemma cartier_top : IsCartier (⊤ : S.IdealSheafData) := by
  intro x
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  exact ⟨⟨V, hV⟩, hx, 1, one_mem _, by simp⟩

lemma cartier_off (I : S.IdealSheafData) (U : S.Opens) (h : Disjoint (U : Set S) I.support) :
    IsCartier (I.comap U.ι) := by
  have : I.comap U.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
      eq_bot_iff]
    intro x hx
    exact Set.disjoint_left.1 h x.2 hx
  rw [this]
  exact cartier_top

end FlatteningTheory.Blowup

namespace FlatteningTheory

theorem headBlowup (hC : CartierLocalCriterion.{u}) (hCo : RowCover.{u}) (hCh : RowChart.{u})
    (hPO : RowPieceOpen.{u}) (hG : RowPieceGlue.{u}) (hP : RowProper.{u}) : HeadBlowup.{u} := by
  intro S I
  constructor
  · refine hG S I (Σ V : S.affineOpens, I.ideal V) _ (fun i => chartMap I i.1 i.2.1)
      (fun i => hCh S I i.1 i.2.1 i.2.2) fun Y g hg y => ?_
    obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y) (U := ⊤) trivial
    obtain ⟨a, ha, W, hW, m, hm⟩ := hCo S Y I g hg ⟨V, hV⟩ _ (Ideal.span_eq _) y hx
    exact ⟨⟨⟨V, hV⟩, a, ha⟩, W, hW, m, hm⟩
  · intro S' b hb
    have p := Blowup.piece hb
    have hc : HasCharts I b := by
      intro V
      choose c hc _ using fun a : I.ideal V => hb.univ _ _ (hCh S I V a.1 a.2).cartier
      refine ⟨c, fun a => ⟨(hPO _ _ _ I b (c a) p).1 ?_, hc a⟩, fun T hT y hy => ?_⟩
      · rw [hc a]
        exact hCh S I V a.1 a.2
      · obtain ⟨a, ha, W, hW, m, hm⟩ := hCo S S' I b hb.cartier V T hT y hy
        have ha' : a ∈ I.ideal V := hT ▸ Ideal.subset_span ha
        have e : W.ι = m ≫ c ⟨a, ha'⟩ :=
          p.uniq _ _ _ (PieceOpen.isCartier_comap_comp_of_isOpenImmersion hC hb.cartier _) (by rw [Category.assoc, hc, hm])
        obtain ⟨y', hy'⟩ : ∃ y' : W.toScheme, W.ι y' = y := ⟨⟨y, hW⟩, rfl⟩
        refine ⟨⟨a, ha'⟩, ha, m y', ?_⟩
        rw [← Scheme.Hom.comp_apply, ← e, hy']
    refine ⟨hc, fun U hU => ?_, hP S S' I b hb hc⟩
    obtain ⟨s, hs, -⟩ := hb.univ _ _ (Blowup.cartier_off I U hU)
    exact PieceOpen.isIso_of_sec hC (t := 𝟙 S) (by rwa [Category.comp_id]) U s hs

end FlatteningTheory

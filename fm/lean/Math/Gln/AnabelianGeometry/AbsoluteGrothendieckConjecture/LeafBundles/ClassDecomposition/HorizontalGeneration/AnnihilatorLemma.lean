import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def stableTateIdealContainsOne (Y : leafFunctionData S L) (r : ℝ) : Prop :=
  ∀ J : Set (MvPowerSeries (Fin S.g) Cp), J ⊆ tateAlgebraEqualRadius Cp S.g r →
    (∀ a ∈ J, ∀ b ∈ J, a + b ∈ J) → (∀ f ∈ tateAlgebraEqualRadius Cp S.g r, ∀ b ∈ J, f * b ∈ J) →
    (∀ b ∈ J, Y.ds b ∈ J) → (∃ g ∈ tateAlgebraEqualRadius Cp S.g r, 1 + Y.sF * g ∈ J) →
    (1 : MvPowerSeries (Fin S.g) Cp) ∈ J

theorem ideal_exists (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g r) (hEE : E * E = E) (heE : N.B.e r * E = E)
    (hst : ∀ w ∈ subbundleSections N E r, N.B.na w ∈ subbundleSections N E r) (y : Cp) (k : ℕ)
    (hs : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hhs : ∀ j, hs j ∈ subbundleSections N E r ∧
      N.B.na (hs j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • hs j)
    (hmod : ∀ w ∈ subbundleSections N E r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp, ∃ m ∈ subbundleSections N E r,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • hs j + Y.sF • m) :
    ∃ J : Set (MvPowerSeries (Fin S.g) Cp), J ⊆ tateAlgebraEqualRadius Cp S.g r ∧
      (∀ a ∈ J, ∀ b ∈ J, a + b ∈ J) ∧ (∀ f ∈ tateAlgebraEqualRadius Cp S.g r, ∀ b ∈ J, f * b ∈ J) ∧
      (∀ b ∈ J, Y.ds b ∈ J) ∧ (∃ g ∈ tateAlgebraEqualRadius Cp S.g r, 1 + Y.sF * g ∈ J) ∧
      ∀ b ∈ J, ∀ v ∈ subbundleSections N E r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
        (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ b • v = ∑ j, f j • hs j := by
  classical
  set R := tateAlgebraEqualRadius Cp S.g r with hRdef
  let Hs : Submodule R (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) := Submodule.span R (Set.range hs)
  have hHs : ∀ v, v ∈ Hs ↔ ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp, (∀ j, f j ∈ R) ∧
      v = ∑ j, f j • hs j := by
    intro v
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨fun j => (c j : MvPowerSeries (Fin S.g) Cp), fun j => (c j).2, hc.symm⟩
    · rintro ⟨f, hf, hv⟩
      exact ⟨fun j => ⟨f j, hf j⟩, hv.symm⟩
  have hHs_na : ∀ u ∈ Hs, N.B.na u ∈ Hs := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := (hHs u).1 hu
    rw [map_sum]
    refine (hHs _).2 ⟨fun j => Y.ds (f j) + f j * MvPowerSeries.C y,
      fun j => R.add_mem (ds_mem_tateAlgebraEqualRadius hrad (hf j)) (R.mul_mem (hf j) (C_mem_tateAlgebraEqualRadius₇ r y)), ?_⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [N.B.nabla_leibniz r hrad _ (hf j) _ (hhs j).1.1, (hhs j).2, smul_smul, ← add_smul]
  let cols : Fin N.B.n → Fin N.B.n → MvPowerSeries (Fin S.g) Cp := fun i => fun l => E l i
  have hcol : ∀ i, cols i ∈ subbundleSections N E r := by
    intro i
    refine ⟨⟨fun l => hE l i, ?_⟩, ?_⟩
    · funext l
      have h := congrFun (congrFun heE l) i
      simpa [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    · funext l
      have h := congrFun (congrFun hEE l) i
      simpa [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  let Ms : Submodule R (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) := Submodule.span R (Set.range cols)
  have hMs_img : ∀ v ∈ Ms, v ∈ subbundleSections N E r := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hcol i
    | zero =>
      exact ⟨sec_zero_mem _ r, Matrix.mulVec_zero E⟩
    | add x z _ _ hx hz =>
      exact ⟨sec_add_mem hx.1 hz.1, by rw [Matrix.mulVec_add, hx.2, hz.2]⟩
    | smul a x _ hx =>
      refine ⟨sec_smul_mem a.2 hx.1, ?_⟩
      show E.mulVec ((a : MvPowerSeries (Fin S.g) Cp) • x) = (a : MvPowerSeries (Fin S.g) Cp) • x
      rw [Matrix.mulVec_smul, hx.2]
  have stabilizerImage_Ms : ∀ v ∈ subbundleSections N E r, v ∈ Ms := by
    intro v hv
    rw [← sum_smul_column_eq_of_mulVec_eq_self N hv.2]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem Ms (⟨v i, hv.1.1 i⟩ : R) (Submodule.subset_span ⟨i, rfl⟩)
  let Nq : Submodule R ((Fin N.B.n → MvPowerSeries (Fin S.g) Cp) ⧸ Hs) := Ms.map Hs.mkQ
  have hfg : Nq.FG := (Submodule.fg_span (Set.finite_range cols)).map _
  let sR : R := ⟨Y.sF, Y.leafCoord_mem r hrad⟩
  have hle : Nq ≤ (Ideal.span {sR}) • Nq := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨f, m, hm, hf, hvfm⟩ := hmod v (hMs_img v hv)
    have h1 : Hs.mkQ v = sR • Hs.mkQ m := by
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hHs]
      refine ⟨f, hf, ?_⟩
      show v - Y.sF • m = _
      rw [hvfm, add_sub_cancel_right]
    rw [h1]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) (Submodule.mem_map_of_mem (stabilizerImage_Ms m hm))
  obtain ⟨a, ha1, ha⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {sR}) Nq hfg hle
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 ha1
  let J : Set (MvPowerSeries (Fin S.g) Cp) :=
    {b | b ∈ R ∧ ∀ v ∈ subbundleSections N E r, b • v ∈ Hs}
  have hJR : J ⊆ R := fun b hb => hb.1
  have hJadd : ∀ a ∈ J, ∀ b ∈ J, a + b ∈ J := by
    intro a ha b hb
    refine ⟨R.add_mem ha.1 hb.1, fun v hv => ?_⟩
    rw [add_smul]
    exact Hs.add_mem (ha.2 v hv) (hb.2 v hv)
  have hJmul : ∀ f ∈ R, ∀ b ∈ J, f * b ∈ J := by
    intro f hf b hb
    refine ⟨R.mul_mem hf hb.1, fun v hv => ?_⟩
    rw [mul_smul]
    exact Hs.smul_mem (⟨f, hf⟩ : R) (hb.2 v hv)
  have hJds : ∀ b ∈ J, Y.ds b ∈ J := by
    intro b hb
    refine ⟨ds_mem_tateAlgebraEqualRadius hrad hb.1, fun v hv => ?_⟩
    have h1 : N.B.na (b • v) = Y.ds b • v + b • N.B.na v := N.B.nabla_leibniz r hrad b hb.1 v hv.1
    have h2 : Y.ds b • v = N.B.na (b • v) - b • N.B.na v := by rw [h1, add_sub_cancel_right]
    rw [h2]
    exact Hs.sub_mem (hHs_na _ (hb.2 v hv)) (hb.2 _ (hst v hv))
  have haJ : ((a : R) : MvPowerSeries (Fin S.g) Cp) ∈ J := by
    refine ⟨a.2, fun v hv => ?_⟩
    have h1 := ha (Hs.mkQ v) (Submodule.mem_map_of_mem (stabilizerImage_Ms v hv))
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  have hg' : 1 + Y.sF * (g : MvPowerSeries (Fin S.g) Cp) = ((a : R) : MvPowerSeries (Fin S.g) Cp) := by
    have h := congrArg (fun x : R => (x : MvPowerSeries (Fin S.g) Cp)) hg
    push_cast at h
    change (g : MvPowerSeries (Fin S.g) Cp) * Y.sF = (a : MvPowerSeries (Fin S.g) Cp) - 1 at h
    rw [mul_comm] at h
    rw [h]
    ring
  refine ⟨J, hJR, hJadd, hJmul, hJds, ⟨g, g.2, by rw [hg']; exact haJ⟩, fun b hb v hv => ?_⟩
  obtain ⟨f, hf, hwf⟩ := (hHs _).1 (hb.2 v hv)
  exact ⟨f, hf, hwf⟩

theorem annR_of_ideal (N : leafBundle S L Y)
    (hI : ∀ r ∈ admissibleNormRadii Cp p, stableTateIdealContainsOne Y r) : annihilatorLemmaAtRadius N := by
  intro r hrad E hE hEE heE _ hst y k hs hhs hmod w hw
  obtain ⟨J, hJR, hJadd, hJmul, hJds, hJg, hJ⟩ :=
    ideal_exists N hrad E hE hEE heE hst y k hs hhs hmod
  obtain ⟨f, hf, hwf⟩ := hJ 1 (hI r hrad J hJR hJadd hJmul hJds hJg) w hw
  rw [one_smul] at hwf
  exact ⟨f, hf, hwf⟩

theorem horizontalGeneration_of_stableTateIdealContainsOne (N : leafBundle S L Y)
    (hI : ∀ r ∈ admissibleNormRadii Cp p, stableTateIdealContainsOne Y r) : horizontalGeneration N :=
  horizontalGeneration_of_annihilatorLemmaAtRadius N (annR_of_ideal N hI)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Nakayama.FiniteGeneration

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem X_zero_mem_OP_top (S : W4Base p Cp G) : (MvPowerSeries.X 0 : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  show MvPowerSeries.IsRestricted S.rad (MvPowerSeries.X 0 : S.PS)
  rw [MvPowerSeries.X]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem Nak_thm (S : W4Base p Cp G) (L : LeafData S) : nakayamaWithNorm S L := by
  intro _ n _ JA _ hadd hmul hg
  obtain ⟨g, hgA, hgJ⟩ := hg
  classical
  have hsmul : ∀ (r : S.PolydiscTateAlgebra ⊤) (x : S.Ainf), r • x = S.mono 0 (r : S.PS) * x := fun r x => by
    show (r : S.PS) • x = _
    rw [Algebra.smul_def]
    rfl
  obtain ⟨F, hF, hrep⟩ := exists_finset_representatives_lat S n
  have h0lat : (0 : padicRationalSpace p S.h) ∈ S.lat n := (S.lat n).zero_mem
  have hmonoA : ∀ f ∈ S.PolydiscTateAlgebra ⊤, S.mono 0 f ∈ S.A n ⊤ := fun f hf => mono_mem_A_of_mem_lat_of_mem_OP h0lat hf
  have hJ0 : (0 : S.Ainf) ∈ JA := by
    have := hmul 0 (S.A n ⊤).zero_mem _ hgJ
    rwa [zero_mul] at this
  let J' : Submodule (S.PolydiscTateAlgebra ⊤) S.Ainf :=
    { carrier := JA
      add_mem' := fun ha hb => hadd _ ha _ hb
      zero_mem' := hJ0
      smul_mem' := fun r x hx => by
        rw [hsmul]
        exact hmul _ (hmonoA _ r.2) _ hx }
  let N : Submodule (S.PolydiscTateAlgebra ⊤) S.Ainf :=
    Submodule.span (S.PolydiscTateAlgebra ⊤) ((fun a => S.mono a (1 : S.PS)) '' (F : Set (padicRationalSpace p S.h)))
  have hNfg : N.FG := Submodule.fg_span (F.finite_toSet.image _)
  have hAN : ∀ x ∈ S.A n ⊤, x ∈ N := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mono_of_mem_OP S n F hF hrep x hx
    refine N.sum_mem fun a ha => ?_
    have : S.mono a (c a) = (⟨c a, hc a⟩ : S.PolydiscTateAlgebra ⊤) • S.mono a 1 := by
      rw [hsmul, mono_mul_mono_eq, zero_add, mul_one]
    rw [this]
    exact N.smul_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hNA : ∀ x ∈ N, x ∈ S.A n ⊤ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact mono_mem_A_of_mem_lat_of_mem_OP (hF a ha) (S.PolydiscTateAlgebra ⊤).one_mem
    | zero => exact (S.A n ⊤).zero_mem
    | add x y _ _ hx hy => exact (S.A n ⊤).add_mem hx hy
    | smul r x _ hx =>
      rw [hsmul]
      exact (S.A n ⊤).mul_mem (hmonoA _ r.2) hx
  let X0 : S.PolydiscTateAlgebra ⊤ := ⟨MvPowerSeries.X 0, X_zero_mem_OP_top S⟩
  have hle : N ≤ J' ⊔ (Ideal.span {X0}) • N := by
    intro x hx
    have hxA := hNA x hx
    have e : x = x * (1 + S.mono 0 (MvPowerSeries.X 0) * g) - S.mono 0 (MvPowerSeries.X 0) * (g * x) := by
      ring
    have e2 : S.mono 0 (MvPowerSeries.X 0) * (g * x) = X0 • (g * x) := by rw [hsmul]
    rw [e, e2]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact hmul x hxA _ hgJ
    · exact Submodule.smul_mem_smul (Ideal.subset_span rfl) (hAN _ ((S.A n ⊤).mul_mem hgA hxA))
  obtain ⟨r, hr1, hrN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hNfg le_rfl hle
  have h1N : (1 : S.Ainf) ∈ N := hAN 1 (S.A n ⊤).one_mem
  have hrJ : r • (1 : S.Ainf) ∈ JA := hrN (Submodule.smul_mem_pointwise_smul _ _ _ h1N)
  rw [hsmul, mul_one] at hrJ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr1
  refine ⟨c, c.2, ?_⟩
  have hc' : (c : S.PS) * MvPowerSeries.X 0 = (r : S.PS) - 1 := by
    have := congrArg Subtype.val hc
    exact this
  have : (1 + MvPowerSeries.X 0 * (c : S.PS)) = (r : S.PS) := by
    rw [mul_comm, hc']
    ring
  rw [this]
  exact hrJ

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

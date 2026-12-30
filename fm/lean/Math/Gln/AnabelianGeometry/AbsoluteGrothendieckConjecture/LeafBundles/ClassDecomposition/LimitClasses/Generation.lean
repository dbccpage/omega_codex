import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.UnitsAndAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Lattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem gen_abstract (N : leafBundle S L Y) (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (XP : Finset Cp) (lam : Cp → Cp)
    (Fc : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (c y : Cp)
    (hyc : congrModDisc S μ y c) {K : ℕ} (q : Fin K → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (u : Fin K → Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hq : ∀ m, q m = ∑ x ∈ XP.filter (fun x => congrModDisc S μ (lam x) c), u m x)
    (hu : ∀ m, ∀ x ∈ XP.filter (fun x => congrModDisc S μ (lam x) c),
      u m x ∈ subbundleSections N Fc r ∧ sectionGrowthLe N r (lam x) μ (u m x))
    (hspan : ∀ w ∈ subbundleSections N Fc r, ∃ f : Fin K → MvPowerSeries (Fin S.g) Cp,
      (∀ m, f m ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ m, f m • q m) :
    imageGeneratedBy N Fc r (sectionGrowthLe N r y μ) := by
  classical
  set XPc := XP.filter (fun x => congrModDisc S μ (lam x) c) with hXPc
  have hex : ∀ x ∈ XPc, ∃ a ∈ S.lat 0, ‖lam x - y - S.be a‖ ≤ μ := by
    intro x hx
    obtain ⟨a', ha', hle⟩ := congrModDisc_trans₂ h0 hsub (Finset.mem_filter.1 hx).2
      (congrModDisc_symm₂ h0 hsub hyc)
    obtain ⟨a, ha, rfl⟩ := ha'
    exact ⟨a, ha, hle⟩
  let b : Cp → padicRationalSpace p S.h := fun x => if h : x ∈ XPc then (hex x h).choose else 0
  have hb : ∀ x ∈ XPc, b x ∈ S.lat 0 ∧ ‖lam x - y - S.be (b x)‖ ≤ μ := by
    intro x hx
    simp only [b, dif_pos hx]
    exact (hex x hx).choose_spec
  have hbn : ∀ x ∈ XPc, -b x ∈ S.lat 0 := fun x hx => (S.lat 0).neg_mem (hb x hx).1
  have hua1 : ∀ x ∈ XPc, Y.ua (b x) * Y.ua (-b x) = 1 := by
    intro x hx
    rw [← Y.unit_add₂ _ (hb x hx).1 _ (hbn x hx), add_neg_cancel, Y.unit_zero₂]
  have hbeNeg : ∀ a : padicRationalSpace p S.h, S.be (-a) = -S.be a := by
    intro a
    have h1 := be_map_sub₂ S 0 a
    rw [zero_sub, be_map_zero₂, zero_sub] at h1
    exact h1
  let g : Fin K × Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp := fun t => Y.ua (-b t.2) • u t.1 t.2
  have hg : ∀ t ∈ (Finset.univ : Finset (Fin K)) ×ˢ XPc,
      g t ∈ subbundleSections N Fc r ∧ sectionGrowthLe N r y μ (g t) := by
    rintro ⟨m, x⟩ ht
    have hx : x ∈ XPc := (Finset.mem_product.1 ht).2
    obtain ⟨⟨hsec, hfix⟩, hslow⟩ := hu m x hx
    have hua := ua_mem_tateAlgebraEqualRadius (Y := Y) hrad (hbn x hx)
    obtain ⟨hsec', hslow'⟩ := sectionGrowthLe_add_be_ua_smul N hrad (hbn x hx) hua hsec hslow
    refine ⟨⟨hsec', ?_⟩, ?_⟩
    · show Fc.mulVec (Y.ua (-b x) • u m x) = Y.ua (-b x) • u m x
      rw [Matrix.mulVec_smul, hfix]
    · have hmv : ‖(lam x + S.be (-b x)) - y‖ ≤ μ := by
        rw [hbeNeg, show lam x + -S.be (b x) - y = lam x - y - S.be (b x) by ring]
        exact (hb x hx).2
      exact sectionGrowthLe_change_centre N hrad hmv hsec' hslow'
  set T := (Finset.univ : Finset (Fin K)) ×ˢ XPc with hT
  let eT := T.equivFin
  refine ⟨T.card, fun i => g (eT.symm i).1, fun i => hg _ (eT.symm i).2, fun w hw => ?_⟩
  obtain ⟨f, hf, hwf⟩ := hspan w hw
  refine ⟨fun i => f (eT.symm i).1.1 * Y.ua (b (eT.symm i).1.2), fun i => ?_, ?_⟩
  · have hx : (eT.symm i).1.2 ∈ XPc := (Finset.mem_product.1 (eT.symm i).2).2
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (hf _) (ua_mem_tateAlgebraEqualRadius (Y := Y) hrad (hb _ hx).1)
  · have hsum : ∑ i, (f (eT.symm i).1.1 * Y.ua (b (eT.symm i).1.2)) • g (eT.symm i).1 =
        ∑ t ∈ T, (f t.1 * Y.ua (b t.2)) • g t := by
      rw [← Finset.sum_coe_sort T]
      exact Equiv.sum_comp eT.symm (fun t : T => (f t.1.1 * Y.ua (b t.1.2)) • g t.1)
    rw [hsum, hwf, hT, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hq m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [g, smul_smul]
    rw [mul_assoc, hua1 x hx, mul_one]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

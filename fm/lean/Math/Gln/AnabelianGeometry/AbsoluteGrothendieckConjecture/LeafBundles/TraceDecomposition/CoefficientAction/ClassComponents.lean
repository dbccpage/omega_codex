import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNorm

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem gauss_le_qnorm_sum_mono (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    (hf : ∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) {b : padicRationalSpace p S.h} (hb : b ∈ s) :
    S.gauss (f b) ≤ S.qnorm (∑ c ∈ s, S.mono c (f c)) := by
  set x := ∑ c ∈ s, AddMonoidAlgebra.single c (f c) with hxdef
  have hxOP : ∀ a, x.coeff a ∈ S.PolydiscTateAlgebra ⊤ := by
    intro a
    rw [hxdef, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun c hc => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact hf c hc
    · exact Subring.zero_mem _
  have hmono : ∑ c ∈ s, S.mono c (f c) = Ideal.Quotient.mk (Ideal.span S.rel) x := by
    rw [hxdef, map_sum]
    rfl
  rw [hmono]
  unfold W4Base.qnorm
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y =
        Ideal.Quotient.mk (Ideal.span S.rel) x} := ⟨⟨x, hxOP, rfl⟩⟩
  refine le_ciInf fun y => ?_
  obtain ⟨y, hyOP, hyx⟩ := y
  have hpsi : aedeca_psi S b y = f b := by
    rw [← aedeca_psi_sum S hdist hb (f := f)]
    have hmem : y - x ∈ Ideal.span S.rel := Ideal.Quotient.eq.1 hyx
    have h0 := aedeca_psi_ideal S b hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [← hpsi]
  exact aedeca_psi_gauss_le S b hyOP

def finiteSumClassComponent (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (β : padicRationalSpace p S.h) : S.PS :=
  ∑ b ∈ s with classRepresentative S s b = β, f b * S.expLin (S.lin (b - β))

theorem sum_mono_eq_sum_classComponent (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS) :
    ∑ b ∈ s, S.mono b (f b) =
      ∑ β ∈ s.image (classRepresentative S s), S.mono β (finiteSumClassComponent S s f β) := by
  unfold finiteSumClassComponent
  simp_rw [groupRingMonomial_sum]
  rw [← sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem (classRepresentative S s) hb)
    (fun b => S.mono b (f b))]
  refine sum_congr rfl fun β _ => sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  obtain ⟨hbs, hrep⟩ := hb
  have hu := (classRepresentative_spec S hbs).2
  rw [hrep] at hu
  rw [← groupRingMonomial_add_eq_mul_expLin S ((mem_smallExponents_iff S).2 hu) β, add_sub_cancel]

theorem finiteSumClassComponent_mem (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (R : Subring S.PS) (hf : ∀ b ∈ s, f b ∈ R) (hE : ∀ t ∈ S.T, S.expLin (S.lin t) ∈ R)
    (β : padicRationalSpace p S.h) : finiteSumClassComponent S s f β ∈ R := by
  refine sum_mem fun b hb => mul_mem ?_ ?_
  · exact hf b (mem_filter.1 hb).1
  · rw [mem_filter] at hb
    have hu := (classRepresentative_spec S hb.1).2
    rw [hb.2] at hu
    exact hE _ ((mem_smallExponents_iff S).2 hu)

theorem exp_OP_top (S : W4Base p Cp G) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨isRestricted_expLin_of_small S ((mem_smallExponents_iff S).1 ht),
    fun _ => Subfield.mem_top _⟩

theorem finiteSumClassComponent_le (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) {β : padicRationalSpace p S.h} (hβ : β ∈ s.image (classRepresentative S s)) :
    S.gauss (finiteSumClassComponent S s f β) ≤ S.qnorm (∑ b ∈ s, S.mono b (f b)) := by
  rw [sum_mono_eq_sum_classComponent]
  exact gauss_le_qnorm_sum_mono S _ _ (classRepresentative_dist S s)
    (fun β' _ => finiteSumClassComponent_mem S s f (S.PolydiscTateAlgebra ⊤) hf (fun _ ht => exp_OP_top S ht) β') hβ

theorem qnorm_sum_mono_le₂ (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ β ∈ s.image (classRepresentative S s), S.gauss (finiteSumClassComponent S s f β) ≤ M) :
    S.qnorm (∑ b ∈ s, S.mono b (f b)) ≤ M := by
  set R := s.image (classRepresentative S s) with hR
  set y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
    ∑ β ∈ R, AddMonoidAlgebra.single β (finiteSumClassComponent S s f β) with hy
  have hcoeff : ∀ v, y.coeff v = if v ∈ R then finiteSumClassComponent S s f v else 0 := by
    intro v
    rw [hy, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [sum_ite_eq']
  have hval : ∀ v, y.coeff v ∈ S.PolydiscTateAlgebra ⊤ := by
    intro v
    rw [hcoeff]
    split_ifs with hv
    · exact finiteSumClassComponent_mem S s f (S.PolydiscTateAlgebra ⊤) hf (fun _ ht => exp_OP_top S ht) v
    · exact zero_mem _
  have hmk : Ideal.Quotient.mk (Ideal.span S.rel) y = ∑ b ∈ s, S.mono b (f b) := by
    rw [sum_mono_eq_sum_classComponent, hy, map_sum]
    rfl
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.qnorm_le_repNorm S hval hmk).trans ?_
  refine Real.iSup_le (fun v => ?_) hM
  rw [hcoeff]
  split_ifs with hv
  · exact h v hv
  · rw [W4Base.gauss, MvPowerSeries.gaussNorm_zero _ _ norm_zero]; exact hM

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition

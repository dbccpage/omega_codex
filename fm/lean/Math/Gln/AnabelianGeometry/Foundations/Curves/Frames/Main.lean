import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FunctionsOfEachOrder

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem fr_of (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hAv : PlaceDivisorSixthStatement) : Fr := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have norms_le_uniformBound : ∀ E : C.Dv, 2 * (C.g : ℤ) - 1 ≤ E.deg → (C.ℓ E : ℤ) = E.deg + 1 - C.g :=
    fun E hE => PadicSections.G.RiemannRochFunctionOrders.riemannRoch_finrank_eq_of_le_deg hF C.g hg E hE
  have hdS : ∀ E : C.Dv, E.deg = E.sum fun _ n => n := by
    intro E; unfold B.HDiv.deg; simp [hdeg1]
  have hdsub : ∀ E E' : C.Dv, (E - E').deg = E.deg - E'.deg := fun E E' =>
    map_sub (B.degHom Ω C.F) E E'
  have hdpnt : ∀ V : C.CurvePlace₂, (C.pnt V).deg = 1 := by
    intro V; rw [hdS]; simp [Cv.pnt]
  have hdns : ∀ (j : ℕ) (E : C.Dv), (j • E).deg = j * E.deg := by
    intro j E
    have := map_nsmul (B.degHom Ω C.F) j E
    rw [nsmul_eq_mul] at this
    exact this
  have hdsum : ∀ (s : Finset ℕ) (f : ℕ → C.Dv), B.HDiv.deg (∑ i ∈ s, f i) = ∑ i ∈ s, B.HDiv.deg (f i) :=
    fun s f => map_sum (B.degHom Ω C.F) f s
  obtain ⟨Q0, -, hQ0, -⟩ := hAv p K k Ω hp hU C hC ∅ ∅
  obtain ⟨P, hPk⟩ : ∃ P, C.IsRationalPointOver (k0 K k Ω) P := ⟨Q0 0, (hQ0 0).1⟩
  obtain ⟨Q, -, hQ, hℓQ⟩ := hAv p K k Ω hp hU C hC {(2 * C.g - 1) • C.pnt P} ∅
  have hE : B.HDiv.deg ((2 * C.g - 1) • C.pnt P) = 2 * (C.g : ℤ) - 1 := by
    rw [hdns, hdpnt]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * C.g)]; ring
  have hℓE := norms_le_uniformBound _ hE.ge
  rw [hE] at hℓE
  have hℓ0 : C.ℓ ((2 * C.g - 1) • C.pnt P - ∑ i ∈ Finset.range C.g, C.pnt (Q i)) = 0 := by
    rw [hℓQ _ (Finset.mem_singleton_self _) C.g]
    omega
  have hdeg0 : B.HDiv.deg ((2 * C.g - 1) • C.pnt P - ∑ i ∈ Finset.range C.g, C.pnt (Q i)) =
      (C.g : ℤ) - 1 := by
    rw [hdsub, hE, hdsum]; simp [hdpnt]; ring
  choose tt htt0 httV htt using (hGn p K k Ω hp hU C hC).1
  refine ⟨(⟨fun V => tt V - algebraMap Ω C.F (C.vl V (tt V)), htt, WellOrderingRel, inferInstance,
    (2 * C.g - 1) • C.pnt P - ∑ i ∈ Finset.range C.g, C.pnt (Q i), hdeg0, hℓ0⟩ : C.Frm), ?_, ?_⟩
  · intro V hV
    by_contra hno
    apply Finsupp.mem_support_iff.1 hV
    have hVP : V ≠ P := fun h => hno (h ▸ hPk)
    have hVQ : ∀ i, Q i ≠ V := fun i h => hno (h ▸ (hQ i).1)
    simp [Cv.pnt, Finsupp.finsetSum_apply, Finsupp.single_apply, hVQ, Ne.symm hVP]
  · intro L V hV _
    have hmem := (hPv p K k Ω hp hU C hC L V).1 hV (tt V) (htt0 V) (httV V)
    exact Subfield.sub_mem _ (Subfield.subset_closure (Or.inl (htt0 V)))
      (Subfield.subset_closure (Or.inr ⟨_, hmem, rfl⟩))

end PadicSections.G.ThetaVarieties

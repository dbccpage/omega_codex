import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamily
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Primitive
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem existsRiemannRochSpanningFamily_of_ra (hRa : PlaceDivisorFifthStatement) : ExistsRiemannRochSpanningFamily := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  set L := k0 K k Ω
  set X : C.Dv := p • C.PlaceSumDivisor₂ Q with hX
  set U := B.LSp X with hUdef
  have hX0 : 0 ≤ X := fun V => by
    have := sumOfPoints_nonneg C Q V
    simp only [hX, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    positivity
  obtain ⟨G, hG, hGpt, -⟩ := hRa p K k Ω hp hU C hC L
  have hXG : X ∈ G := G.nsmul_mem (G.sum_mem fun j _ => hGpt _ (hQ.2.1 j)) p
  have hOvr : U = Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L) := by
    have := (hG X).1 hXG 0
    simpa [Cv.nInf, Cv.IsSpannedOverSubfield] using this
  have hdp : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 :=
    fun V => PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
  have hdegX : B.HDiv.deg X = (p : ℤ) * C.g := by
    have : B.degHom Ω C.F X = (p : ℤ) * C.g := by
      simp only [hX, Cv.PlaceSumDivisor₂, map_nsmul, map_sum, hdp]
      simp
    exact this
  obtain ⟨hRR, hdK⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC Δ
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hp2 : 2 ≤ p := hp.two_le
  have hℓK : C.ℓ (Δ.K₀ - X) = 0 := by
    apply PadicSections.G.Mv.PointDivisorDegreeEll.ell_zero_of_neg hC
    have : B.HDiv.deg (Δ.K₀ - X) = B.HDiv.deg Δ.K₀ - B.HDiv.deg X := by
      have := map_sub (B.degHom Ω C.F) Δ.K₀ X
      exact this
    rw [this, hdK, hdegX]
    have : (2 : ℤ) * C.g ≤ (p : ℤ) * C.g := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp2) (by positivity)
    omega
  have hℓX : (C.ℓ X : ℤ) = 1 + (C.g : ℤ) * ((p : ℤ) - 1) := by
    have h := hRR X
    rw [hℓK, hdegX] at h
    push_cast at h
    linarith
  have hfd : FiniteDimensional Ω U := (hC.2.1.1 X).1
  have h1U : (1 : C.F) ∈ U := by
    rw [hUdef, mem_riemannRochSpace_iff₂]
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    exact (valuation_unif_zpow_le_iff₄ ht _ _).2 (by have := hX0 V; simp at this ⊢; omega)
  set S : Set C.F := (U : Set C.F) ∩ C.FunctionSubfieldOver L with hS
  have h1S : (1 : C.F) ∈ S := ⟨h1U, (C.FunctionSubfieldOver L).one_mem⟩
  have hli1 : LinearIndepOn Ω id ({1} : Set C.F) := (linearIndepOn_singleton_iff Ω).mpr one_ne_zero
  obtain ⟨T, hTS, h1T, hST, hliT⟩ := exists_linearIndepOn_id_extension hli1
    (Set.singleton_subset_iff.mpr h1S)
  have h1T' : (1 : C.F) ∈ T := h1T rfl
  have hTU : T ⊆ U := fun x hx => (hTS hx).1
  have hspan : Submodule.span Ω T = U := by
    refine le_antisymm (Submodule.span_le.mpr hTU) ?_
    rw [hOvr]
    exact Submodule.span_le.mpr hST
  have hli : LinearIndependent Ω ((↑) : T → C.F) := hliT
  have hfdT : FiniteDimensional Ω (Submodule.span Ω (Set.range ((↑) : T → C.F))) := by
    rw [Subtype.range_coe, hspan]; exact hfd
  have hfin : Finite T := Module.Finite.finite_basis (Module.Basis.span hli)
  have : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T = 1 + C.g * (p - 1) := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan] at h1
    have h2 : (C.ℓ X : ℤ) = (Fintype.card T : ℤ) := by
      unfold Cv.ℓ; rw [← hUdef, h1]
    rw [hℓX] at h2
    have : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by push_cast [Nat.one_le_iff_ne_zero.mpr hp.ne_zero]; ring
    rw [this] at h2
    exact_mod_cast h2.symm
  set Tf : Finset C.F := T.toFinset with hTf
  set Tf' := Tf.erase 1 with hTf'
  have hcard' : Tf'.card = C.g * (p - 1) := by
    rw [hTf', Finset.card_erase_of_mem (by simpa [hTf] using h1T'), hTf, Set.toFinset_card, hcard]
    omega
  have hc : Fintype.card (Fin C.g × Fin (p - 1)) = Fintype.card Tf' := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hcard']
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun m => ((e m : Tf') : C.F), fun m => ?_, fun h hh => ?_⟩
  · have hm : ((e m : Tf') : C.F) ∈ T := by
      have := (e m).2
      simp only [hTf', hTf, Finset.mem_erase, Set.mem_toFinset] at this
      exact this.2
    exact ⟨(hTS hm).2, (hTS hm).1⟩
  · have hTe : T = insert 1 (Set.range fun m => ((e m : Tf') : C.F)) := by
      ext x
      constructor
      · intro hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          have hxT : x ∈ Tf' := by simp [hTf', hTf, hx1, hx]
          obtain ⟨m, hm⟩ := e.surjective ⟨x, hxT⟩
          exact ⟨m, by simp only [hm]⟩
      · rintro (rfl | ⟨m, rfl⟩)
        · exact h1T'
        · have := (e m).2
          simp only [hTf', hTf, Finset.mem_erase, Set.mem_toFinset] at this
          exact this.2
    have hh' : h ∈ U := hh
    rw [← hspan, hTe, Submodule.mem_span_insert] at hh'
    obtain ⟨a, z, hz, rfl⟩ := hh'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hz
    exact ⟨a, c, by rw [← hc, Algebra.smul_def, mul_one]⟩

end PadicSections.G

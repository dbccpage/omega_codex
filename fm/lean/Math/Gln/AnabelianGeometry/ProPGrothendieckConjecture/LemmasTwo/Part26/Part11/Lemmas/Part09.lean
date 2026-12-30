import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Polynomial IntermediateField ProPGrothendieck.CurveTowers AbsoluteGrothendieck
open AbsoluteGrothendieck.L0 (Qb)
theorem cuspedCurveExamples_holds : CuspedCurveExamples := by
  classical
  intro q hq q2 H
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, nf, _, _, _, _, _, x, y, hM, hG, -, -⟩ := exists_hyperelliptic_curve_over_numberField (p := 0) (r := 0) (Φ := X ^ (2 * 0 + 1) + C 1) ((isMonicOfDegree_X_pow ℤ _).add_right (by rw [natDegree_C]; omega)) (by simp) (C.c0_pol (by simp))
  generalize K⟮x, y⟯ = M at hM hG
  let A := algebraicClosure K Ω
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K _
  let ι : A →+* PadicAlgCl q := (IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl q).toRingHom
  obtain ⟨L, _, m⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  obtain ⟨D, -, cD, na⟩ := exists_superset_not_commutator_le_nu (p := q) hM ⟨L, _, _, IntermediateField.fg_of_noetherian _, ⟨(ι.comp (algebraMap K A)).codRestrict L m⟩⟩
  obtain ⟨P, E, _, _, _, _, _, _, j, π, h, i, 𝓘, cj, ij, cπ, sπ, kπ, mc, ci, si, hj, hr⟩ := exists_curve_group_extension (p := q) Set.univ (A.val : A →ₐ[K] Ω) cD na
  have nM := Ge_normal₃ M
  have sub := H q K A P E 𝓘 j π q2 ⟨cj, ij, cπ, sπ, kπ⟩ (fun e x hx => by
    obtain ⟨s, rfl⟩ := si e
    obtain ⟨I, mI, xI⟩ := hx
    obtain ⟨V, v, rfl⟩ := mc.2.2.2.2.2.le mI
    obtain ⟨t, ht, rfl⟩ := xI
    obtain ⟨V', v', -, c'⟩ := klS (C := ∅) (u := ⟨s * t.1 * s⁻¹, nM.conj_mem _ t.2 s⟩) s rfl ⟨V, v, fun o => o, ht⟩
    exact ⟨h ⟨s * t.1 * s⁻¹, nM.conj_mem _ t.2 s⟩, ⟨_, mc.2.2.2.2.2.ge ⟨V', v', rfl⟩, _, c', rfl⟩, by rw [hj, hj, map_mul, map_mul, map_inv]⟩) rfl
    ⟨K, A, _, _, _, inferInstance, ⟨ι⟩, Ω, _, _, ‹_›, M, D, A.val, h, mc, fun _ _ _ _ f => f.elim⟩ ⟨Ω, _, _, ‹_›, M, D, A.val, h, i, mc, ci, si, hj, hr⟩
  have inert : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ NuS M D Set.univ := fun V v s hs =>
    mc.2.2.2.1.le (show h s = 1 from sub ⟨_, mc.2.2.2.2.2.ge ⟨V, v, rfl⟩, s, hs, rfl⟩)
  obtain ⟨G₀, _, _, _, _, a, b, h₀, pre, c₀, s₀, k₀⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS Set.univ hM ⟨ι⟩ hG
  obtain ⟨u, w, uw⟩ := mc.2.2.2.2.1
  refine uw (Subgroup.mem_sInf.2 fun U hU => ?_)
  have := hM.2.2.2.1
  have := compactSpace_Ge M
  have := hU.1
  have := U.quotient_finite_of_isOpen hU.2.1
  have le : NuS M ∅ Set.univ ≤ U := sInf_le ⟨hU.1, hU.2.1, fun _ _ _ => trivial, fun V v _ s hs =>
    (sInf_le ⟨hU.1, hU.2.1, fun _ _ _ => trivial, hU.2.2.2⟩ : NuS M D Set.univ ≤ U) (inert V v s hs)⟩
  let t : G₀ →* Ge M ⧸ U := h₀.liftOfSurjective s₀ ⟨QuotientGroup.mk' U, fun s hs => (QuotientGroup.eq_one_iff s).2 (le (k₀.le hs))⟩
  have e : ∀ s, t (h₀ s) = QuotientGroup.mk' U s := fun s => h₀.liftOfRightInverse_comp_apply _ _ _ s
  have := QuotientGroup.discreteTopology hU.2.1
  have lt : IsLocallyConstant t := fun S => (c₀.isClosedMap.isQuotientMap c₀ s₀).isOpen_preimage.1 (by
    rw [← Set.preimage_comp, show t ∘ h₀ = QuotientGroup.mk' U from funext e]
    exact (isOpen_discrete S).preimage QuotientGroup.continuous_mk)
  have t1 : t = 1 := (pre.2 _ (fun _ _ _ => trivial) (t ∘ a) (t ∘ b) (by simp [ProPGrothendieck.rel])).unique ⟨lt, rfl, rfl⟩ ⟨IsLocallyConstant.const 1, funext fun z => z.elim0, funext fun z => z.elim0⟩
  exact (QuotientGroup.eq_one_iff _).1 ((e _).symm.trans (by rw [t1]; rfl))
end ProPGrothendieck.MotivicMarkedExtensions.T1.K

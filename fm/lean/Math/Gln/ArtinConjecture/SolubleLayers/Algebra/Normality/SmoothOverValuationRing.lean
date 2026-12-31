import Mathlib
open IsLocalRing
namespace ArtinSoluble.ValuationRingAlgebras.ValSmooth
variable (O B : Type) [CommRing O] [IsDomain O] [ValuationRing O] [CommRing B] [Algebra O B]
  [Module.IsTorsionFree O B] [Algebra.FiniteType O B]

theorem flat (M : Type) [AddCommGroup M] [Module O M] [Module.IsTorsionFree O M] : Module.Flat O M :=
  Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 ‹_›)

open MvPolynomial in
theorem exists_fg {R k : Type} [CommRing R] [Field k] (ρ : R →+* k) (hρ : Function.Surjective ρ) {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R)) :
    ∃ J : Ideal (MvPolynomial (Fin d) R), J.FG ∧ J ≤ I ∧ ∀ n, ∀ f ∈ I, f.totalDegree ≤ n → ∃ r, f - r ∈ J ∧ r.totalDegree ≤ n ∧ map ρ r = 0 := by
  have m : MonomialOrder.{0, 0} (Fin d) := .lex
  let w := fun f : MvPolynomial (Fin d) R => (m.degree (map ρ f), f.totalDegree - (m.degree (map ρ f)).degree)
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset (MvPolynomial (Fin d) R), (∀ f ∈ s, f ∈ I ∧ map ρ f ≠ 0) ∧ ∀ f, f ∈ I ∧ map ρ f ≠ 0 → ∃ g ∈ s, w g ≤ w f := by
    by_contra! H
    obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists _ _ H
    obtain ⟨i, j, h, h'⟩ := wellQuasiOrdered_le (w ∘ f)
    exact hf i j h h'
  have le : Ideal.span s ≤ I := Ideal.span_le.2 fun f h => (s1 f h).1
  have dg : ∀ f, map ρ f ≠ 0 → (m.degree (map ρ f)).degree ≤ f.totalDegree := fun f h =>
    le_totalDegree (support_map_subset ρ f (m.degree_mem_support h))
  refine ⟨_, ⟨s, rfl⟩, le, fun n f hf hn => ?_⟩
  induction f using (InvImage.wf (fun f => m.toSyn (m.degree (map ρ f))) wellFounded_lt).induction with | _ f ih
  by_cases f0 : map ρ f = 0
  · exact ⟨f, by simp, hn, f0⟩
  obtain ⟨g, hg, l1, l2⟩ := s2 f ⟨hf, f0⟩
  dsimp only [w] at l1 l2
  have u := (m.leadingCoeff_ne_zero_iff.2 (s1 g hg).2).isUnit
  obtain ⟨j, j1, j2, j3⟩ : ∃ j ∈ Ideal.span s, (f - j).totalDegree ≤ n ∧ map ρ (f - j) = m.reduce u (map ρ f) := by
    obtain ⟨a, ha⟩ := hρ (u.unit⁻¹ * m.leadingCoeff (map ρ f))
    refine ⟨monomial (m.degree (map ρ f) - m.degree (map ρ g)) a * g, Ideal.mul_mem_left _ _ (Ideal.subset_span hg),
      (totalDegree_sub _ _).trans (max_le hn ((totalDegree_mul _ _).trans ?_)), by simp [MonomialOrder.reduce, ha]⟩
    have h1 : _ ≤ (m.degree (map ρ f) - m.degree (map ρ g)).degree := totalDegree_monomial_le (m.degree (map ρ f) - m.degree (map ρ g)) a
    have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le l1)
    rw [map_add] at h2
    have := dg f f0; have := dg g (s1 g hg).2; omega
  by_cases d0 : m.degree (map ρ f) = 0
  · refine ⟨f - j, by simpa, j2, ?_⟩
    have e1 := m.eq_C_of_degree_eq_zero d0
    have e2 := m.eq_C_of_degree_eq_zero (nonpos_iff_eq_zero.1 (l1.trans d0.le))
    have e3 := congrArg (C (σ := Fin d)) u.val_inv_mul
    rw [map_mul, map_one, ← e2] at e3
    rw [j3, MonomialOrder.reduce, d0, zero_tsub, monomial_zero', map_mul, ← e1]
    linear_combination -map ρ f * e3
  obtain ⟨r, r1, r2⟩ := ih (f - j) (by rw [InvImage, j3]; exact m.degree_reduce_lt u l1 d0) (sub_mem hf (le j1)) j2
  exact ⟨r, by convert add_mem r1 j1 using 1; ring, r2⟩

theorem finitePresentation : Algebra.FinitePresentation O B := by
  obtain ⟨d, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType O B›
  obtain ⟨J, fg, le, hJ⟩ := exists_fg (residue O) residue_surjective (RingHom.ker π.toRingHom)
  refine .of_surjective hπ ((le_antisymm le fun f hf => ?_) ▸ fg)
  let V := MvPolynomial.restrictTotalDegree (Fin d) O f.totalDegree
  have hV : ∀ g, g ∈ V ↔ _ := MvPolynomial.mem_restrictTotalDegree _ _
  have fin : (V ⊓ LinearMap.ker π.toLinearMap).FG := by
    let l := π.toLinearMap ∘ₗ V.subtype
    have := flat O (LinearMap.range l)
    have : Module.Free O (LinearMap.range l) := Module.free_of_flat_of_isLocalRing
    have := Module.finitePresentation_of_projective O (LinearMap.range l)
    have := (Module.FinitePresentation.fg_ker l.rangeRestrict l.surjective_rangeRestrict).map V.subtype
    rwa [LinearMap.ker_rangeRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype] at this
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N := J.restrictScalars O) fin (maximalIdeal_le_jacobson _) (fun g hg => ?_) ⟨(hV f).2 le_rfl, hf⟩
  obtain ⟨r, h1, h2, h3⟩ := hJ _ g hg.2 ((hV g).1 hg.1)
  refine Submodule.mem_sup.2 ⟨g - r, h1, r, ?_, sub_add_cancel _ _⟩
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (r.support.finite_toSet.image fun i => r.coeff i))).principal
  have am : a ∈ maximalIdeal O := by
    rw [← Submodule.span_singleton_le_iff_mem, ← ha, Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩
    exact (residue_eq_zero_iff _).1 (by rw [← MvPolynomial.coeff_map, h3]; rfl)
  obtain ⟨s, rfl⟩ := (MvPolynomial.C_dvd_iff_dvd_coeff a r).2 fun i => by
    by_cases h : r.coeff i = 0
    exacts [h ▸ dvd_zero a, Ideal.mem_span_singleton.1 (ha.le (Submodule.subset_span ⟨i, MvPolynomial.mem_support_iff.2 h, rfl⟩))]
  by_cases a0 : a = 0
  · simp [a0]
  rw [MvPolynomial.C_mul'] at h1 h2 ⊢
  rw [MvPolynomial.totalDegree, MvPolynomial.support_smul_eq a0] at h2
  exact Submodule.smul_mem_smul am ⟨(hV s).2 h2, by simpa [show π g = 0 from hg.2, a0] using le h1⟩

theorem exists_smooth [PerfectField (ResidueField O)] (h : ((maximalIdeal O).map (algebraMap O B)).IsPrime) :
    ∃ f ∉ (maximalIdeal O).map (algebraMap O B), Algebra.Smooth O (Localization.Away f) := by
  have := finitePresentation O B
  have := flat O B
  generalize hq : (maximalIdeal O).map (algebraMap O B) = q at *
  suffices Algebra.IsSmoothAt O q from Algebra.IsSmoothAt.exists_notMem_smooth O q
  have e : (maximalIdeal O).map (algebraMap O (Localization.AtPrime q)) = maximalIdeal _ := by
    rw [IsScalarTower.algebraMap_eq O B, ← Ideal.map_map, hq, Localization.AtPrime.map_eq_maximalIdeal]
  have : IsLocalHom (algebraMap O (Localization.AtPrime q)) := ⟨fun a h => by_contra fun ha => e.le (Ideal.mem_map_of_mem _ ha) h⟩
  have key : ∀ (T : Type) [CommRing T] [Algebra (ResidueField O) T] [Algebra.EssFiniteType (ResidueField O) T], IsField T →
      Algebra.FormallySmooth (ResidueField O) T := fun T _ _ _ h => letI := h.toField; .of_perfectField
  have := key (TensorProduct O (ResidueField O) (Localization.AtPrime q))
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Localization.AtPrime q) (maximalIdeal O)).symm.toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (by rw [e]; infer_instance)))
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor q.primeCompl

end ArtinSoluble.ValuationRingAlgebras.ValSmooth

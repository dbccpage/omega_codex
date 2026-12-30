import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.PadicIntegersFreeProP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem prod_commutator_map {G H : Type} [Group G] [Group H] (ψ : G →* H) {g : ℕ} (α β : Fin g → G) :
    (List.ofFn fun i => ψ (α i) * ψ (β i) * (ψ (α i))⁻¹ * (ψ (β i))⁻¹).prod =
      ψ (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod := by
  rw [map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

theorem eq_one_of_hom_eq_zero_of_rank_le_one {d : ℕ} (hd : d ≤ 1) (x : Fin d → (⊤ : Subgroup Φ)) (hP : ProP p Φ)
    (hx : FreeSys p ⊤ d x) (r : Φ) (hr : ∀ l : Φ → ℤ_[p], IsHom p ⊤ l → l r = 0) : r = 1 := by
  have hA := AbsoluteGrothendieck.FreeProPHodgeTateWeights.free_basis_exists_homs p Φ ⊤ d x isOpen_univ hx
  obtain ⟨f0, -, hu⟩ := hA.1 Φ hP (fun i => (x i : Φ))
  have hsub : (⊤ : Subgroup Φ).subtype = f0 := hu _ ⟨continuous_subtype_val, fun i => rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have h1 : (1 : (⊤ : Subgroup Φ) →* Φ) = f0 := hu _ ⟨continuous_const, fun i => i.elim0⟩
    have := DFunLike.congr_fun (hsub.trans h1.symm) ⟨r, Subgroup.mem_top r⟩
    simpa using this
  · obtain ⟨f, ⟨hfc, hfadd⟩, hf1⟩ := (hA.2.1 (fun _ => 1)).exists
    have hf0 : f 1 = 0 := by
      have h := hfadd 1 1
      rw [one_mul] at h
      simpa using h
    let f' : (⊤ : Subgroup Φ) →* Multiplicative ℤ_[p] :=
      { toFun := fun v => Multiplicative.ofAdd (f v)
        map_one' := by simp [hf0]
        map_mul' := fun u v => by simp [hfadd] }
    obtain ⟨e, hec, he1⟩ := AbsoluteGrothendieck.CrossedHomProP.Inst.exists_padicInt_continuous_hom_apply_one p hP (x 0 : Φ)
    have h2 : e.comp f' = f0 := hu _ ⟨hec.comp (continuous_ofAdd.comp hfc), fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show e (Multiplicative.ofAdd (f (x 0))) = _
      rw [hf1 0, he1]⟩
    have hl : IsHom p (⊤ : Subgroup Φ) (fun y => f ⟨y, Subgroup.mem_top y⟩) :=
      ⟨(hfc.comp (continuous_id.subtype_mk _)).continuousOn, fun a _ b _ => hfadd ⟨a, Subgroup.mem_top a⟩ ⟨b, Subgroup.mem_top b⟩⟩
    have hr0 := hr _ hl
    have h3 := DFunLike.congr_fun (hsub.trans h2.symm) ⟨r, Subgroup.mem_top r⟩
    have h4 : (r : Φ) = e (Multiplicative.ofAdd (f ⟨r, Subgroup.mem_top r⟩)) := h3
    rw [h4]
    have h5 : f ⟨r, Subgroup.mem_top r⟩ = 0 := hr0
    rw [h5, ofAdd_zero, map_one]

theorem surface_presentation_descends_to_quotient {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [T2Space Γ] (q : Φ →* Γ) (hqc : Continuous q) (hqs : Function.Surjective q) {r : Φ}
    (hcl : (Subgroup.normalClosure {r}).topologicalClosure = q.ker) {g : ℕ} {α β : Fin g → Φ}
    (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β ![r⁻¹]) :
    ∃ (a b : Fin g → (⊤ : Subgroup Γ)), 1 ≤ g ∧ IsProPSurfacePresentation p g a b := by
  classical
  obtain ⟨-, h3, hrel, hU⟩ := hM
  have hC : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = r := by
    have h := hrel
    simp only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, List.prod_cons,
      List.prod_nil, mul_one] at h
    exact mul_inv_eq_one.mp h
  let Q : Φ →* (⊤ : Subgroup Γ) := q.codRestrict ⊤ (fun _ => Subgroup.mem_top _)
  have hQc : Continuous Q := hqc.subtype_mk _
  have hQs : Function.Surjective Q := fun y => by
    obtain ⟨u, hu⟩ := hqs y
    exact ⟨u, Subtype.ext hu⟩
  have hqr : q r = 1 := by
    rw [← MonoidHom.mem_ker, ← hcl]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  refine ⟨fun i => Q (α i), fun i => Q (β i), by omega, ?_, ?_⟩
  · show (List.ofFn fun i => Q (α i) * Q (β i) * (Q (α i))⁻¹ * (Q (β i))⁻¹).prod = 1
    rw [prod_commutator_map Q α β, hC]
    exact Subtype.ext hqr
  · intro P _ _ hPp α' β' hrel'
    obtain ⟨t, ⟨htl, hta, htb, htx⟩, htu⟩ := hU P hPp α' β' ![1] (by
      simp only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, List.prod_cons,
        List.prod_nil, mul_one, hrel'])
    have htr : t r = 1 := by
      have h := htx 0
      simp only [Matrix.cons_val_zero, map_inv, inv_eq_one] at h
      exact h
    have hker : q.ker ≤ t.ker := by
      rw [← hcl]
      apply Subgroup.topologicalClosure_minimal _
        (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr htr)))
      rw [MonoidHom.coe_ker]
      exact htl.isClosed_fiber 1
    let t' : Γ →* P := q.liftOfSurjective hqs ⟨t, hker⟩
    have ht' : ∀ u, t' (q u) = t u := fun u => q.liftOfRightInverse_comp_apply _ _ _ u
    have ht'l : IsLocallyConstant t' := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro c
      have he : (t' ⁻¹' {c})ᶜ = q '' (t ⁻¹' {c})ᶜ := by
        ext y
        obtain ⟨u, rfl⟩ := hqs y
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · intro h
          exact ⟨u, by rwa [← ht' u], rfl⟩
        · rintro ⟨v, hv, hvu⟩
          rw [← hvu, ht']
          exact hv
      rw [← isClosed_compl_iff, he]
      exact ((htl.isOpen_fiber c).isClosed_compl.isCompact.image hqc).isClosed
    have key : ∀ s : (⊤ : Subgroup Γ) →* P, (IsLocallyConstant s ∧ (∀ i, s (Q (α i)) = α' i) ∧
        ∀ i, s (Q (β i)) = β' i) → s.comp Q = t := by
      rintro s ⟨hsl, hsa, hsb⟩
      apply htu
      refine ⟨hsl.comp_continuous hQc, hsa, hsb, fun c => ?_⟩
      obtain rfl : c = 0 := Subsingleton.elim _ _
      have e := prod_commutator_map (s.comp Q) α β
      simp only [MonoidHom.comp_apply, hsa, hsb, hrel', hC] at e
      simp [← e]
    let t'' : (⊤ : Subgroup Γ) →* P := t'.comp (⊤ : Subgroup Γ).subtype
    have hv : IsLocallyConstant t'' ∧ (∀ i, t'' (Q (α i)) = α' i) ∧ ∀ i, t'' (Q (β i)) = β' i :=
      ⟨ht'l.comp_continuous continuous_subtype_val, fun i => by
        show t' (q (α i)) = _
        rw [ht', hta], fun i => by
        show t' (q (β i)) = _
        rw [ht', htb]⟩
    refine ⟨t'', hv, fun s hs => MonoidHom.ext fun y => ?_⟩
    obtain ⟨u, rfl⟩ := hQs y
    exact DFunLike.congr_fun ((key s hs).trans (key t'' hv).symm) u
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation

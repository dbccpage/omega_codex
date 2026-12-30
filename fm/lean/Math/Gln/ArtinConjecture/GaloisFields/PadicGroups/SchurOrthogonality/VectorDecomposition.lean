import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.WhittakerFunctional
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem split (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} (hg : σ.Generic) {Λ : σ.V →ₗ[ℂ] ℂ}
    (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0) (a : σ.V) {C : Set (x.G m)} (hC : IsCompact C)
    (hs : ∀ h, kf Λ a h ≠ 0 → ∃ u c, UniT u ∧ c ∈ C ∧ h = u * c) :
    ∃ (r : ℕ) (hh : Fin r → x.G m) (p : Fin r → σ.V) (l : ℕ), a = ∑ j, p j ∧
      (∀ j h, kf Λ (p j) h ≠ 0 → ∃ v k, UniT v ∧ k ∈ CongruenceSubgroupFamily x m 0 ∧ h = v * k * hh j) ∧
      ∀ j h, ∀ k ∈ CongruenceSubgroupFamily x m l, kf Λ (p j) (h * k) = kf Λ (p j) h := by
  classical
  obtain ⟨la, hla⟩ := stab_ex a
  have ainv : ∀ h, ∀ k ∈ CongruenceSubgroupFamily x m la, kf Λ a (h * k) = kf Λ a h := fun h k hk => by
    rw [← kf_pi, hla k hk]
  obtain ⟨T, -, hT⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin m) 0) hC.inv
  let hh : Fin T.card → x.G m := fun j => ((T.equivFin.symm j : T) : x.G m)⁻¹
  have cov : ∀ c ∈ C, ∃ j, c * (hh j)⁻¹ ∈ CongruenceSubgroupFamily x m 0 := fun c hc => by
    obtain ⟨t, ht, htk⟩ := hT c⁻¹ (by simpa using hc)
    refine ⟨T.equivFin ⟨t, ht⟩, ?_⟩
    simp only [hh, Equiv.symm_apply_apply, inv_inv]
    have := inv_mem htk
    rwa [_root_.mul_inv_rev, inv_inv, inv_inv] at this
  have hconj : ∀ j, ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, hh j * k * (hh j)⁻¹ ∈ CongruenceSubgroupFamily x m 0 := fun j => exists_conj (hh j) 0
  choose lj hlj using hconj
  have hl1 : ∀ j, ∀ k ∈ CongruenceSubgroupFamily x m (max la (Finset.univ.sup lj)), hh j * k * (hh j)⁻¹ ∈ CongruenceSubgroupFamily x m 0 := fun j k hk =>
    hlj j k (principalCongruenceSubgroupGL_anti ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)) hk)
  let Sj : Fin T.card → x.G m → Prop := fun j h => ∃ v k, UniT v ∧ k ∈ CongruenceSubgroupFamily x m 0 ∧ h = v * k * hh j
  have Sj_r : ∀ j h, ∀ k ∈ CongruenceSubgroupFamily x m (max la (Finset.univ.sup lj)), (Sj j (h * k) ↔ Sj j h) := by
    intro j h k hk
    constructor
    · rintro ⟨v, k₀, hv, hk₀, e⟩
      refine ⟨v, k₀ * (hh j * k⁻¹ * (hh j)⁻¹), hv, mul_mem hk₀ (hl1 j _ (inv_mem hk)), ?_⟩
      have : h = h * k * k⁻¹ := by group
      rw [this, e]; group
    · rintro ⟨v, k₀, hv, hk₀, rfl⟩
      exact ⟨v, k₀ * (hh j * k * (hh j)⁻¹), hv, mul_mem hk₀ (hl1 j _ hk), by group⟩
  have Sj_u : ∀ j h u, UniT u → (Sj j (u * h) ↔ Sj j h) := by
    intro j h u hu
    constructor
    · rintro ⟨v, k₀, hv, hk₀, e⟩
      exact ⟨u⁻¹ * v, k₀, hu.inv.mul hv, hk₀, by
        have : h = u⁻¹ * (u * h) := by group
        rw [this, e]; group⟩
    · rintro ⟨v, k₀, hv, hk₀, rfl⟩
      exact ⟨u * v, k₀, hu.mul hv, hk₀, by group⟩
  let pf : Fin T.card → x.G m → ℂ := fun j h => if Sj j h ∧ ∀ i < j, ¬ Sj i h then kf Λ a h else 0
  have hp : ∀ j, ∃ p : σ.V, ∀ h, kf Λ p h = pf j h := fun j =>
    kf_surj D hg hΛ h0 (pf j)
      (fun u h hu => by
        have cond : (Sj j (u * h) ∧ ∀ i < j, ¬ Sj i (u * h)) ↔ (Sj j h ∧ ∀ i < j, ¬ Sj i h) := by
          simp only [Sj_u _ h u hu]
        by_cases hc : Sj j h ∧ ∀ i < j, ¬ Sj i h
        · simp only [pf]; rw [if_pos (cond.2 hc), if_pos hc, kf_u Λ hΛ a hu]
        · simp only [pf]; rw [if_neg (mt cond.1 hc), if_neg hc, mul_zero])
      (max la (Finset.univ.sup lj))
      (fun h k hk => by
        have cond : (Sj j (h * k) ∧ ∀ i < j, ¬ Sj i (h * k)) ↔ (Sj j h ∧ ∀ i < j, ¬ Sj i h) := by
          simp only [Sj_r _ h k hk]
        by_cases hc : Sj j h ∧ ∀ i < j, ¬ Sj i h
        · simp only [pf]; rw [if_pos (cond.2 hc), if_pos hc, ainv _ _ (principalCongruenceSubgroupGL_anti (le_max_left _ _) hk)]
        · simp only [pf]; rw [if_neg (mt cond.1 hc), if_neg hc])
      {1} ((fun k => k * hh j) '' (CongruenceSubgroupFamily x m 0 : Set (x.G m)))
      ((principalCongruenceSubgroupGL_compact (v := x.v) (ι := Fin m) 0).image (continuous_mul_const (hh j)))
      (fun h hne => by
        have hS : Sj j h := by
          by_contra c
          apply hne
          simp only [pf]
          rw [if_neg fun h' => c h'.1]
        obtain ⟨v, k, hv, hk, e⟩ := hS
        exact ⟨1, Finset.mem_singleton_self _, v, k * hh j, hv, ⟨k, hk, rfl⟩, by rw [e]; group⟩)
  choose p hp using hp
  refine ⟨T.card, hh, p, max la (Finset.univ.sup lj), vec_eq D hΛ h0 fun h => ?_, fun j h hne => ?_,
    fun j h k hk => ?_⟩
  · rw [kf_sum]
    simp only [hp]
    by_cases hz : kf Λ a h = 0
    · rw [hz]; simp [pf, hz]
    obtain ⟨u, c, hu, hc, rfl⟩ := hs h hz
    obtain ⟨j, hj⟩ := cov c hc
    have hSj : Sj j (u * c) := ⟨u, c * (hh j)⁻¹, hu, hj, by group⟩
    have hne : (Finset.univ.filter fun i : Fin T.card => Sj i (u * c)).Nonempty := ⟨j, by simp [hSj]⟩
    have hJ : Sj ((Finset.univ.filter fun i : Fin T.card => Sj i (u * c)).min' hne) (u * c) :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hLogScaleSq : ∀ i : Fin T.card, Sj i (u * c) → (Finset.univ.filter fun i : Fin T.card => Sj i (u * c)).min' hne ≤ i := fun i hi =>
      Finset.min'_le (Finset.univ.filter fun i : Fin T.card => Sj i (u * c)) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    rw [Finset.sum_eq_single ((Finset.univ.filter fun i : Fin T.card => Sj i (u * c)).min' hne)]
    · simp only [pf]
      rw [if_pos ⟨hJ, fun i hi hS => absurd (hLogScaleSq i hS) (not_le.2 hi)⟩]
    · intro i _ hiJ
      simp only [pf]
      rw [if_neg]
      rintro ⟨hS, hlt⟩
      rcases lt_or_gt_of_ne hiJ with h1 | h1
      · exact absurd (hLogScaleSq i hS) (not_le.2 h1)
      · exact hlt _ h1 hJ
    · simp
  · rw [hp] at hne
    have hS : Sj j h := by
      by_contra c
      apply hne
      simp only [pf]
      rw [if_neg fun h' => c h'.1]
    exact hS
  · rw [hp, hp]
    have cond : (Sj j (h * k) ∧ ∀ i < j, ¬ Sj i (h * k)) ↔ (Sj j h ∧ ∀ i < j, ¬ Sj i h) := by
      simp only [Sj_r _ h k hk]
    by_cases hc : Sj j h ∧ ∀ i < j, ¬ Sj i h
    · simp only [pf]; rw [if_pos (cond.2 hc), if_pos hc, ainv _ _ (principalCongruenceSubgroupGL_anti (le_max_left _ _) hk)]
    · simp only [pf]; rw [if_neg (mt cond.1 hc), if_neg hc]

end ArtinGaloisProofs.SplitSchurOrthogonality

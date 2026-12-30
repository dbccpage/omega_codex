import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal

theorem exists_norm_le_pow_of_mem_maximalIdeal_pow₂ {E : PField p} (X : Dom E) (x : X.Pt) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ∀ y ∈ IsLocalRing.maximalIdeal X.R ^ k, ‖x.f y‖ ≤ r ^ k := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal X.R)
  have hgen : ∀ g ∈ s, ‖x.f g‖ < 1 := by
    intro g hg
    have hgm : g ∈ IsLocalRing.maximalIdeal X.R := by
      rw [← hs]; exact Submodule.subset_span hg
    exact x.lt g ((IsLocalRing.mem_maximalIdeal g).mp hgm)
  obtain ⟨r, hr0, hr1, hrs⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ g ∈ s, ‖x.f g‖ ≤ r := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, zero_lt_one, by simp [h]⟩
    · obtain ⟨g0, hg0, hmax⟩ := Finset.exists_max_image s (fun g => ‖x.f g‖) h
      exact ⟨‖x.f g0‖, norm_nonneg _, hgen g0 hg0, hmax⟩
  let T : ℕ → Ideal X.R := fun k =>
    { carrier := {y | ‖x.f y‖ ≤ r ^ k}
      zero_mem' := by simp [pow_nonneg hr0 k]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      smul_mem' := by
        intro c y hy
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at hy ⊢
        exact (mul_le_mul (x.le c) hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _) }
  have hT : ∀ k y, y ∈ T k ↔ ‖x.f y‖ ≤ r ^ k := fun k y => Iff.rfl
  have h1 : IsLocalRing.maximalIdeal X.R ≤ T 1 := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro g hg
    show ‖x.f g‖ ≤ r ^ 1
    rw [pow_one]; exact hrs g hg
  have hk : ∀ k, IsLocalRing.maximalIdeal X.R ^ k ≤ T k := by
    intro k
    induction k with
    | zero =>
      intro y _
      rw [hT, pow_zero]; exact x.le y
    | succ k ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro a ha b hb
      rw [hT, map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih ha) (by have h := (hT 1 b).mp (h1 hb); rwa [pow_one] at h) (norm_nonneg _) (pow_nonneg hr0 k)
  exact ⟨r, hr0, hr1, fun k y hy => hk k hy⟩

theorem pt_field : ST.pt_field (p := p) := by
  intro 𝒦 n m E X ρ hc x L hL hEL hpt c
  have hadj : ∀ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c | ∃ s i j, c = ρ s i j}, x.f q ∈ L := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨s, i, j, rfl⟩ := hy
      exact hpt s i j
    | algebraMap a =>
      rw [x.lin a]
      exact hEL (show (a : PadicAlgCl p) ∈ E ∧ ‖(a : PadicAlgCl p)‖ ≤ 1 from a.2).1
    | add y z _ _ hy hz => rw [map_add]; exact L.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact L.mul_mem hy hz
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_le_pow_of_mem_maximalIdeal_pow₂ X x
  choose q hq hqa using fun k => hc.gen c k
  have hlim : Filter.Tendsto (fun k => x.f (q k)) Filter.atTop (nhds (x.f c)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [norm_sub_rev, ← map_sub]
    exact hr k _ (hqa k)
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule L.toSubalgebra) := hL
  have hcl : IsClosed (L : Set (PadicAlgCl p)) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.toSubalgebra)
  exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => hadj _ (hq k))

end ArtinAllFieldsProofs.CrystallinePath

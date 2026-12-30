import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.RegroupingIndexed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.UnitsAndAction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem class_transportI (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (hμ : 0 ≤ μ) {κ : Type*} (X : Finset κ) (cen : κ → Cp)
    (hsep : ∀ c ∈ X, ∀ c' ∈ X, c ≠ c' → μ < ‖cen c - cen c'‖)
    (P : κ → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ X, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (cen c) μ (P c))
    (d : κ → Cp) (hd : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → μ < ‖d a - d b‖)
    (q : κ → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hq : ∀ c ∈ X, q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (d c) μ (q c))
    (hsum : ∑ c ∈ X, P c = ∑ c ∈ X, q c) (K K0 : κ → Prop) [DecidablePred K]
    [DecidablePred K0] (hK : ∀ c ∈ X, ∀ c' ∈ X, ‖d c - cen c'‖ ≤ μ → (K c' ↔ K0 c)) :
    ∑ c ∈ X.filter K, P c = ∑ c ∈ X.filter K0, q c := by
  classical
  obtain ⟨h1, h2⟩ := regroup_indexed_centres N hrad hμ X cen hsep P hP X d hd q hq hsum
  rw [Finset.sum_congr rfl (fun c' hc' => h1 c' (Finset.mem_filter.1 hc').1), Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases hex : ∃ c0 ∈ X, ‖d c - cen c0‖ ≤ μ
  · obtain ⟨c0, hc0, hcl0⟩ := hex
    have huniq : ∀ c' ∈ X, ‖d c - cen c'‖ ≤ μ → c' = c0 := by
      intro c' hc' hcl
      by_contra hne
      refine (not_le.2 (hsep c' hc' c0 hc0 hne)) ?_
      rw [show cen c' - cen c0 = (d c - cen c0) - (d c - cen c') by ring]
      have hu := IsUltrametricDist.norm_add_le_max (d c - cen c0) (-(d c - cen c'))
      rw [← sub_eq_add_neg, norm_neg] at hu
      exact hu.trans (max_le hcl0 hcl)
    by_cases hk : K0 c
    · rw [if_pos hk, Finset.sum_eq_single c0
        (fun c' hc' hne => if_neg fun hcl => hne (huniq c' (Finset.mem_filter.1 hc').1 hcl))
        (fun h => absurd (Finset.mem_filter.2 ⟨hc0, (hK c hc c0 hc0 hcl0).2 hk⟩) h), if_pos hcl0]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun c' hc' => if_neg fun hcl => ?_
      have hc'0 := huniq c' (Finset.mem_filter.1 hc').1 hcl
      subst hc'0
      exact hk ((hK c hc c' (Finset.mem_filter.1 hc').1 hcl).1 (Finset.mem_filter.1 hc').2)
  · push Not at hex
    rw [h2 c hc hex]
    simp

theorem class_uaI (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (hμ : 0 ≤ μ) {κ : Type*} (X : Finset κ) (cen : κ → Cp)
    (hsep : ∀ c ∈ X, ∀ c' ∈ X, c ≠ c' → μ < ‖cen c - cen c'‖)
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g r)
    (P Q : κ → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ X, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (cen c) μ (P c))
    (hQ : ∀ c ∈ X, Q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (cen c) μ (Q c))
    (hsum : ∑ c ∈ X, P c = Y.ua a • ∑ c ∈ X, Q c) (x0 : Cp)
    [DecidablePred fun c => congrModDisc S μ (cen c) x0] :
    ∑ c ∈ X.filter (fun c => congrModDisc S μ (cen c) x0), P c =
      Y.ua a • ∑ c ∈ X.filter (fun c => congrModDisc S μ (cen c) x0), Q c := by
  rw [Finset.smul_sum]
  refine class_transportI N hrad hμ X cen hsep P hP (fun c => cen c + S.be a)
    (fun c hc c' hc' hne => ?_) (fun c => Y.ua a • Q c)
    (fun c hc => sectionGrowthLe_add_be_ua_smul N hrad ha hua (hQ c hc).1 (hQ c hc).2)
    (by rw [hsum, Finset.smul_sum]) _ _ (fun c _ c' _ hcl => ?_)
  · simpa [add_sub_add_right_eq_sub] using hsep c hc c' hc' hne
  · have hbe : S.be a ∈ leafClassLattice S := ⟨a, ha, rfl⟩
    have hcc : congrModDisc S μ (cen c') (cen c) := ⟨S.be a, hbe, by
      rw [show cen c' - cen c - S.be a = -(cen c + S.be a - cen c') by ring, norm_neg]; exact hcl⟩
    exact ⟨fun h => congrModDisc_trans_of (congrModDisc_comm_of hcc) h,
      fun h => congrModDisc_trans_of hcc h⟩

theorem class_rhoI (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) {μ : ℝ} (hμ : 0 ≤ μ) {κ : Type*} (X : Finset κ) (cen : κ → Cp)
    (hsep : ∀ c ∈ X, ∀ c' ∈ X, c ≠ c' → μ < ‖cen c - cen c'‖)
    (P Q : κ → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ X, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (cen c) μ (P c))
    (hQ : ∀ c ∈ X, Q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (cen c) μ (Q c))
    (hsum : ∑ c ∈ X, P c = N.B.ρ σ (∑ c ∈ X, Q c)) {x x' : Cp}
    (hxx : congrModDisc S μ (chiTwistedAction S σ x) x')
    [DecidablePred fun c => congrModDisc S μ (cen c) x']
    [DecidablePred fun c => congrModDisc S μ (cen c) x] :
    ∑ c ∈ X.filter (fun c => congrModDisc S μ (cen c) x'), P c =
      N.B.ρ σ (∑ c ∈ X.filter (fun c => congrModDisc S μ (cen c) x), Q c) := by
  rw [map_sum]
  refine class_transportI N hrad hμ X cen hsep P hP (fun c => chiTwistedAction S σ (cen c))
    (fun c hc c' hc' hne => ?_) (fun c => N.B.ρ σ (Q c))
    (fun c hc => vectorGrowthLe_rho N σ hrad (hQ c hc).1 (hQ c hc).2)
    (by rw [hsum, map_sum]) _ _ (fun c _ c' _ hcl => ?_)
  · rw [chiTwistedAction_sub_chiTwistedAction, norm_chiTwistedAction]; exact hsep c hc c' hc' hne
  · have hcc : congrModDisc S μ (cen c') (chiTwistedAction S σ (cen c)) := ⟨0, zero_mem_leafClassLattice S, by
      rw [sub_zero, norm_sub_rev]; exact hcl⟩
    constructor
    · intro h
      rw [← near_dot_iff (σ : G)]
      exact congrModDisc_trans_of (congrModDisc_comm_of hcc) (congrModDisc_trans_of h (congrModDisc_comm_of hxx))
    · intro h
      exact congrModDisc_trans_of hcc (congrModDisc_trans_of (near_dot (σ : G) h) hxx)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

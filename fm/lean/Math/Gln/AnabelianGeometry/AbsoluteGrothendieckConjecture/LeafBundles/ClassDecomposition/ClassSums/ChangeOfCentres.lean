import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.Regrouping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Lattice

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem congrModDisc_comm_of {μ : ℝ} {x y : Cp} (h : congrModDisc S μ x y) : congrModDisc S μ y x := by
  obtain ⟨a, ha, hle⟩ := h
  refine ⟨0 - a, sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) a ha, ?_⟩
  rw [show y - x - (0 - a) = -(x - y - a) by ring, norm_neg]
  exact hle

theorem congrModDisc_trans_of {μ : ℝ} {x y z : Cp} (h1 : congrModDisc S μ x y)
    (h2 : congrModDisc S μ y z) : congrModDisc S μ x z := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  have hnb : 0 - b ∈ leafClassLattice S := sub_mem_leafClassLattice S 0 (zero_mem_leafClassLattice S) b hb
  refine ⟨a - (0 - b), sub_mem_leafClassLattice S a ha _ hnb, ?_⟩
  rw [show x - z - (a - (0 - b)) = (x - y - a) + (y - z - b) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem chiTwistedAction_sub_chiTwistedAction (σ : G) (a b : Cp) :
    chiTwistedAction S σ a - chiTwistedAction S σ b = chiTwistedAction S σ (a - b) := by
  unfold chiTwistedAction
  rw [smul_sub, mul_sub]

theorem norm_chiTwistedAction (σ : G) (y : Cp) : ‖chiTwistedAction S σ y‖ = ‖y‖ := by
  unfold chiTwistedAction
  rw [norm_mul, S.isom, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateToGaussCompletion_unit S, one_mul]

theorem dot_inv (σ : G) (y : Cp) : chiTwistedAction S σ⁻¹ (chiTwistedAction S σ y) = y := by
  unfold chiTwistedAction
  rw [smul_mul', AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.smul_iota₂, inv_smul_smul, ← mul_assoc, ← map_mul,
    ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one, map_one, one_mul]

theorem near_dot (σ : G) {μ : ℝ} {c x : Cp} (h : congrModDisc S μ c x) :
    congrModDisc S μ (chiTwistedAction S σ c) (chiTwistedAction S σ x) := by
  obtain ⟨a, ha, hle⟩ := h
  refine ⟨chiTwistedAction S σ a, chiTwistedAction_mem_leafClassLattice S σ a ha, ?_⟩
  rw [chiTwistedAction_sub_chiTwistedAction, chiTwistedAction_sub_chiTwistedAction, norm_chiTwistedAction]
  exact hle

theorem near_dot_iff (σ : G) {μ : ℝ} {c x : Cp} :
    congrModDisc S μ (chiTwistedAction S σ c) (chiTwistedAction S σ x) ↔ congrModDisc S μ c x := by
  refine ⟨fun h => ?_, near_dot σ⟩
  have := near_dot σ⁻¹ h
  rwa [dot_inv, dot_inv] at this

theorem class_transport (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (hμ : 0 ≤ μ) (Cs : Finset Cp) (hsep : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → μ < ‖c - c'‖)
    (P : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ Cs, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (P c))
    (d : Cp → Cp) (hd : ∀ a ∈ Cs, ∀ b ∈ Cs, a ≠ b → μ < ‖d a - d b‖)
    (q : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hq : ∀ c ∈ Cs, q c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (d c) μ (q c))
    (hsum : ∑ c ∈ Cs, P c = ∑ c ∈ Cs, q c) (K K0 : Cp → Prop) [DecidablePred K]
    [DecidablePred K0] (hK : ∀ c ∈ Cs, ∀ c' ∈ Cs, ‖d c - c'‖ ≤ μ → (K c' ↔ K0 c)) :
    ∑ c ∈ Cs.filter K, P c = ∑ c ∈ Cs.filter K0, q c := by
  classical
  obtain ⟨h1, h2⟩ := eq_sum_ite_norm_sub_le_and_eq_zero N hrad hμ Cs hsep P hP Cs d hd q hq hsum
  rw [Finset.sum_congr rfl (fun c' hc' => h1 c' (Finset.mem_filter.1 hc').1), Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases hex : ∃ c0 ∈ Cs, ‖d c - c0‖ ≤ μ
  · obtain ⟨c0, hc0, hcl0⟩ := hex
    have huniq : ∀ c' ∈ Cs, ‖d c - c'‖ ≤ μ → c' = c0 := by
      intro c' hc' hcl
      by_contra hne
      refine (not_le.2 (hsep c' hc' c0 hc0 hne)) ?_
      rw [show c' - c0 = (d c - c0) - (d c - c') by ring]
      have hu := IsUltrametricDist.norm_add_le_max (d c - c0) (-(d c - c'))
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

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

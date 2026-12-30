import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Hyperelliptic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Forms.Rigidity Descent

variable {p g : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

theorem exists_index_eq_pow (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, N.toSubgroup.index = p ^ (2 * g) := by
  obtain ⟨f, hf, onto⟩ := (Genus.bundled hP).exists_homology 1
  refine ⟨⟨⟨f.ker, hf {1}⟩, f.normal_ker⟩, (Subgroup.index_ker f).trans ?_⟩
  rw [f.range_eq_top.2 onto]
  simp

variable [RiemannExistence]

theorem not_isHyperelliptic_level {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : UniversalCover p k P) (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) {N : OpenNormalSubgroup P}
    (hN : 4 < N.toSubgroup.index) {V : OpenSubgroup P} (hV : V ≤ N.toOpenSubgroup) :
    ¬ IsHyperelliptic k (X.level V.toSubgroup) := by
  obtain ⟨t, r, h⟩ := X.exists_isCanonicalPencil hg hP
  have unramified := X.ramificationIndex_cover N.toOpenSubgroup
  have le : X.level N.toSubgroup ≤ X.level V.toSubgroup := X.level_antitone hV
  exact not_isHyperelliptic_of_adjoin_polar (h.map _ unramified)
    (h.adjoin_polar (hN.trans_eq (X.finrank_cover _).symm) unramified)
    (IntermediateField.inclusion le) (X.ramificationIndex_level le)

omit hp [TotallyDisconnectedSpace P] [RiemannExistence] in
theorem isHyperelliptic_restrict_iff {k : Type} [Field k] (X : Curve p k P) (V : OpenSubgroup P) :
    IsHyperelliptic k ((X.restrict V).level ⊤) ↔ IsHyperelliptic k (X.level V.toSubgroup) := by
  rw [X.restrict_toUniversalCover, X.level_restrict_top]
  rfl

variable (X : Curve p (PadicAlgCl p) P)

theorem exists_forall_isDeep (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, ∀ V ≤ N.toOpenSubgroup, IsDeep (X.restrict V) (V.index * (g - 1) + 1) := by
  obtain ⟨N, hN⟩ := exists_index_eq_pow hP
  have large : 2 ^ (2 * 2) ≤ N.toSubgroup.index := by have := hp.1.two_le; rw [hN]; gcongr; omega
  refine ⟨N, fun V hV => ?_⟩
  have dvd : N.toSubgroup.index ∣ V.index * (g - 1) := (Subgroup.index_dvd_of_le hV).mul_right _
  have := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero V.toSubgroup.index_ne_zero_of_finite) (by omega)) dvd
  refine ⟨X.isProSurfaceGroup_openSubgroup (by omega) hP V, by omega,
    .trans (hN ▸ dvd_pow_self p (by omega)) dvd, ?_⟩
  rw [isHyperelliptic_restrict_iff]
  exact not_isHyperelliptic_level X.toUniversalCover hg hP (N := N) (by omega) hV

theorem exists_forall_isDeep_of_isProSurfaceGroup (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, ∀ V ≤ N.toOpenSubgroup, ∀ g', IsProSurfaceGroup p g' V.toSubgroup →
      IsDeep (X.restrict V) g' := by
  obtain ⟨N, h⟩ := exists_forall_isDeep X hg hP
  refine ⟨N, fun V hV g' h' => ?_⟩
  have := Levels.compactSpace_openSubgroup V
  obtain rfl := Genus.genus_unique (h V hV).surface h'
  exact h V hV

theorem eventually_isDeep (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, ∃ g', IsDeep (X.restrict V.toOpenSubgroup) g' :=
  have ⟨N, h⟩ := exists_forall_isDeep X hg hP
  (eventually_le_atBot N).mono fun V hV => ⟨_, h V.toOpenSubgroup hV⟩

theorem eventually_isDeep_of_isProSurfaceGroup (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, ∀ g', IsProSurfaceGroup p g' V.toSubgroup →
      IsDeep (X.restrict V.toOpenSubgroup) g' :=
  have ⟨N, h⟩ := exists_forall_isDeep_of_isProSurfaceGroup X hg hP
  (eventually_le_atBot N).mono fun V => h V.toOpenSubgroup

end MainClauses.AnabelianReciprocity.ProP.Density

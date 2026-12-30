import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Germs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Module

variable {p : ℕ} [hp : Fact p.Prime]

theorem eventually_index {g : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, 6 ≤ V.toSubgroup.index ∧ p ∣ V.toSubgroup.index := by
  obtain ⟨f, hf, onto⟩ := hP.toForms.exists_homology 1
  filter_upwards [eventually_le_atBot (⟨⟨f.ker, hf {1}⟩, f.normal_ker⟩ : OpenNormalSubgroup P)] with V le
  have dvd : p ^ (2 * g) ∣ V.toSubgroup.index := by
    simpa [Subgroup.index_ker, f.range_eq_top.2 onto] using Subgroup.index_dvd_of_le (K := f.ker) le
  have : 2 ^ (2 * 2) ≤ p ^ (2 * g) := by have := hp.1.two_le; gcongr; omega
  exact ⟨le_trans (by omega) (Nat.le_of_dvd (Nat.pos_of_ne_zero V.toSubgroup.index_ne_zero_of_finite) dvd),
    (dvd_pow_self p (by omega)).trans dvd⟩

theorem membersAreBig (library : WeilHasBigLayers p) : MembersAreBig p := by
  intro g K _ _ X ι Ψ hX hΨ
  have layers := library g K X hX
  have hg := hX.genus
  filter_upwards [eventually_index hX.surface hg] with V ⟨six, dvd⟩
  have := compactSpace_of_isOpen (V := V.toSubgroup) V.isOpen
  have := compactSpace_of_isOpen (V := (normaliser V).toSubgroup) (normaliser V).isOpen
  obtain ⟨h, hα, dvd⟩ : ∃ h, IsSurfaceAction p h (levelAction V) ∧ p ∣ 2 * h - 2 :=
    ⟨_, ⟨hX.surface.of_isOpen (by omega) V.isOpen, Nat.succ_le_succ (Nat.mul_pos (by omega) (by omega)),
      continuous_levelAction V⟩, (dvd.mul_right (g - 1)).trans ⟨2, by omega⟩⟩
  have big := layers.bigImage _ V _ (le_normaliser V) six (coe_levelAction V)
  obtain ⟨a, ⟨moves, τ, inertia, pair⟩, unlinked⟩ :=
    ((frequently_inertia V ι layers).and_eventually (hα.eventually_not_isLinked big dvd hX.odd)).exists
  have hh := hα.genus
  refine ⟨2 * h - 2, τ, by omega, inertia, fun e => ?_⟩
  filter_upwards [hα.eventually_hasGram big, (Set.finite_Ioc 0 e).eventually_all.2 fun i hi => unlinked moves i hi.1]
    with t ⟨ht, ne, gram⟩ unlinked
  have := hα.surface.finiteDimensional_cohomology ht
  have b := finBasisOfFinrankEq _ _ (hα.surface.finrank_member ht ne)
  exact ⟨b, isFull_memberMatrix hΨ ht b (hα.isFull b ht dvd (by omega) gram),
    fun i pos le => mt (isLinked_actionMatrix hΨ ht b pair) (unlinked i ⟨pos, le⟩ b)⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big

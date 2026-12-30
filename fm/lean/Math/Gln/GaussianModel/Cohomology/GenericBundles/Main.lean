import Gln.GaussianModel.Cohomology.GenericBundles.ModelProperties

namespace GaussianCohomology.Angles

open GaussianFoundations.Laurent

theorem exists_tester (r L : ℕ) [NeZero r] [NeZero L] : ∃ H : Polynomial ℝ, ∀ (k R : Type) [Field k] [OpField R] [Algebra k R] [RamanujanBound.IsHard (lin R)],
    ∃ (K : GenericBundleRepresentationTester k R r L) (c : ℝ), 0 < c ∧ K.hilbert = c • H :=
  let s : RamanujanBound.Scale r := ⟨1 / 10, by norm_num, le_rfl, 0, L⟩
  ⟨hilbert s, fun k R _ _ _ _ => let ⟨K⟩ := nonempty_model L R (s := s) rfl; (K.exists_tester k rfl le_rfl).imp fun _ e => ⟨_, inv_pos.2 K.pos, e⟩⟩

theorem nonempty_genericBundleRepresentationTester (k R : Type) [Field k] [OpField R] [Algebra k R] [RamanujanBound.IsHard (lin R)] (r L : ℕ) [NeZero r] [NeZero L] : Nonempty (GenericBundleRepresentationTester k R r L) :=
  ((exists_tester r L).choose_spec k R).nonempty

end GaussianCohomology.Angles

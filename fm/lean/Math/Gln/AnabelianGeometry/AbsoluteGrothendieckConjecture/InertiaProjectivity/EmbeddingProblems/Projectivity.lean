import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.CentralExtensionSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.FiniteLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.ContinuousSection
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.InertiaProjectiveLifting
variable (p : ℕ) [Fact p.Prime]

theorem inertiaProjectiveProP_of_local_inputs (hD : ExistsUniformizerFixedField p) (hU : UnitsAreNorms p) (hS : InertiaSubgroupProperty p) (h90 : InertiaHilbert90 p)
    (hN : NormOrNormalizerProperty p) (hB : H2VanishingOfH1AndNorms p) : InertiaProjectiveProP p :=
  continuous_section_of_minimal_closed_subgroup p (pGroupKernelLifting_holds p (centralKernelLifting_holds p hB h90 (hN hD hU hS h90)))

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

import Analysis.Kaplansky.Main
import Analysis.Kaplansky.Regular.ReducedTrace
import Analysis.Kaplansky.StableFiniteness.TracialStable

namespace OAI

section
noncomputable section
namespace KaplanskyConsequences.Regular
variable {G : Type*} [Group G]

theorem algebra_stablyFinite : StablyFinite (Algebra G) :=
  stablyFinite_of_faithful_trace canonicalTrace coefficient_faithful

end KaplanskyConsequences.Regular
end
end

end OAI

import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.BracketClosed
import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.Uniqueness
import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.LatticeMembership
import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.LatticeSurjectivity

namespace PadicSections
namespace G
namespace Hzk

theorem compactGroupLogLieLattice_holds : CompactGroupLogLieLattice := by
  intro p _ AA _ _ _ _ _ _ Ga hc
  exact ⟨⟨PadicLogLattice.zero_mem Ga, fun X hX Y hY => ⟨PadicLogLattice.add_mem hX hY, PadicLogBracket.commutator_mem_padicLog_lattice hX hY⟩,
    fun a X hX => PadicLogLattice.smul_mem a hX⟩,
    fun u hu X hX => PadicLogLattice.conj_mem u hu hX,
    fun _ _ X Y hX hY => PadicLogUniqueness.isPadicLog_unique hX hY,
    fun _ h2 h0 => PadicLogUniqueness.eq_one_of_isPadicLog_zero h2 h0,
    fun _ hg h2 => PadicLogExistenceLipschitz.exists_isPadicLog_mem_lattice hg h2,
    PadicLogLatticeSurjectivity.last_conj Ga hc⟩

end Hzk
end G
end PadicSections

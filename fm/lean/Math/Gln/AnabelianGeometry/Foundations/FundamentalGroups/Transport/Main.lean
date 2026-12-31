import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Quotients

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldTransportProof

open B FrattiniFrame LabelledGroupData CompatibleAutomorphismTransport TowerTransport₂ StabilizerTransport PicardTorsionCountTransport LabelSetTransport

theorem transportAlongIsomorphisms_holds : PadicSections.G.FunctionFieldTransport₂.TransportAlongIsomorphisms := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l m b j n s Q _ S nuS ze P S' nuS' ze' P' thK thL th
    hk hL hSc hPc hze hnu
  obtain ⟨q, hq⟩ := hnu
  exact ⟨eQ l m j hk hL hSc hPc, fun i H => q_stab (j := j) (m := m) hk hL hSc hPc i H,
    ⟨q, fun x => q_nu hk hL hSc hPc nuS nuS' q (q_key hk hL hSc hPc nuS nuS' q hq) x⟩,
    fun i x => q_can (b := b) hk hL hSc hPc ze ze' hze i x,
    fun H => q_rk (j := j) (m := m) hk hL hSc hPc H⟩

end FunctionFieldTransportProof
end G
end PadicSections

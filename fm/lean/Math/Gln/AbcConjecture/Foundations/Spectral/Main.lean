module

public import Gln.AbcConjecture.Foundations.Spectral.Liouville
public import Gln.AbcConjecture.Foundations.Spectral.RingIdentity
public import Gln.AbcConjecture.Foundations.Spectral.HalfPerimeter

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

theorem NoRingIdentity.liouvilleClass (h : NoRingIdentity) : Nonempty LiouvilleClass :=
  PlaneMod.liouvilleClass h.nonTree.plane

end AbcFoundations

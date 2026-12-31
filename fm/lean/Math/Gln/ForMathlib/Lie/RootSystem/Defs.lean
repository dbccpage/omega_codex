import Mathlib.LinearAlgebra.RootSystem.Base

noncomputable section

namespace Science.RootSystem

variable {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

open Classical in
def posRoots : Finset ι := Finset.univ.filter b.IsPos

variable {b} in
@[simp] theorem mem_posRoots {i : ι} : i ∈ posRoots b ↔ b.IsPos i := by simp [posRoots]

end Science.RootSystem

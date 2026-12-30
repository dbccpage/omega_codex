import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.FilteredRing

namespace ArthurParameters.Spectator

variable {k S N C : Type} [Field k] [CommRing S] [Algebra k S] [CommRing N] [Algebra k N] [CommRing C] [Algebra k C]

variable (k S N C) in
structure Divisor where
  FS : Filt k S
  FN : Filt k N
  FC : Filt k C
  π : S →ₐ[k] N
  φ : C →ₐ[k] N
  (w a : S)
  w' : C
  w_mem : w ∈ FS 1
  a_mem : a ∈ FS 1
  w'_mem : w' ∈ FC 1
  φ_w : φ w' = π w
  ker (f) : π f = 0 ↔ a ∣ f
  regular : Function.Injective (a * ·)
  cancel (j f) : a * f ∈ FS (j + 1) → f ∈ FS j
  π_mem (j) : ∀ f ∈ FS j, π f ∈ FN j
  φ_mem (j) : ∀ f ∈ FC j, φ f ∈ FN j
  surj : ∀ j ≥ 3, FN j ≤ FS.map π j
  finite (j) : Module.Finite k (FS j)
  steady : Steady FN (π w) 3

def HasNet (F : Filt k S) (π : S →ₐ[k] N) (φ : C →ₐ[k] N) (a : S) (G ι A : Type) [CommRing A] [Algebra k A] (b s : ℕ) : Prop := ∃ Y : Net F π φ G ι A b,
  (∀ g, Steady Y.FU (Y.res g a) 3) ∧ (∀ i g, Steady Y.FE (Y.β i (Y.res g a)) 3) ∧ (∀ g, Steady (Y.FU.map Y.cut) (Y.cut (Y.res g a)) 3) ∧
  (∀ j, Module.Finite k (Y.FU j) ∧ Module.Finite k (Y.FE j)) ∧ Dim (Y.FU b) s ∧ Dim (Y.FE b) s ∧ Dim (⊤ : Submodule k Y.J) s

end ArthurParameters.Spectator

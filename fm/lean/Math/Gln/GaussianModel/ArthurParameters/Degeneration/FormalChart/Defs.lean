import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Defs
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.FormalSectionRing

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety
variable {k : Type} [Field k]

structure Chart (X : Variety k) (T : Cone k) where
  deg : X.G →+ T.B.G
  ring : X.A →ₐ[k] T.B.formal T.B.A T.core
  map_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ T.B.O.formalDeg T.core (deg g)
  pt : T.B.Point → X.Point
  mem_pt {y : T.B.Point} {a : X.Form} {s : T.B.Form} {m : T.B.A} : y ∈ T.B.zeros T.core → s.val ∉ y.ideal →
    T.B.Approx (ring a.val) 1 s.val m → (a.val ∈ (pt y).ideal ↔ m ∈ y.ideal)
  injOn : Set.InjOn pt {y ∈ T.B.zeros T.core | IsMax y}
  immersion {y : T.B.Point} (u v : T.B.Form) : y ∈ T.B.zeros T.core → IsMax y → u.deg = v.deg → v.val ∉ y.ideal →
    ∃ a b : X.Form, a.deg = b.deg ∧ b.val ∉ (pt y).ideal ∧ ∃ s : T.B.Form, s.val ∉ y.ideal ∧
      ∃ m ∈ y.ideal ^ 2, T.B.Approx (v.val • ring a.val - u.val • ring b.val) 2 s.val m
  dim_eq : X.dim = T.B.dim

namespace Chart
variable {X : Variety k} {T : Cone k} (ψ : Chart X T)

def core : Set X.Point := ψ.pt '' T.B.zeros T.core

def Vanishes (n : ℕ) (a : X.A) : Prop := (ψ.ring a).1 n = 0

end Chart
end ArthurParameters.Cut

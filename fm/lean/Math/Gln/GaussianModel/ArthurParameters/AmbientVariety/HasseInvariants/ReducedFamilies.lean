import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Defs

namespace ArthurParameters.Ambient.Setup.Display

variable {𝔖 : Setup} {S : Type} [CommRing S] [Algebra 𝔖.k S]

def Lies (x : 𝔖.Display S) (Q : ℕ) : Prop :=
  ∃ (S' : Type) (_ : CommRing S') (_ : Algebra 𝔖.k S') (_ : Algebra.FiniteType 𝔖.k S') (a : S →ₐ[𝔖.k] S'), (∀ f, a f = 0 → f ^ Q = 0) ∧
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔖.k T) (_ : Algebra.FiniteType 𝔖.k T) (_ : IsReduced T) (b : T →ₐ[𝔖.k] S')
      (y : 𝔖.Display T) (h : 𝔖.Gauge S'), x.map a = h • y.map b

def PoleLE (x : 𝔖.Display S) (n : ℕ) : Prop := ∀ s i j, ∃ w : 𝔖.F.W 𝔖.k, algebraMap _ 𝔖.L w = 𝔖.ϖL ^ n * x.g s i j

theorem exists_poleLE (x : 𝔖.Display S) : ∃ n, x.PoleLE n := let ⟨n, G, e⟩ := x.regular; ⟨n, fun s i j => ⟨𝔖.point s (G i j), congr($(e s) i j)⟩⟩

end ArthurParameters.Ambient.Setup.Display

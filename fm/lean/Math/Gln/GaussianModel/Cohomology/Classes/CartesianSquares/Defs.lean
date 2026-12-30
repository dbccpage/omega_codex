import Gln.GaussianModel.Ramanujan.Cycles.Tor.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Mathlib.Algebra.Category.Ring.Constructions

namespace RamanujanBound.Variety
open CategoryTheory Function

variable {k : Type} [Field k] {X Y X' Y' : Variety k}

def Mod.OnChart (N : Y.Mod) : Prop := ∃ s : Y.Form, s.val ∈ Y.irr ∧ Bijective fun n : N => s.val • n

namespace Map

structure Cartesian (f : Map Y X) (g : Map X' X) (f' : Map Y' X') (g' : Map Y' Y) : Prop where
  comm : f.comp g' = g.comp f'
  ring : IsPushout (CommRingCat.ofHom f.ring) (CommRingCat.ofHom g.ring) (CommRingCat.ofHom g'.ring) (CommRingCat.ofHom f'.ring)
  deg_inj {a : X.G} : f.deg a = 0 → g.deg a = 0 → a = 0
  deg_exact {b : Y.G} {c : X'.G} : g'.deg b = f'.deg c → ∃ a, f.deg a = b ∧ g.deg a = c
  deg_surj (d : Y'.G) : ∃ b c, g'.deg b + f'.deg c = d
  irr_le : Y.irr.map g'.ring * X'.irr.map f'.ring ≤ Y'.irr.radical

def Independent (f : Map Y X) (g : Map X' X) : Prop := ∀ N : Y.Mod, Module.Flat Y.A N → N.OnChart → g.Acyclic .univ (f.push N)

structure Cuts (f : Map Y X) (I : Ideal X.A) : Prop where
  surj : Surjective f.ring
  ker : RingHom.ker f.ring = I
  deg : Bijective f.deg
  irr_le : X.irr.map f.ring ≤ Y.irr.radical

structure Identifies (f : Map Y X) : Prop where
  irr_le : X.irr.map f.ring ≤ Y.irr.radical
  ample : ∃ h, Y.Ample (f.deg h)
  iso : X.IsoOn .univ (f.unit X.O).hom

end Map
end RamanujanBound.Variety

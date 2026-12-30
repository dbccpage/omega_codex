import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

namespace RamanujanBound.Variety

variable {k : Type} [CommRing k] {X : Variety k}

structure Map.IsFrobenius (Φ : Map X X) (q : ℕ) : Prop where
  linear : Φ.Linear
  primePow : IsPrimePow q
  cast_eq : (q : k) = 0
  deg_eq (g : X.G) : Φ.deg g = q • g
  le_span (g : X.G) : X.deg g ≤ .span k {a | a ∈ X.deg g ∧ Φ.ring a = a ^ q}

def Map.fixIdeal (Φ : Map X X) : Ideal X.A := .span {c | ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, a * Φ.ring b - b * Φ.ring a = c}

instance (Φ : Map X X) : X.Homog Φ.fixIdeal := X.homog_span <| by
  rintro _ ⟨g, a, ha, b, hb, rfl⟩
  exact ⟨_, sub_mem (X.mul_mem ha (Φ.map_mem hb) rfl) (X.mul_mem hb (Φ.map_mem ha) rfl)⟩

def Map.fixed (Φ : Map X X) : Set X.Point := X.zeros Φ.fixIdeal

theorem Map.mem_fixed {Φ : Map X X} {x : X.Point} : x ∈ Φ.fixed ↔ ∀ g, ∀ a ∈ X.deg g, ∀ b ∈ X.deg g, a * Φ.ring b - b * Φ.ring a ∈ x.ideal :=
  Ideal.span_le.trans ⟨fun h g a ha b hb => h ⟨g, a, ha, b, hb, rfl⟩, fun h _ ⟨g, a, ha, b, hb, e⟩ => e ▸ h g a ha b hb⟩

variable {F : Type} [Field F] [Fintype F] (X₀ : Variety F)

@[simps] def qPowerFrobenius : Map X₀ X₀ where
  ring := FiniteField.frobeniusAlgHom F X₀.A
  deg := nsmulAddMonoidHom (Fintype.card F)
  map_mem h := X₀.pow_mem h _
  irr_le _ h := ⟨Fintype.card F, Ideal.mem_map_of_mem (FiniteField.frobeniusAlgHom F X₀.A : X₀.A →+* X₀.A) h⟩

instance : X₀.qPowerFrobenius.Linear := ⟨(FiniteField.frobeniusAlgHom F X₀.A).commutes⟩

abbrev frob (k : Type) [CommRing k] [Algebra F k] : Map (X₀.extend k) (X₀.extend k) := X₀.qPowerFrobenius.baseChange k

end RamanujanBound.Variety

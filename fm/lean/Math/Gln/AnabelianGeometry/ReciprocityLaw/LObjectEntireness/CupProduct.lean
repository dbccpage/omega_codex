import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Projective
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspRelation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open LObject

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {p g n : ℕ}
  [Fact p.Prime] {f : G → ℚ_[p]}

structure IsClass (f : G → ℚ_[p]) : Prop where
  continuous : Continuous f
  map_mul : ∀ x y, f (x * y) = f x + f y

theorem IsClass.map_zpow (hf : IsClass f) (x : G) (m : ℤ) : f (x ^ m) = m * f x :=
  Cusp.map_zpow_of_map_mul hf.map_mul x m

theorem IsClass.map_one (hf : IsClass f) : f 1 = 0 := by simpa using hf.map_zpow 1 0

theorem IsClass.map_inv (hf : IsClass f) (x : G) : f x⁻¹ = -f x := by simpa using hf.map_zpow x (-1)

theorem IsClass.comp (hf : IsClass f) (φ : H →* G) (hφ : Continuous φ) : IsClass fun x => f (φ x) :=
  ⟨hf.continuous.comp hφ, fun x y => by rw [φ.map_mul, hf.map_mul]⟩

def cupProduct (a b : Fin g → G) (f f' : G → ℚ_[p]) : ℚ_[p] :=
  ∑ i, (f (a i) * f' (b i) - f (b i) * f' (a i))

def IsMultiplier {K : Type} [Field K] {X : Extension K} (P : Presentation X)
    (ε : GaloisGroup K → ℤ_[p]ˣ) : Prop :=
  ∀ (e : X.E) (f f' : X.Δ → ℚ_[p]), IsClass f → IsClass f' →
    cupProduct P.a P.b (fun x => f (MulAut.conjNormal e x)) (fun x => f' (MulAut.conjNormal e x)) =
      (ε (X.proj e)).val * cupProduct P.a P.b f f'

theorem continuous_conjNormal [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (e : G) :
    Continuous (MulAut.conjNormal (H := N) e) :=
  .subtype_mk (f := fun d : N => e * d * e⁻¹) (by fun_prop) _

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {a b : Fin g → G}
  {c : Fin n → G} (h : IsSurfacePresentation a b c)
include h

theorem exists_class (u v : Fin g → ℤ_[p]) :
    ∃ f : G → ℚ_[p], IsClass f ∧ (∀ i, f (a i) = u i) ∧ ∀ i, f (b i) = v i := by
  obtain ⟨f, hf, values⟩ := exists_hom h (a' := fun i => Multiplicative.ofAdd (u i))
    (b' := fun i => .ofAdd (v i)) (c' := fun _ => 1) (by simp [surfaceWord])
  let j (z : Multiplicative ℤ_[p]) : ℚ_[p] := z.toAdd
  have hj : IsClass j := ⟨continuous_subtype_val, fun _ _ => rfl⟩
  exact ⟨fun x => j (f x), hj.comp f hf,
    fun i => congrArg j (values (.inl (.inl i))), fun i => congrArg j (values (.inl (.inr i)))⟩

theorem IsClass.eq_zero (hn : n = 0) (hf : IsClass f)
    (orthogonal : ∀ f', IsClass f' → cupProduct a b f' f = 0) (x : G) : f x = 0 := by
  have key (u v : Fin g → ℤ_[p]) : ∑ i, (u i * f (b i) - v i * f (a i)) = 0 := by
    obtain ⟨f', hf', ha, hb⟩ := exists_class h u v
    simpa only [cupProduct, ha, hb] using orthogonal f' hf'
  have closed : IsClosed {x | f x = 0} := isClosed_eq hf.continuous continuous_const
  suffices ∀ i, f (FoxCocycles.generators a b c i) = 0 from FoxCocycles.mem_of_generators h
    (MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) hf.map_mul).ker closed this x
  have single (i j : Fin g) : ((Pi.single i 1 : Fin g → ℤ_[p]) j : ℚ_[p]) = if j = i then 1 else 0 := by
    split_ifs <;> simp [*]
  rintro ((i | i) | i)
  · simpa [single] using key 0 (Pi.single i 1)
  · simpa [single] using key (Pi.single i 1) 0
  · exact (i.cast hn).elim0

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness

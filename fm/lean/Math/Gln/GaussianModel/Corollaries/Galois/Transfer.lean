import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer

namespace ModelCorollaries.Statement.Galois

open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory
open GaussianFoundations.Galois (NoSmallSubgroups)
open GaussianFoundations.Ideles (Place)
open Maass.Legs (eventually_primesAbove)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'} {E T : Type}
  [Field E] [NumberField E] [Group T] [TopologicalSpace T] {P : Place E → T → Prop} {Λ : Labels N E}

def Carries (Λ : Labels N E) (P : Place E → T → Prop) : Prop := ∃ γ : Λ.group →ₜ* T, ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → P v (γ u)

def Occurs (Θ : Integers.Theta L) (P : Place E → T → Prop) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N E), Carries Λ P

variable [Integers.Large L]

theorem Carries.relabel (h : Carries Λ P) (Λ' : Labels N E) : Carries Λ' P := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨g, mem, same⟩ := Λ'.exists_conj Λ
  refine ⟨ρ.comp ⟨.mk' (fun u => ⟨_, (mem u).1 u.2⟩) fun _ _ => Subtype.ext (by simp), .subtype_mk (by fun_prop) _⟩, ?_⟩
  filter_upwards [h, same] with v h same u f using h _ ((same u _ rfl).1 f)

variable (lie : NoSmallSubgroups T)
include lie

theorem Carries.comap {f : Z' →ₜ* Z} (h : Carries Λ P) (m : IsMorphism N' N f) (onto) : Carries (Λ.comap m onto) P := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨Y, π, lie, a, b⟩ := exists_through Λ.isOpen Λ.cls ρ lie_ideleClasses lie
  refine ⟨ρ.comp (Automorphic.Tower.restrict f _), eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_primesAbove.2 h, m.frobenius π lie] with p h conj v mem u ⟨c, q, θ, n, k, pow⟩
  obtain rfl := eq_of_primesAbove mem n
  obtain ⟨x, e⟩ := conj _ θ (isFrobenius_frob N p) k
  replace e : π (f u) = π ((x * frob N p * x⁻¹) ^ primeDegree v) := by rw [pow, map_pow, map_pow, map_pow, e]
  obtain ⟨w, a⟩ := a ⟨f u, u.2⟩ _ e
  have := h v mem ⟨_, w⟩ ⟨a.trans c, p, _, mem, (isFrobenius_frob N p).conj x, rfl⟩
  rwa [(b ⟨f u, u.2⟩ _ e).2] at this

theorem Occurs.absolute (h : Occurs Θ P) (a : IsAbsolute N) : ∃ Λ : Labels N E, Carries Λ P := by
  obtain ⟨Y, M, Λ, h⟩ := h
  obtain ⟨f, r⟩ := a.exists_restricts M
  exact ⟨_, h.comap lie (.of_restricts r) r.surjective⟩

theorem Occurs.transfer [CountablyMany] [Integers.Large L'] (h : Occurs Θ' P) (s : SameGroup Θ Θ') : Occurs Θ P := by
  obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨Z', N', a'⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨Λ, h⟩ := h.absolute lie a'
  obtain ⟨e, m⟩ := s a a'
  exact ⟨Z, N, _, h.comap lie m e.surjective⟩

end ModelCorollaries.Statement.Galois

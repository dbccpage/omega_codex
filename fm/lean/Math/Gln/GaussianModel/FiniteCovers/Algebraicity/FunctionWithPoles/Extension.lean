import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Set

variable {I : Index} {X : Primes} {R R' A : Carrier I} {ι : Type}

@[simps] def Mark.extend (m : Mark A) (f : I.P → R.Hom A) (h : Internal f) : Mark (R.prod A) where
  __ := m
  pole p := .prodMap 0 (m.pole p)
  form p := .prod 0 ((m.form p).comp (.snd R A - (f p).comp (.fst R A)))
  internal_pole := by have := m.internal_pole; fun_prop
  internal_form := by have := m.internal_form; fun_prop
  pole_pole := by simp [m.pole_pole]
  form_pole := by simp [m.form_pole]

structure Extension (X : Primes) (ι : Type) (R A : Carrier I) where
  sub : Marking X ι A
  shear : ι → I.P → R.Hom A
  internal (b) : Internal (shear b)
  few (b) : (sub.primes b).IsSparsePrimeSet

namespace Extension

@[simps] def total (E : Extension X ι R A) (w : R.Widths) : Marking X ι (R.prod A) where
  primes := E.sub.primes
  mark b γ := (E.sub.mark b γ).extend (E.shear b) (E.internal b)
  width := w.prod E.sub.width
  disjoint := E.sub.disjoint
  good := E.sub.good
  split b := (E.sub.split b).imp_right fun h γ => by rw [h γ]
  few := .inl E.few

@[simps] def comap (E : Extension X ι R A) (g : R'.Hom R) : Extension X ι R' A :=
  ⟨E.sub, fun b p => (E.shear b p).comp g, fun b => by have := E.internal b; fun_prop, E.few⟩

structure Tighter (F G : Extension X ι R A) : Prop where
  shear : F.shear = G.shear
  primes : F.sub.primes = G.sub.primes
  width : F.sub.width = G.sub.width
  pole (b γ) : (F.sub.mark b γ).pole = (G.sub.mark b γ).pole
  form (b γ) : (F.sub.mark b γ).form = (G.sub.mark b γ).form
  modulus (b γ) : (F.sub.mark b γ).modulus = (G.sub.mark b γ).modulus
  up (b γ) : 2 * (F.sub.mark b γ).up ≤ (G.sub.mark b γ).up
  down (b γ) : (G.sub.mark b γ).down ≤ (F.sub.mark b γ).down

variable [Fintype ι] (T : Theory I X)

structure Filtered (G : Extension X ι R A) (w : R.Widths) (t ε : I.K) (C : T.gen.Noise A) (φ : I.K → I.K) : Prop where
  le_box : C ≤ T.gen.box G.sub.width t
  neutral : T.Neutral C
  whole : T.piece G.sub t 0 ε⁻¹ = T.gen.box G.sub.width t
  gap_le : T.rk.gap C (T.piece G.sub t 0 0) ≤ ε⁻¹
  internal : Internal φ
  last : φ ε⁻¹ ≤ 0
  sub_le {v v'} : 0 ≤ v → v ≤ v' → v' ≤ ε⁻¹ → φ v - φ v' ≤ (v' - v) * T.rk.gap C (T.piece G.sub t 0 v)
  shortfall {v r} : v ∈ Icc 0 ε⁻¹ → 0 ≤ r → let Z := T.piece G.sub t 0 v ⊔ C; ∃ H, T.Ht 0 Z H ∧
    T.h0 G.sub t v ≤ T.gain (G.total w) 0 ((T.gen.box w r).prod Z) - H + v * T.rk.dim Z + φ v + ε ^ 2
  exact {r} : 0 ≤ r → T.degree G.sub t ≤ T.gain (G.total w) 0 ((T.gen.box w r).prod (T.gen.box G.sub.width t))

def failure (G : Extension X ι (int I) A) (t u : I.K) : I.K := T.h0 G.sub t u + u * t - T.h0 (G.total 0) t u

end Extension

def Theory.HasSeesaw (T : Theory I X) : Prop := ∀ p : ℕ, X.Good p → ∃ κ : ℕ,
  ∀ {ι : Type} [Fintype ι] {R A : Carrier I} (F G : Extension X ι R A) {m : I.K} {p₀ : I.P} {ρ : Point R} {α : Point A}
    {t u c ε : I.K} {C φ}, p₀.val = p → 0 < t → 0 < u → 0 < c → ε ∈ Ioc 0 2⁻¹ → F.Tighter G →
    T.IsVector (F.total (.const R m)) p₀ none 0 u (couple ρ α) → (F.total (.const R m)).logConductor p₀ ≤ c.log →
    (c * u) ^ 2 * t ≤ ε ^ κ → G.Filtered T (.const R m) t ε C φ →
    ∀ v v', 0 ≤ v → v < v' → ∃ x ∈ Icc v v', (v' - v) * (G.comap ρ.hom).failure T t x ≤ κ * ε

end FiniteCoverTheory.DivisibilityMarkings

import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.SmallDimension
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.UnipotentCommutator

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingSimpleDimensionFour

open Module

variable {F L : Type} [Field F] [AddCommGroup L] [Module F L]

theorem R_sq (N : Submodule F L) {f : Module.End F L} (hf : ∀ x ∈ N, f x ∈ N) {c : F}
    (h : f * f = c • 1) : f.restrict hf * f.restrict hf = c • 1 :=
  LinearMap.ext fun x => Subtype.ext (by simpa using congrArg (fun φ : Module.End F L => φ x.1) h)

theorem R_anti (N : Submodule F L) {f g : Module.End F L} (hf : ∀ x ∈ N, f x ∈ N)
    (hg : ∀ x ∈ N, g x ∈ N) (h : f * g = -(g * f)) :
    f.restrict hf * g.restrict hg = -(g.restrict hg * f.restrict hf) :=
  LinearMap.ext fun x => Subtype.ext (by simpa using congrArg (fun φ : Module.End F L => φ x.1) h)

theorem R_comm (N : Submodule F L) {f g : Module.End F L} (hf : ∀ x ∈ N, f x ∈ N)
    (hg : ∀ x ∈ N, g x ∈ N) (h : f * g = g * f) :
    f.restrict hf * g.restrict hg = g.restrict hg * f.restrict hf :=
  LinearMap.ext fun x => Subtype.ext (by simpa using congrArg (fun φ : Module.End F L => φ x.1) h)

theorem Q_sq (N : Submodule F L) {f : Module.End F L} (hf : N ≤ N.comap f) {c : F}
    (h : f * f = c • 1) : N.mapQ N f hf * N.mapQ N f hf = c • 1 :=
  Submodule.linearMap_qext N (LinearMap.ext fun x => by
    simpa [Submodule.mapQ_apply] using congrArg (fun φ : Module.End F L => N.mkQ (φ x)) h)

theorem Q_anti (N : Submodule F L) {f g : Module.End F L} (hf : N ≤ N.comap f)
    (hg : N ≤ N.comap g) (h : f * g = -(g * f)) :
    N.mapQ N f hf * N.mapQ N g hg = -(N.mapQ N g hg * N.mapQ N f hf) :=
  Submodule.linearMap_qext N (LinearMap.ext fun x => by
    simpa [Submodule.mapQ_apply] using congrArg (fun φ : Module.End F L => N.mkQ (φ x)) h)

theorem Q_comm (N : Submodule F L) {f g : Module.End F L} (hf : N ≤ N.comap f)
    (hg : N ≤ N.comap g) (h : f * g = g * f) :
    N.mapQ N f hf * N.mapQ N g hg = N.mapQ N g hg * N.mapQ N f hf :=
  Submodule.linearMap_qext N (LinearMap.ext fun x => by
    simpa [Submodule.mapQ_apply] using congrArg (fun φ : Module.End F L => N.mkQ (φ x)) h)

section M

variable [FiniteDimensional F L]

theorem four_simple (h2 : (2 : F) ≠ 0) (a b : Module.End F L) (u v : (Module.End F L)ˣ) (m n : F)
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a * a = m • 1) (hb : b * b = n • 1) (hab : a * b = -(b * a))
    (hua : a * u.1 = u.1 * a) (hub : b * u.1 = u.1 * b) (hva : a * v.1 = v.1 * a)
    (hvb : b * v.1 = v.1 * b)
    (hL : finrank F L ≤ 4) (hC : ((u * v * u⁻¹ * v⁻¹).1 - 1) ^ 2 ≠ 0) :
    finrank F L = 4 ∧ ∀ N : Submodule F L, (∀ x ∈ N, a x ∈ N) → (∀ x ∈ N, b x ∈ N) →
      (∀ x ∈ N, u.1 x ∈ N) → (∀ x ∈ N, v.1 x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  have hpos : 0 < finrank F L := by
    by_contra h0
    have h0' : finrank F L = 0 := by omega
    have hsub : Subsingleton L := Module.finrank_zero_iff.mp h0'
    apply hC; ext x; exact Subsingleton.elim _ _
  have comm1 : ∀ c e : F, u.1 = c • 1 → v.1 = e • 1 → False := by
    intro c e hu hv
    have huv : u * v = v * u := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hu, hv]
      exact (((Commute.refl (1 : Module.End F L)).smul_left c).smul_right e).eq)
    have h1 : u * v * u⁻¹ * v⁻¹ = 1 := by rw [huv]; group
    apply hC; rw [h1]; simp
  refine ⟨?_, ?_⟩
  · by_contra hd
    obtain ⟨_, hs⟩ := AnticommutingSmallDimension.small h2 a b m n hm hn ha hb hab hpos (by omega)
    obtain ⟨c, hc⟩ := hs u.1 hua hub
    obtain ⟨e, he⟩ := hs v.1 hva hvb
    exact comm1 c e hc he
  · intro N haN hbN huN hvN
    by_contra hne
    push Not at hne
    have hN0 : 0 < finrank F N := Nat.pos_of_ne_zero (fun h => hne.1 (Submodule.finrank_eq_zero.mp h))
    have hNlt : finrank F N < finrank F L := Submodule.finrank_lt hne.2
    have hq := Submodule.finrank_quotient_add_finrank N
    obtain ⟨_, hsN⟩ := AnticommutingSmallDimension.small h2 (a.restrict haN) (b.restrict hbN) m n hm hn
      (R_sq N haN ha) (R_sq N hbN hb) (R_anti N haN hbN hab) hN0 (by omega)
    obtain ⟨c, hc⟩ := hsN (u.1.restrict huN) (R_comm N haN huN hua) (R_comm N hbN huN hub)
    obtain ⟨e, he⟩ := hsN (v.1.restrict hvN) (R_comm N haN hvN hva) (R_comm N hbN hvN hvb)
    have hu : ∀ y ∈ N, u.1 y = c • y := fun y hy => by
      have := congrArg (fun φ : Module.End F N => (φ ⟨y, hy⟩).1) hc; simpa using this
    have hv : ∀ y ∈ N, v.1 y = e • y := fun y hy => by
      have := congrArg (fun φ : Module.End F N => (φ ⟨y, hy⟩).1) he; simpa using this
    have haQ : N ≤ N.comap a := fun x hx => haN x hx
    have hbQ : N ≤ N.comap b := fun x hx => hbN x hx
    have huQ : N ≤ N.comap u.1 := fun x hx => huN x hx
    have hvQ : N ≤ N.comap v.1 := fun x hx => hvN x hx
    obtain ⟨_, hsQ⟩ := AnticommutingSmallDimension.small h2 (N.mapQ N a haQ) (N.mapQ N b hbQ) m n hm hn
      (Q_sq N haQ ha) (Q_sq N hbQ hb) (Q_anti N haQ hbQ hab) (by omega) (by omega)
    obtain ⟨c', hc'⟩ := hsQ (N.mapQ N u.1 huQ) (Q_comm N haQ huQ hua) (Q_comm N hbQ huQ hub)
    obtain ⟨e', he'⟩ := hsQ (N.mapQ N v.1 hvQ) (Q_comm N haQ hvQ hva) (Q_comm N hbQ hvQ hvb)
    have hu' : ∀ x, N.mkQ (u.1 x) = c' • N.mkQ x := fun x => by
      have := congrArg (fun φ : Module.End F (L ⧸ N) => φ (N.mkQ x)) hc'
      simpa [Submodule.mapQ_apply] using this
    have hv' : ∀ x, N.mkQ (v.1 x) = e' • N.mkQ x := fun x => by
      have := congrArg (fun φ : Module.End F (L ⧸ N) => φ (N.mkQ x)) he'
      simpa [Submodule.mapQ_apply] using this
    exact hC (UnipotentCommutatorInverse.comm_unip N hne.1 hne.2 u v c e c' e' hu hv hu' hv')

end M

end AnticommutingSimpleDimensionFour
end PadicSections.G.LocalCurveModels

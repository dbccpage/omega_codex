import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix IsLocalRing TrivSqZeroExt
variable {Λ D U B X Z : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] [CommRing Z] {r h : ℕ}

def Kills (φ : B →+* X) (s : B →+* B) (𝔓 : Ideal B) (F : B) : Prop :=
  ∃ (K : Type) (_ : Field K) (ξ : B →+* DualNumber K), RingHom.ker φ ≤ RingHom.ker ξ ∧
    (∀ b, (ξ b).fst = 0 ↔ b ∈ 𝔓) ∧ (∀ b, s b = b → (ξ b).snd = 0) ∧ (∃ b, (ξ b).snd ≠ 0) ∧ (ξ F).snd = 0

namespace Eis
variable (S : Eis Λ U) (𝔶 : Ideal Λ)

def plus : Ideal Λ := Ideal.span {S.L, S.q * S.L'}

structure Twist (χ : Λ →+* Z) where
  gΛ : Λ ≃+* Λ
  gZ : Z →+* Z
  g : U → U
  σ : U
  u : U
  e : U
  comm : ∀ x, gZ (χ x) = χ (gΛ x)
  fix : ∀ x, gΛ x ∈ 𝔶 ↔ x ∈ 𝔶
  mapL : Associated (gΛ S.L) S.L
  mapL₁ : Associated (gΛ S.L₁) S.L₁
  der : ∀ a x, (S.p : Λ) ∣ gΛ (S.der a x) - S.der (g a) (gΛ x)
  order : ∀ a, g^[S.p] a = a
  fixσ : g σ = σ
  derσ : ∃ c : Λˣ, S.dL σ - c * S.L' ∈ Ideal.span {(S.p : Λ), S.L}

variable {S 𝔶} in
structure Twist.IsThick {χ : Λ →+* Z} (T : S.Twist 𝔶 χ) (γ : U → Z) : Prop where
  modp : ∀ a b, γ a * χ (S.dL b) - γ b * χ (S.dL a) ∈ Ideal.span {(S.p : Z), χ S.L}
  unit : ∃ a, IsUnit (γ a)
  sec : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → ∀ b (k : ℕ), ∃ s ∉ 𝔤, ∃ x,
    χ s * γ b - χ x * γ a ∈ S.plus.map χ ⊔ Ideal.span {(S.p : Z) ^ k}
  tors : S.q * γ T.σ ∈ S.plus.map χ
  cocycle : γ (T.g T.e) - γ T.e - S.q * γ T.u ∈ S.plus.map χ
  equiv : ∀ a b, T.gZ (γ a) * γ (T.g b) - T.gZ (γ b) * γ (T.g a) ∈ S.plus.map χ

variable (ψ : Λ →+* D) (φ : B →+* X) (r)

structure Germ where
  π : B →+* Λ
  ρ : X →+* D
  t : X
  w : Fin r → B
  u : U → B
  γ : U → X
  site : S.Site 𝔶 ψ
  π_onto : Function.Surjective π
  ρ_onto : Function.Surjective ρ
  comm : ∀ b, ρ (φ b) = ψ (π b)
  ker : RingHom.ker ρ = ideal (vecCons t (φ ∘ w))
  frame : IsFrame (vecCons (S.p : X) (vecCons t (φ ∘ w)))
  lead : ∀ a, φ (u a) - t * γ a ∈ ideal (φ ∘ w)
  modp : S.ModP ψ (ρ ∘ γ)
  smooth : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → ∀ b, π b ∈ S.J →
    InAt φ (ideal (vecCons (S.p : X) (vecCons t (φ ∘ w)))) (𝔤.comap π)
      (ideal (vecCons (S.p : B) (vecCons (u a) w))) (φ b)

namespace Germ
variable {S 𝔶 ψ φ r} (G : S.Germ r 𝔶 ψ φ)

abbrev 𝔪 : Ideal X := ideal (vecCons (S.p : X) (vecCons G.t (φ ∘ G.w)))

def IsFun (F : X) : Prop := ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → RegAt φ G.𝔪 (𝔤.comap G.π) F

structure Wild [IsLocalRing B] [IsLocalRing Λ] (s : B →+* B) (y : Fin h → B) (I : Ideal B)
    (C C' : Matrix (Fin 2) (Fin 2) B) (a₁ : U) : Prop where
  closed : 𝔶 = maximalIdeal Λ
  pos : ∃ γ', S.PositiveFor 𝔶 ψ (C.map G.π) (C'.map G.π) γ' ∧ S.Iso 𝔶 ψ (G.ρ ∘ G.γ) γ'
  invol : ∀ b, s (s b) = b
  sub_mem : ∀ b, s b - b ∈ ideal y
  coll : ideal y ≤ Ideal.span ((fun b => s b - b) '' I)
  u_mem : ∀ a, G.u a ∈ I
  I_le : I ≤ RingHom.ker G.π
  w_inv : ∀ j, s (G.w j) = G.w j
  t_eq : G.t = φ (G.u a₁)
  t_inv : s (G.u a₁) = G.u a₁
  col : ∀ i, C i 0 ∈ ideal y
  unit : IsUnit (C' 0 0)
  coord : IsCoord (G.π ∘ Sum.elim y ![(S.p : B), C 0 1, C 1 1, C'.det])
  gen : ∃ T ∈ I, T - s T ∈ Ideal.span {C 0 0, C 1 0} ⊔ maximalIdeal B * ideal y ∧
    I ≤ Ideal.span (insert T {b ∈ I | s b = b}) ⊔ (ideal (φ ∘ G.w)).comap φ
  curve : ∃ 𝔢 : Ideal B, 𝔢.IsPrime ∧ (ideal (φ ∘ G.w)).comap φ ≤ 𝔢 ∧ ¬ I ≤ 𝔢 ∧ I ≤ 𝔢.comap s ∧
    s (C + S.q • C').det ∈ 𝔢 ∧ ∀ b ∈ 𝔢, S.q * G.π b ∈ ideal (G.π ∘ y) ⊔ Ideal.span {S.L₁}

structure IsSurface (y : Fin h → B) (a₁ : U) (𝔓 : Ideal B) : Prop where
  prime : 𝔓.IsPrime
  le : RingHom.ker φ ⊔ ideal y ≤ 𝔓
  good : ∃ 𝔤, S.Good 𝔤 ∧ 𝔓 ≤ 𝔤.comap G.π
  p_notMem : (S.p : B) ∉ 𝔓
  t_notMem : G.u a₁ ∉ 𝔓
  w_notMem : ∀ j, G.w j ∉ 𝔓
  coord : CoordAt (𝔓.map (Ideal.Quotient.mk (RingHom.ker φ))) (Ideal.Quotient.mk (RingHom.ker φ) ∘ y)
  generate : ∀ b ∈ 𝔓, MemAt 𝔓 (RingHom.ker φ ⊔ ideal y) b

end Germ
end Eis
end ArtinAllFields.EisensteinContinuation₃

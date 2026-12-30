import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ObstructionRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

open Classical in
def locCond {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀]
    (S₀ : D.K.Lev) (w : Place p) : Submodule R₀ (D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) :=
  if Wild (D.K.prime w) ∨ w ∈ S₀.set then DiscreteCohomology.B1 (obstructionRep X N₀) w.D
  else DiscreteCohomology.B1 (obstructionRep X N₀) w.D ⊔ (DiscreteCohomology.Z1 (obstructionRep X N₀) w.D ⊓ (Submodule.span R₀ ((Set.range fun jm : Fin n × N₀ => MatrixVectorAlgebra.z jm.1 ⊗ₜ[R₀] jm.2) ∪
      Set.range fun am : ℕ × N₀ => ((X (frob (D.K.prime w)) - 1) ^ am.1) ⊗ₜ[R₀] am.2)).comap
      (LinearMap.proj (R := R₀) (φ := fun _ : D.K.G => (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (tau (D.K.prime w))))

theorem lift_of_killed {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Finite (ResidueField R₀)] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) [IsLocalHom φ] (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀)
    (lam₀ : 𝒰 O D.K n) (hφ : φ l₀ = Ideal.Quotient.mk 𝔶 lam₀)
    (hX : ∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y)
    (S₀ S : D.K.Lev) (hS₀ : core O n D S₀ ≤ 𝔶) (hle : S₀ ≤ S) (hA : D.IsLevel A.set S) (hdeep : S.IsDeep)
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) (hI : ∀ r ∈ sols O n S, g r ∈ N)
    (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0)
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z) :
    ∃ (N₀ : Submodule R₀ N) (_ : Finite N₀) (σ : Type) (_ : Fintype σ) (v : σ → Place p)
      (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (t : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)),
      IsReps D.K.K S.set v ∧ (∀ i, (D.K.prime (v i)).place = v i) ∧
      c ∈ DiscreteCohomology.Z2 (obstructionRep X N₀) ⊤ ∧ (∀ w ∉ S.set, Unram2 ⊤ w c) ∧ (∀ i, SmoothOn (v i).D (t i)) ∧
      (∀ i (a b : D.K.G), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = obstructionRep X N₀ a (t i b) - t i (a * b) + t i a) ∧
      (∀ u : D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀), SmoothOn ⊤ u → (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) →
        (∀ a b, l₀ ^ 6 • c a b = obstructionRep X N₀ a (u b) - u (a * b) + u a) →
        (∀ i, (fun a => l₀ ^ 6 • t i a) - u ∈ locCond X N₀ S₀ (v i)) →
        ∃ P : Sol D.K n (TwistedSquareZeroRing N (g (lam₀ ^ 6))), IsSol S P ∧
          (∀ a, P.co (.loc a) = ιT N (g (lam₀ ^ 6)) (g (Ser.X O (SCo.loc a)))) ∧
          ∀ a, P.co a - ιT N (g (lam₀ ^ 6)) (g (Ser.X O a)) ∈ twKer N (g (lam₀ ^ 6))) ∧
      ∃ (M₁ : Type) (_ : AddCommGroup M₁) (_ : Finite M₁) (π : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ M₁) (u₁ : D.K.G → M₁) (e : ℕ),
        (∀ m : M₁, p ^ e • m = 0) ∧ (∀ m : N₀, p ^ e • m = 0) ∧ (∀ g m, π (obstructionRep X N₀ g m) = π m) ∧ SmoothOn ⊤ u₁ ∧
        (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
        (∀ a b, π (c a b) = u₁ b - u₁ (a * b) + u₁ a) ∧
        (∀ i, Wild (D.K.prime (v i)) → ∃ χ : D.K.G → M₁, (∀ a b : Dec (D.K.prime (v i)), χ (a * b) = χ a + χ b) ∧
          SmoothOn (v i).D χ ∧ (∀ a : Dec (D.K.prime (v i)), ↑a ∈ Tors (D.K.prime (v i)) → χ a = 0) ∧
          ∀ a : D.K.G, ↑a ∈ (v i).D → π (t i a) - u₁ a = χ a) ∧
        ∀ (ē : N₀ →+ ZMod (p ^ e)) (j : Fin (n + 1)), ∃ ê : M₁ →+ ZMod (p ^ e), ∀ (x : MatrixVectorAlgebra n R₀) (z : N₀),
          ê (π (x ⊗ₜ[R₀] z)) = ē ((∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z) :=
  ArtinAllFieldsProofs.LiftOfKilledObstruction.lift_of_killed' φ X l₀ lam₀ hφ hX S₀ S hS₀ hle hA hdeep C N g hN h𝔶 hI hl hact

end ArtinAllFieldsProofs.BasePointObstruction

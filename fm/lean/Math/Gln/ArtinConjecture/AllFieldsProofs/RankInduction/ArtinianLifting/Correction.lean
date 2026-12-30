import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.DescendedObstruction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolution.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

open Classical in
def locCond' {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀]
    (S₀ : D.K.Lev) (w : Place p) : Submodule R₀ (D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) :=
  if Wild (D.K.prime w) ∨ w ∈ S₀.set then DiscreteCohomology.B1 (obstructionRep X N₀) w.D
  else DiscreteCohomology.B1 (obstructionRep X N₀) w.D ⊔ (DiscreteCohomology.Z1 (obstructionRep X N₀) w.D ⊓ (Submodule.span R₀ ((Set.range fun jm : Fin n × N₀ => MatrixVectorAlgebra.z jm.1 ⊗ₜ[R₀] jm.2) ∪
      Set.range fun am : ℕ × N₀ => ((X (frob (D.K.prime w)) - 1) ^ am.1) ⊗ₜ[R₀] am.2)).comap
      (LinearMap.proj (R := R₀) (φ := fun _ : D.K.G => (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (tau (D.K.prime w))))

theorem correct {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Finite (ResidueField R₀)] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) [IsLocalHom φ] (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀)
    (lam₀ : 𝒰 O D.K n) (hφ : φ l₀ = Ideal.Quotient.mk 𝔶 lam₀)
    (hX : ∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y)
    (S₀ S : D.K.Lev) (hS₀ : core O n D S₀ ≤ 𝔶) (hle : S₀ ≤ S) (hA : D.IsLevel A.set S) (hdeep : S.IsDeep)
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) (hI : ∀ r ∈ sols O n S, g r ∈ N)
    (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0)
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z)
    (x₀ : D.K.G → El n C) (hlc : IsLocallyConstant x₀) (h1 : x₀ 1 = 1)
    (hinv : ∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a)
    (hmod : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (((uS O D.K n).map g).x a).map (Ideal.Quotient.mk N))
    (N₀ : Submodule R₀ N) [Finite N₀] (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hc : ∀ a b, groupLaw₂ ((uS O D.K n).map g).t (x₀ a) (x₀ b) = groupLaw₂ ((uS O D.K n).map g).t (1 + ι₀ N N₀ (c a b)) (x₀ (a * b)))
    {σ : Type} [Fintype σ] (v : σ → Place p) (hv : IsReps D.K.K S.set v) (hpl : ∀ i, (D.K.prime (v i)).place = v i)
    (y : σ → D.K.G → El n C) (hylc : ∀ i, IsLocallyConstant (y i))
    (hyh : ∀ i a b, ↑a ∈ (v i).D → ↑b ∈ (v i).D → y i (a * b) = groupLaw₂ ((uS O D.K n).map g).t (y i a) (y i b))
    (s : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hs : ∀ i a, ↑a ∈ (v i).D → x₀ a = groupLaw₂ ((uS O D.K n).map g).t (1 + ι₀ N N₀ (s i a)) (y i a))
    (hwild : ∀ i (hw : Wild (D.K.prime (v i))) (a : Dec (D.K.prime (v i))),
      groupLaw₂ ((uS O D.K n).map g).t (y i a) (((uS O D.K n).map g).j ⟨_, hw⟩) =
        groupLaw₂ ((uS O D.K n).map g).t (((uS O D.K n).map g).j ⟨_, hw⟩) (((uS O D.K n).map g).c ⟨_, hw⟩ a))
    (htame : ∀ i (hw : ¬ Wild (D.K.prime (v i))), ∃ η' : Fin (n + 1) → C,
      (∀ k, Ideal.Quotient.mk N (η' k) = Ideal.Quotient.mk N (((uS O D.K n).map g).η ⟨_, hw⟩ k)) ∧
      (y i (tau (D.K.prime (v i)))).y = 1 + orderPolyShift ((uS O D.K n).map g).t η' (y i (frob (D.K.prime (v i)))).y)
    (u : D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (hu : SmoothOn ⊤ u)
    (hunr : ∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u (a * j) = u a)
    (hdu : ∀ a b, l₀ ^ 6 • c a b = obstructionRep X N₀ a (u b) - u (a * b) + u a)
    (hloc : ∀ i, (fun a => l₀ ^ 6 • s i a) - u ∈ locCond' X N₀ S₀ (v i)) :
    ∃ P : Sol D.K n (TwistedSquareZeroRing N (g (lam₀ ^ 6))), IsSol S P ∧
      (∀ a, P.co (.loc a) = ιT N (g (lam₀ ^ 6)) (g (Ser.X O (SCo.loc a)))) ∧
      ∀ a, P.co a - ιT N (g (lam₀ ^ 6)) (g (Ser.X O a)) ∈ twKer N (g (lam₀ ^ 6)) := by
  refine ArtinAllFieldsProofs.SquareZeroCorrection.correct_core φ X l₀ lam₀ hφ hX S₀ S hS₀ C N g hN h𝔶 hI hl hact x₀ hlc h1 hinv hmod N₀ c hc v hv hpl y s hs
    hwild htame u hu hunr hdu fun i => ?_
  have h := hloc i
  unfold locCond' at h
  split_ifs at h with hcnd
  · exact Or.inl h
  · exact Or.inr ⟨fun h' => hcnd (Or.inl h'), fun h' => hcnd (Or.inr h'), h⟩

end ArtinAllFieldsProofs.LiftOfKilledObstruction

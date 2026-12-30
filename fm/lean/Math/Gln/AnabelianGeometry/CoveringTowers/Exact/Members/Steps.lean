import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Filter Matrix

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

def PairingStep : Prop := ∀ M : Model Φ, Nonempty (M.Pairing ρ)

def ImageStep : Prop :=
  ∀ (M : Model Φ) (B : M.Pairing ρ) (O : OpenSubgroup Φ.group), ∃ j : ℕ,
    ∀ u : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module,
      u - 1 ∈ Iwasawa.augmentationIdeal p (Layer Φ.kernel) ^ j •
        (⊤ : Submodule (Iwasawa p (Layer Φ.kernel)) (Module.End (Iwasawa p (Layer Φ.kernel)) _)) →
      (∀ v w, B.form (u v) (u w) = B.form v w) →
      (u.baseChange (FractionRing (Iwasawa p (Layer Φ.kernel)))).det = 1 →
      ∃ e ∈ O, ρ.hom (Φ.proj e) = 1 ∧ ∀ v, ∃ w : M.complex.module, M.action.rep e v = u v + p • w

def KernelStep : Prop :=
  ∀ O : OpenSubgroup Φ.group,
    (∀ s : DualModule Φ, s ≠ 0 → ∃ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup,
      (Set.range (johnson c s)).Infinite) ∧
    ∀ s t : DualModule Φ, LinearIndependent (ZMod p) ![s, t] →
      {η | ∃ η', ∀ c ∈ magnusKernel Φ (derived Φ.kernel 1) ⊓ O.toSubgroup,
        johnson c s η' = johnson c t η}.Finite

def SpanStep : Prop :=
  ∀ (W : Subgroup Φ.group) [W.Normal], IsOpenIn W (derived Φ.kernel 1) →
    (∃ c ∈ magnusKernel Φ W, ∃ s : DualModule Φ, johnson c s ≠ 0) ∧
    ∃ φ : Layer Φ.kernel × Layer Φ.kernel →₀ ZMod p, φ ≠ 0 ∧
      ∀ B : DualModule Φ →ₗ[ZMod p] Module.End (ZMod p) (DualModule Φ),
        (∀ x s t, B (translation Φ x s) (translation Φ x t) = translation Φ x (B s t)) →
        ∀ S : Finset (DualModule Φ), ∃ B' ∈ Submodule.span (ZMod p)
          {B' | ∃ c ∈ magnusKernel Φ W, ∃ x y,
            B' = (johnson c).compl₁₂ (translation Φ x) (translation Φ y)},
          ∀ s ∈ S, ∀ t ∈ S,
            B' s t = φ.sum fun x a => a • B (translation Φ x.1 s) (translation Φ x.2 t)

def TranslationStep : Prop :=
  ∀ (W : Subgroup Φ.group) [W.Normal], IsOpenIn W (derived Φ.kernel 1) →
    ∀ᶠ s : DualModule Φ in cofinite, ∀ O : OpenSubgroup Φ.group,
      (∃ S₀ : Finset (DualModule Φ), ∀ f : Module.End (ZMod p) (DualModule Φ),
        (∀ x, Commute f (translation Φ x)) → (∀ t ∈ S₀, f t = 0) → ∀ S : Finset (DualModule Φ),
          ∃ a ∈ Algebra.adjoin (ZMod p) (johnsonOperators Φ (magnusKernel Φ W ⊓ O.toSubgroup) s),
            ∀ t ∈ S, a t = f t) ∧
      ∀ b : ℕ, ∃ S : Finset (DualModule Φ), ∀ A : Submodule (ZMod p) (DualModule Φ),
        Module.rank (ZMod p) A ≤ b →
        (∀ a ∈ johnsonOperators Φ (magnusKernel Φ W ⊓ O.toSubgroup) s, ∀ t ∈ A, a t ∈ A) →
        ∀ t ∈ A, t ∈ S

def DeepStep : Prop :=
  ∀ e : Φ.group, IsGeneral ρ (Φ.proj e) → ∀ (S : Finset (DualModule Φ)) (m : ℕ),
    ∃ (L : Subgroup Φ.group) (hL : derived Φ.kernel 1 ≤ L) (he : e ∈ Subgroup.normalizer (L : Set _))
      (η : (Fin (m + 1) → ZMod p) →ₗ[ZMod p] Characters p L),
      (∀ a (x : L), η a ⟨_, (he x).1 x.2⟩ = η a x) ∧
        ∀ a ≠ 0, restrict hL (η a) ≠ 0 ∧ IsDeep Φ S L (restrict hL (η a))

def FixedStep : Prop :=
  ∀ e : Φ.group, IsGeneral ρ (Φ.proj e) →
    (∀ S : Finset (DualModule Φ), ∃ ψ, Avoids ψ S ∧ ∀ x, ψ (MulAut.conjNormal e x) = ψ x) ∧
    ∀ (W : Subgroup Φ.group) [W.Normal] (m : ℕ), IsOpenIn W (derived Φ.kernel 1) →
      ∃ ξ : (Fin m → ZMod p) →ₗ[ZMod p] Characters p W, Function.Injective ξ ∧
        (∀ a, act e (ξ a) = ξ a) ∧ ∀ a ≠ 0, ∀ z ∈ derived Φ.kernel 1, e * z * e⁻¹ * z⁻¹ ∈ W →
          act z (ξ a) = ξ a → z ∈ W

def OperatorsStep : Prop :=
  ∀ (W : Subgroup Φ.group) [W.Normal], IsOpenIn W (derived Φ.kernel 1) →
    ∀ᶠ s : DualModule Φ in cofinite, ∀ (O : OpenSubgroup Φ.group) (W₁ : Subgroup Φ.group) [W₁.Normal],
      IsOpenIn W₁ (derived Φ.kernel 1) → ∃ (b : ℕ) (S₀ S : Finset (DualModule Φ)), ∀ L η, IsDeep Φ S L η →
        ∃ A ≤ fixedSpace Φ L, Module.finrank (ZMod p) (fixedSpace Φ L) ≤ Module.finrank (ZMod p) A + b ∧
          ∀ f : Module.End (ZMod p) (DualModule Φ), (∀ t ∈ S₀, f t = 0) → (∀ t, f t ∈ A) →
            ∃ a ∈ Algebra.adjoin (ZMod p) (johnsonOperators Φ (magnusKernel Φ W ⊓ O.toSubgroup) s ∪
              johnsonOperators Φ (magnusKernel Φ W₁) η), ∀ t ∈ fixedSpace Φ L, a t = f t

def IrreducibleStep : Prop :=
  ∀ (n : ℕ) (V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), 0 < n →
    IsOpen (V₀.ker : Set (derived Φ.kernel 1)) → Submodule.span (PadicAlgCl p) (Set.range V₀) = ⊤ →
    ∃ S₀ : Finset (DualModule Φ), ∀ ψ, Avoids ψ S₀ → ∀ᶠ h in atTop, ∀ D : RootTwist V₀ ψ h,
      ∃ S : Finset (DualModule Φ), ∀ (L : Subgroup Φ.group)
        (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
        ∀ Z, IsStableSpace (magnusKernel Φ (derived Φ.kernel 1) ⊓ centralizerModulo Φ.kernel D.level) σ Z →
          (∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v) ∨ ∀ z, IsCocycle σ z → z ∈ Z

end MainClauses.AnabelianReciprocity.Tower.Exact

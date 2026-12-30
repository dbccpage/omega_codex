import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Steps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

set_option autoImplicit false

open Filter Fintype NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.S TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

section

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
  {p : ℕ} [Fact p.Prime]

def decomposition {N : ℕ} (X : Tow Φ K N) (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ)
    (x : Fin n → ℂ_[p]) : Subgroup X.G where
  carrier := {γ | ∃ τ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p], ∀ f : X.S,
    τ (Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)) = Φ.val io z x (MumfordTateTateForms.LG.ext Φ (γ.1 f))}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := fun ⟨τ, h⟩ ⟨τ', h'⟩ => ⟨τ * τ', fun f => (congrArg τ (h' f)).trans (h _)⟩
  inv_mem' := fun {γ} ⟨τ, h⟩ => ⟨τ.symm, fun f => τ.symm_apply_eq.2
    ((h (γ.1.symm f)).trans (by rw [RingEquiv.apply_symm_apply])).symm⟩

variable [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
  {c : Cx A Φ K l k δ Ax}

def SmallCentres {π : c.Pt p} (Λ : π.Loc) : Prop :=
  ∀ᶠ j in c.UU, ∃ d : (c.X j).S, d.1 ∈ RegK Φ K ∧ (c.X j).HasIntegralSize (c.Q₀ j ^ 3) d ∧
    ((p : ℝ) ^ c.Q₀ j ^ 3)⁻¹ ≤ ‖π.φ j d‖ ∧ ∀ u β, ∃ f : (c.X j).S, f.1 ∈ RegK Φ K ∧
      (c.X j).HasIntegralSize (c.Q₀ j ^ 3) f ∧ π.φ j d * MvPowerSeries.coeff β (Λ.w j u) = π.φ j f

def ConjugatesAgree (π : c.Pt p) (D : ∀ j, Subgroup (c.X j).G) : Prop :=
  ∀ (ι κ : ExponentialSizeIndexSets c.b) (F : ∀ j, Matrix (κ.ι j) (ι.ι j) (c.X j).S) (t t' : Mat π.o.O κ ι) (C : ℕ),
    (∀ᶠ j in c.UU, card (ι.ι j) ≤ C * card (κ.ι j) ∧ card (κ.ι j) ≤ C * card (ι.ι j) ∧
      (∀ y x, (c.X j).HasIntegralSize (c.Q₀ j ^ 8) (F j y x)) ∧
      ((fun γ : (c.X j).G => (F j).map γ.1) '' (D j : Set (c.X j).G)).ncard ≤ C ∧
      π.Red ((F j).map (π.φ j)) (t j) ∧
      ∃ γ ∈ D j, π.Red ((F j).map fun f => π.φ j (γ.1 f)) (t' j)) →
    SameImages π.w (c.hb (c.Q₀ ^ 4)) t t'

def InOneOrbit [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : Trn s.π s.lam ϱ)
    (D : ∀ j, Subgroup (c.X j).G) : Prop :=
  ∃ C : ℕ, ∀ᶠ j in c.UU,
    ((fun γ σ : (c.X j).G => T.θ none j (γ * σ)) '' (D j : Set (c.X j).G)).ncard ≤ C ∧
    ∀ a, ∃ γ ∈ D j, ∀ σ, T.θ a j σ = T.θ none j (γ * σ)

end

def ExistsCut : Prop :=
  AllF fun {_ n g} Φ K l _ => ∀ [NumberField K] (p k δ E b d : ℕ) [Fact p.Prime]
    (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (i : Fin n)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))),
    0 < k → z ∈ Φ.T → Φ.fld z ≤ K → Φ.Point io K z x → Transcendental ℚ (x i) →
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d → (∀ t, Φ.deRhamFormOfTensor e t z ∈ K) →
    (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p]
      ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
    ∃ m, ∀ A (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax) (s : Bse c p)
      (W : Fin m ↪ Ax), c.E = E → s.b = b → s.i = i → s.π.Over io z x → (∀ u, W u ∉ s.W) →
      s.f = tn (fun t β => Φ.val io z x (MumfordTateTateForms.LG.ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) /
        (∏ i, (β i).factorial : ℕ)) →
      ∃ χ : s.Cut, card χ.J ≤ (2 * k) ^ d * Module.finrank (Φ.Kx io K z x) U ∧ SmallCentres χ.Λ

def NearbyConjugatesAgree : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ K₀ g (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] A l k δ
    (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax) (p : ℕ) [Fact p.Prime]
    (s : Bse c p) (io : ℂ →+* ℂ_[p]) z x (P : Approximation x) (C : ℕ),
    s.π.Over io z x → WindowLaws₂ s.π.w → c.b.U = P.filter →
    (∀ᶠ j in c.UU, c.Q₀ j ^ a ≤ P.scale j ∧ P.scale j ^ (P.exponent + a) ≤ s.π.r j ∧
      s.π.r j ≤ c.Q₀ j ^ C) →
    ConjugatesAgree s.π fun j => decomposition (c.X j) io z (P.point j)

def ReadingsAgree : Prop :=
  All fun {_ _ _ _ _ _ _ l _ _ _ _ _} c => ∀ [Fact l.Prime] (p : ℕ) [Fact p.Prime] (s : Bse c p)
    (χ : s.Cut) (D : ∀ j, Subgroup (c.X j).G) (ϱ : ℕ) (T : Trn s.π s.lam ϱ),
    (∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ s.π.r j) → SmallCentres χ.Λ → ConjugatesAgree s.π D →
    InOneOrbit T D → T.One χ.Λ

def RankLE : Prop :=
  ForAllBases fun {_ _ g _ _ _ _ l k δ _ _ _ c _ _} s => ∀ [Fact l.Prime] (χ : s.Cut)
    (D : ∀ j, Subgroup (c.X j).G) (ϱ : ℕ) (e : TensorCoordinates₂ g δ ℤ) (q : TensorCoordinates₂ g δ ℤ_[l] →ₗ[ℤ_[l]] Fin ϱ → ℤ_[l]),
    s.Pure → s.lam = (fun j => tn fun t => (e t : c.Zn j)) →
    0 < k * s.h.s2 → 4 * s.η ^ 2 ≤ k * s.h.s2 →
    (∀ T : Trn s.π s.lam ϱ, InOneOrbit T D → T.One χ.Λ) →
    (∀ᶠ j in c.UU, ∃ a : ℕ, l ^ (4 * a) ≤ c.μ' j ∧ ∀ v : Fin ϱ → ℤ_[l],
      (l : ℤ_[l]) ^ a • v ∈ Submodule.span ℤ_[l] ((fun γ : Mx g ℤ_[l] => q (Raw.act γ e)) ''
        {γ | ∃ σ ∈ D j, (c.X j).r σ = γ.map (PadicInt.toZModPow (c.ν j))})) →
    ϱ ≤ 128 * card χ.J

end MainClauses.AnabelianReciprocity.ProP.Bound

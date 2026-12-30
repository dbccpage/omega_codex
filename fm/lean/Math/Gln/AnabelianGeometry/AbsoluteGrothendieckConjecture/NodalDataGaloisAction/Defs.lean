import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.ExistenceStatement

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure Cu (J : Type) where
  M : Type
  [i1 : Field M]
  [i2 : Algebra (RatFunc (Qb p)) M]
  [i3 : FiniteDimensional (RatFunc (Qb p)) M]
  [i4 : Algebra (Qb p) M]
  [i5 : IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  b : J → Place (Qb p) M
attribute [instance] Cu.i1 Cu.i2 Cu.i3 Cu.i4 Cu.i5

abbrev Fam {k n : ℕ} (S : NodalGraphShape k n) : Type 1 := ∀ v : Fin (S.r + 1), Cu p (S.Fa v)

variable {p} {k k' k'' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n} {S'' : NodalGraphShape k'' n}
structure Mor (X : Fam p S) (X' : Fam p S') where
  σ : Fin (S.r + 1) ≃ Fin (S'.r + 1)
  τ : GraphFlag k n ≃ GraphFlag k' n
  hvx : ∀ b : GraphFlag k n, S'.vx (τ b) = σ (S.vx b)
  hfl : ∀ b : GraphFlag k n, τ (flip b) = flip (τ b)
  ψ : ∀ (v : Fin (S.r + 1)) (w : Fin (S'.r + 1)), σ v = w → (X v).M ≃+* (X' w).M
def Mor.refl (X : Fam p S) : Mor X X where
  σ := Equiv.refl _
  τ := Equiv.refl _
  hvx _ := rfl
  hfl _ := rfl
  ψ v w h := by cases h; exact RingEquiv.refl _
def Mor.trans {X : Fam p S} {X' : Fam p S'} {X'' : Fam p S''} (μ : Mor X X') (μ' : Mor X' X'') : Mor X X'' where
  σ := μ.σ.trans μ'.σ
  τ := μ.τ.trans μ'.τ
  hvx b := (μ'.hvx (μ.τ b)).trans (congrArg μ'.σ (μ.hvx b))
  hfl b := (congrArg μ'.τ (μ.hfl b)).trans (μ'.hfl (μ.τ b))
  ψ v w h := (μ.ψ v (μ.σ v) rfl).trans (μ'.ψ (μ.σ v) w h)

variable (p) in
structure GaloisNodalDatum (Γ : Subgroup (padicAbsGaloisGroup p)) {k n : ℕ} (S : NodalGraphShape k n) where
  X : Fam p S
  act : Γ → Mor X X
  h : Fin (S.r + 1) → ℤ_[p]ˣ
  s : ∀ v : Fin (S.r + 1), S.Fa v → (X v).M
  θ : Fin k → Γ → ℤ_[p]

variable {Γ : Subgroup (padicAbsGaloisGroup p)}
def GaloisNodalDatum.core (δ : GaloisNodalDatum p Γ S) : Set Γ := {γ : Γ | (δ.act γ).τ = Equiv.refl _}
def IsKummerCocycleOn (B : Set Γ) (ε : ℕ → Qb p) (u : Qb p) (κ : Γ → ℤ_[p]) : Prop := ∃ ρ : ℕ → Qb p, ρ 0 = u ∧
  (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) ∧
  ∀ γ ∈ B, ∀ m : ℕ, (γ : padicAbsGaloisGroup p) (ρ m) = ε m ^ (PadicInt.toZModPow m (κ γ)).val * ρ m
def Keeps (ε : ℕ → Qb p) (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S') (s : Γ) (μ : Mor δ.X δ'.X) : Prop :=
  (∀ j : Fin n, μ.τ (Sum.inr j) = Sum.inr j) ∧ ∃ (u : GraphFlag k n → Qb p) (κ : GraphFlag k n → Γ → ℤ_[p]),
    (∀ (v : Fin (S.r + 1)) (w : Fin (S'.r + 1)) (hw : μ.σ v = w), ProPCurveIsomorphisms.Semi p s (μ.ψ v w hw) ∧ δ'.h w = δ.h v ∧
      ∀ (b : S.Fa v) (b' : S'.Fa w), b'.1 = μ.τ b.1 →
        (∀ z : (δ.X v).M, z ∈ ((δ.X v).b b).1 ↔ μ.ψ v w hw z ∈ ((δ'.X w).b b').1) ∧
        ((∃ a : Fin k × Bool, b.1 = Sum.inl a) → IsKummerCocycleOn δ'.core ε (u b.1) (κ b.1) ∧ ((δ'.X w).b b').1.valuation
          (μ.ψ v w hw (δ.s v b) / δ'.s w b' - algebraMap (Qb p) (δ'.X w).M (u b.1)) < 1)) ∧
    ∀ (e : Fin k) (e' : Fin k') (d : Bool), μ.τ (Sum.inl (e, true)) = Sum.inl (e', d) → ∃ m : ℤ_[p], ∀ γ ∈ δ.core,
      δ'.θ e' (s * γ * s⁻¹) + δ.h (S.vt e) * κ (Sum.inl (e, true)) (s * γ * s⁻¹) +
        δ.h (S.vo e) * κ (Sum.inl (e, false)) (s * γ * s⁻¹) - chG p s * δ.θ e γ = (chG p γ - 1) * m
def GaloisNodalDatum.Par (δ : GaloisNodalDatum p Γ S) (v : Fin (S.r + 1)) (c : S.Fa v) (z : (δ.X v).M) : Prop :=
  IsUnif ((δ.X v).b c) z ∧ ∀ γ ∈ δ.core, ∀ hv : (δ.act γ).σ v = v, (δ.act γ).ψ v v hv z = z
def GaloisNodalDatum.IsTwistedLogPoint (ε : ℕ → Qb p) (δ : GaloisNodalDatum p Γ S) : Prop :=
  (∀ v : Fin (S.r + 1), FunctionFieldAdelesRiemannRoch.gen (Qb p) (δ.X v).M = S.gv v ∧ Function.Injective (δ.X v).b ∧
    ∀ z : (δ.X v).M, IsOpen {γ : Γ | ∃ hv : (δ.act γ).σ v = v, (δ.act γ).ψ v v hv z = z}) ∧
  (∀ s t : Γ, δ.act (s * t) = (δ.act t).trans (δ.act s)) ∧ IsOpen δ.core ∧
  (∀ e : Fin k, δ.Par _ (S.ft e) (δ.s _ (S.ft e)) ∧ δ.Par _ (S.fo e) (δ.s _ (S.fo e)) ∧
    ContinuousOn (δ.θ e) δ.core ∧ ∀ γ ∈ δ.core, ∀ η ∈ δ.core, δ.θ e (γ * η) = δ.θ e γ + chG p γ * δ.θ e η) ∧
  ∀ s : Γ, Keeps ε δ δ s (δ.act s)
def IsMor (ε : ℕ → Qb p) (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S') (μ : Mor δ.X δ'.X) : Prop :=
  Keeps ε δ δ' 1 μ ∧ ∀ s : Γ, (δ.act s).trans μ = μ.trans (δ'.act s)

variable {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ}
def RealizesGaloisNodalDatum (A : Grd π.ker S) (C : Cvs A.gr) (ε : ℕ → Qb p) (δ : GaloisNodalDatum p Γ S)
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M) : Prop :=
  HasCurveVertexStabilisers C ε δ.h ∧
  (∀ v : Fin (S.r + 1), ProPCurveIsomorphisms.Semi p 1 (ψ v) ∧
    ∀ (c : S.Fa v) (z : (C v).M), z ∈ ((C v).b c).1 ↔ ψ v z ∈ ((δ.X v).b c).1) ∧
  (∀ (e : E) (v w : Fin (S.r + 1)) (B : (C v).M ≃+* (C w).M), CarriesVertexGroupInducing C e v w B →
    ∃ hw : (δ.act (π e)).σ v = w, ∀ z : (C v).M, ψ w (B z) = (δ.act (π e)).ψ v w hw (ψ v z)) ∧
  ∀ e : Fin k, IsThicknessCharacter C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e))) ((ψ _).symm (δ.s _ (S.fo e)))
    fun γ : E => δ.θ e (π γ)
def Mor.di {A : Grd π.ker S} {A' : Grd π'.ker S'} (C : Cvs A.gr) (C' : Cvs A'.gr) {X : Fam p S} {X' : Fam p S'}
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (X v).M) (ψ' : ∀ v : Fin (S'.r + 1), (C' v).M ≃+* (X' v).M)
    (μ : Mor X X') : GraphFieldBijection C C' where
  I := ⟨μ.σ, μ.τ, μ.hvx, μ.hfl⟩
  ψ v := ((ψ v).trans (μ.ψ v (μ.σ v) rfl)).trans (ψ' (μ.σ v)).symm

end
end AbsoluteGrothendieck.MarkedExtensionEquivalence

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Main

noncomputable section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
variable {p : ℕ} [Fact p.Prime]
structure RamifiedPretower {X : Base p} (A : Arith X) extends Pre0 A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : GaloisSemidirectProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : GaloisSemidirectProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1

variable {X : Base p} (A : Arith X) in
def Pts1 : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), Spn A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gV X V ∧ ∀ (T : RamifiedPretower A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsSplitFormOfHom V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j
variable (p)
def LogFormBasisStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : RamifiedPretower A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      (∀ z : T.M V, (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) → z ∈ Submodule.span (Qb p) (Set.range g)) ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      ∀ l : X.F → ℤ_[p], IsHom p V l → ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν)
def DifferentialOfCharacter : Prop := ∀ (X : Base p) (A : Arith X) (T : RamifiedPretower A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ SplitWeightOneHoms A V, (∃! g, T.IsSplitFormOfHom V w g) ∧ ∀ g, T.IsSplitFormOfHom V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ SplitWeightOneHoms A V' ∧ T.IsSplitFormOfHom V' w g) ∧
      (∀ w' ∈ SplitWeightOneHoms A V, ∀ g', T.IsSplitFormOfHom V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SplitWeightOneHoms A V ∧
        T.IsSplitFormOfHom V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', SemidirectProduct.inl v' = (e : GaloisSemidirectProduct A) * SemidirectProduct.inl v * (e : GaloisSemidirectProduct A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : GaloisSemidirectProduct A).right * (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ SplitWeightOneHoms A V' ∧ T.IsSplitFormOfHom V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N

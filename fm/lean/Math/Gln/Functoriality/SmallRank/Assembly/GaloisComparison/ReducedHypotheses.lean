import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FlagStatement
import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.AdjointStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergStatement

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World AlgebraicGeometry IsLocalRing

namespace GaloisComparison

def Kummer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∉ P → ∃ κ : G → ℚ_[l], ContinuousOn κ (loc k P) ∧ (∀ g, ‖κ g‖ ≤ 1) ∧
      (∀ g ∈ loc k P, ∀ h ∈ loc k P, κ (g * h) =
        κ g + ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) * κ h) ∧
      ∃ σ ∈ Ine P ⊓ Gal k, κ σ ≠ 0

variable {m : ℕ} (W : World m)

def TrivialResidualLiftGeometry : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → loc k P ≤ Gal (cyc l) → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    (∀ g ∈ loc k P, red ρ g = 1) → (∀ g ∈ loc k P, red ρ' g = 1) →
    Flag (loc k P) ρ 1 → Flag (loc k P) ρ' 1 →
    ∃ (E : IntermediateField ℚ_[l] (Ql l)) (T : Type) (_ : CommRing T) (_ : Algebra E T)
      (x₁ x₂ : T →ₐ[E] E),
      (∀ E' : IntermediateField E (Ql l), FiniteDimensional E E' →
        ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
          (j : O →+* Ql l) (ε : loc k P →* Oˣ) (Z : Scheme.{0})
          (_ : AlgebraicGeometry.IsNoetherian Z) (_ : JacobsonSpace Z) (S : Type) (_ : CommRing S)
          (π : S →+* E' ⊗[E] T) (f : Z → PrimeSpectrum S) (z₁ z₂ : Z),
          Function.Injective j ∧ (∀ s, j (ε s) = eps l s) ∧
          LiftingRingComputation.CompleteDvrTrivialResidualCharacter (l : O) ε ∧ LiftingRingComputation.Moduli m (l : O) ε Z ∧
          (∀ x : Z, IsClosed ({x} : Set Z) →
            ∃ (E'' : Type) (_ : Field E'') (_ : TopologicalSpace E'') (_ : IsTopologicalRing E'')
              (_ : Algebra O E'') (_ : Algebra E''
                (AdicCompletion (maximalIdeal (Z.presheaf.stalk x)) (Z.presheaf.stalk x))),
              LiftingRingComputation.Tate ((Units.map (algebraMap O E'' : O →* E'')).comp ε) ∧
              LiftingRingComputation.ProRep m ((Units.map (algebraMap O E'' : O →* E'')).comp ε)
                (AdicCompletion (maximalIdeal (Z.presheaf.stalk x)) (Z.presheaf.stalk x))) ∧
          Continuous f ∧ Function.Surjective π ∧
          (∀ x : Z, IsClosed ({x} : Set Z) → RingHom.ker π ≤ (f x).asIdeal) ∧
          (f z₁).asIdeal =
            (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E E') x₁)).comap π ∧
          (f z₂).asIdeal =
            (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E E') x₂)).comap π) ∧
      ((∃ 𝔭 ∈ minimalPrimes (Ql l ⊗[E] T),
        𝔭 ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E (Ql l)) x₁) ∧
        𝔭 ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E (Ql l)) x₂)) → W.sim l k P ρ ρ')

noncomputable def qq (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))

def SteinbergDeformationData : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ R : Rep m (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → W.sp l k P ρ → W.simB l k P R ρ →
    ∃ (𝒲 : Subgroup G) (deg : 𝒲 →* Multiplicative ℤ) (φ τ : 𝒲)
      (E : IntermediateField ℚ_[l] (Ql l)) (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
      (_ : Algebra E A) (ρ₀ : 𝒲 →* Matrix (Fin m) (Fin m) A) (x : A →ₐ[E] E) (x' : A →ₐ[E] Ql l)
      (ψ : A →ₐ[E] ResidualImage.FamRing E m) (u : (ResidualImage.FamRing E m)ˣ) (X X' : GL (Fin m) (Ql l))
      (𝔭 : Ideal A),
      𝒲 ≤ loc k P ∧ IsFrob k P φ ∧ (deg φ).toAdd = 1 ∧
      (∀ σ ∈ Ine P ⊓ Gal k, ∃ h : σ ∈ 𝒲, deg ⟨σ, h⟩ = 1) ∧
      (∀ w, ((ρ₀ w).map x).map (algebraMap E (Ql l)) = (X * gen ρ w * X⁻¹).val) ∧
      (∀ w, (ρ₀ w).map x' = (X' * gen R w * X'⁻¹).val) ∧
      ResidualImage.IsSteinbergPair (qq k P) ((ρ₀ φ).map x) ((ρ₀ τ).map x) ∧
      ResidualImage.HasSteinbergSemisimplification (qq k P) deg (fun w => (ρ₀ w).map x) ∧
      ((∀ f : Matrix (Fin m) (Fin m) E, f * (ρ₀ τ).map x = (ρ₀ τ).map x * f →
          f * (ρ₀ φ).map x = (qq k P : E) • ((ρ₀ φ).map x * f) → f = 0) →
        Nonempty (AdicCompletion (RingHom.ker x) A ≃ₐ[E] MvPowerSeries (Fin (m ^ 2)) E)) ∧
      (u : ResidualImage.FamRing E m) = 1 + MvPowerSeries.X none ∧
      (∀ a, MvPowerSeries.constantCoeff (ψ a) = x a) ∧
      (∀ w, (ρ₀ w).map ψ * ResidualImage.genericMatrixNearOne E m =
        ((u ^ (deg w).toAdd : (ResidualImage.FamRing E m)ˣ) : ResidualImage.FamRing E m) •
          (ResidualImage.genericMatrixNearOne E m * ((ρ₀ w).map x).map MvPowerSeries.C)) ∧
      𝔭 ∈ minimalPrimes A ∧ 𝔭 ≤ RingHom.ker x ∧ 𝔭 ≤ RingHom.ker x'

structure Local' (Q : ℕ → ℕ) : Prop where
  stable_potentiallyDiagonalisable : Stable W.pd
  stable_cris : Stable W.cris
  stable_eta : Stable W.eta
  stable_special₂ : Stable W.sp
  fontaineLaffaille_potDiagonalisable : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    UnramAt P (W.fld π) → W.unr π P → W.wt π + 2 ≤ l → W.pd l (W.fld π) P (W.r π l ι)
  ord_lift : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → loc k P ≤ Gal (cyc l) → ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, red ρ g = 1) ∧ W.pd l k P ρ ∧ W.cris l k P ρ ∧ W.eta l k P ρ
  simB_eq : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', (l : Zb) ∈ P → W.simB l k P ρ ρ' →
    (W.pd l k P ρ' → W.pd l k P ρ) ∧ (W.cris l k P ρ' → W.cris l k P ρ) ∧
      (W.eta l k P ρ' → W.eta l k P ρ)
  typeAt_of_connects : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' q t θ, P.IsMaximal → (l : Zb) ∉ P →
    t.Prime → orderOf (q : ZMod t) = m → Tame P t θ → Dec P ≤ Gal k → W.simB l k P ρ ρ' →
    TypeAt k P ρ' q θ → TypeAt k P ρ q θ
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  prop73 : ∀ (q : ℕ) [Fact q.Prime] (t : ℕ) (k : Fld) (P : Ideal Zb) ρ ρ' θ, t.Prime → t ≡ 1 [MOD m] →
    Q t < q → orderOf (q : ZMod t) = m → P.IsMaximal → (q : Zb) ∈ P → FiniteDimensional ℚ k →
    Dec P ≤ Gal k → Tame P t θ → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.pct q k P ρ q θ → W.pct q k P ρ' q θ → W.sim q k P ρ ρ'
  sim_unr : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ', k ≤ k' → FiniteDimensional ℚ k' →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → Unram k' P (gen ρ) → Unram k' P (gen ρ') → W.sim l k P ρ ρ'
  connects_of_fontaineLaffaille : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∈ P → UnramAt P k → m + 1 ≤ l → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.cris l k P ρ → W.cris l k P ρ' → W.eta l k P ρ →
    W.eta l k P ρ' → W.sim l k P ρ ρ'
  sim_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ' ρ'', k ≤ k' →
    FiniteDimensional ℚ k' → Iso (loc k' P) ρ' ρ'' → W.sim l k P ρ ρ' → W.sim l k' P ρ ρ''
  ss : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (V : Submodule (Ql l) (Fin m → Ql l)),
    (∀ g ∈ Gal (W.fld π), ∀ v ∈ V, (gen (W.r π l ι) g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Ql l) (Fin m → Ql l),
      (∀ g ∈ Gal (W.fld π), ∀ v ∈ V', (gen (W.r π l ι) g).val *ᵥ v ∈ V') ∧ IsCompl V V'
  special_regular : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → W.sp l k P ρ → ∃ σ ∈ Ine P ⊓ Gal k,
      IsNilpotent ((gen ρ σ).val - 1) ∧ ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0
  sp_of : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ →
    (∀ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1)) →
    (∃ σ ∈ Ine P ⊓ Gal k, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0) → W.sp l k P ρ
  pure : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (P : Ideal Zb) φ,
    P.IsMaximal → (l : Zb) ∉ P → IsFrob (F ⊔ E₀) P φ →
    ∃ (N : Matrix (Fin m) (Fin m) (Ql l)) (t : G → Ql l) (w : ℝ), IsNilpotent N ∧
      (∀ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), ∃ (g : Matrix (Fin m) (Fin m) (Ql l)) (n : ℕ), 0 < n ∧ g ^ n = 1 ∧
        Commute g N ∧ (gen (W.r π l ι) σ).val = g * IsNilpotent.exp (t σ • N)) ∧
      (∃ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), t σ ≠ 0) ∧
      N * (gen (W.r π l ι) φ⁻¹).val = (qq (F ⊔ E₀) P : Ql l) • ((gen (W.r π l ι) φ⁻¹).val * N) ∧
      ResidualImage.IsPure (qq (F ⊔ E₀) P) (Matrix.toLin' ((gen (W.r π l ι) φ⁻¹).val.map ι))
        (Matrix.toLin' (N.map ι)) w
  steinbergDeformation : SteinbergDeformationData W
  sim_down : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ', k ≤ k' →
    FiniteDimensional ℚ k' → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.sim l k' P ρ ρ' → W.sim l k P ρ ρ'
  geom72 : TrivialResidualLiftGeometry W

def RestrictedResidualImageLarge (J : ℕ) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), D.Ok m → F ≤ D.F → F ≤ K → K ≤ Kt → FiniteDimensional ℚ Kt →
    GalOver F Kt → (∀ i, J < D.t i ∧ F.relfinrank Kt < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, W.InSteinbergTypeClass D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      ∃ (f : ℕ) (N₀ H : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
        (N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
          N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1) ∧
        (H : Set (GL (Fin m) (kl l))) =
          red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G) ∧
        N₀.map (MulAut.conj X).toMonoidHom ≤ H ∧
        ¬ l ∣ (N₀.map (MulAut.conj X).toMonoidHom).relIndex H

def ResidualImageLarge (J : ℕ) : Prop :=
  ∀ D : Data, D.Ok m → (∀ i, J < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, W.InSteinbergTypeClass D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      ∃ (f : ℕ) (N₀ N Γ : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
        (N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
          N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1) ∧
        N = N₀.map (MulAut.conj X).toMonoidHom ∧
        (Γ : Set (GL (Fin m) (kl l))) = red (W.r π l ι) '' Gal (D.F ⊔ D.E₀) ∧
        N ≤ Γ ∧ ¬ l ∣ N.relIndex Γ ∧ ⁅N, N⁆ = N ∧ IsSimpleGroup (N ⧸ Subgroup.center N) ∧
        ∃ i, D.t i ∣ Nat.card (N ⧸ Subgroup.center N)

def ResidualImageStructure (J : ℕ) : Prop :=
  ∀ D : Data, D.Ok m → (∀ i, J < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, W.InSteinbergTypeClass D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      ∃ (f : ℕ) (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l))
        (N₀ Γ Γ₁ Γ₀ : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
        ((∀ g, (F' g).val = g.val.map (· ^ l ^ f)) ∨
          ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) ∧
        N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker ∧
        (Γ : Set (GL (Fin m) (kl l))) = red (W.r π l ι) '' Gal (D.F ⊔ D.E₀) ∧
        Γ₁ = Γ.map (MulAut.conj X).toMonoidHom ∧
        Γ₀ ≤ Γ₁ ∧ (∀ g ∈ Γ₁, ∀ h ∈ Γ₀, g * h * g⁻¹ ∈ Γ₀) ∧ N₀ ≤ Γ₀ ⊔ Subgroup.center _ ∧
        Γ₀ ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ ∧ ⁅N₀, N₀⁆ = N₀ ∧
        ⁅F'.eqLocus (MonoidHom.id _), F'.eqLocus (MonoidHom.id _)⁆ = N₀ ∧
        IsSimpleGroup (N₀ ⧸ Subgroup.center N₀) ∧ ∃ i, D.t i ∣ Nat.card (N₀ ⧸ Subgroup.center N₀)

structure GaloisComparisonHypotheses (J : ℕ) (Q : ℕ → ℕ) : Prop where
  ind : IndLift m
  compat : W.GaloisRepCompatibility
  loc : Local' W Q
  printed : W.AutomorphyTheorems
  p92 : ResidualImageStructure W J
  p63 : W.UnitaryHeckeAlgebraExists
  lift : W.AutomorphyLiftingAllPrimes ∨ ∃ pcr, W.Odd pcr

structure NumberTheoryFacts : Prop where
  cheb : Chebotarev
  a21 : ExtensionWithPrescribedCompletions
  pt : PoitouTate
  chebDen : ChebDen
  classCheb : ClassCheb
  hermite : Hermite
  kummer : Kummer
  brauer : SymmetricPowerDeduction.Brauer

def AdequacyOfLargeImage : Prop := ∀ (m : ℕ) (W : World m) (J : ℕ), 3 ≤ m → RestrictedResidualImageLarge W J → W.ResidualImageAdequate J

def LargeImageRestriction : Prop := ∀ (m : ℕ) (W : World m) (J : ℕ), W.GaloisRepCompatibility → ResidualImageLarge W J → RestrictedResidualImageLarge W J

def BigImageOfResidualStructure : Prop := ∀ (m : ℕ) (W : World m) (J : ℕ), 3 ≤ m → W.GaloisRepCompatibility → ResidualImageStructure W J →
  ResidualImageLarge W J

def LinkLocal : Prop := ∀ (m : ℕ) (W : World m) (Q : ℕ → ℕ), 1 ≤ m → Kummer → W.GaloisRepCompatibility →
  W.AutomorphyTheorems → Local' W Q → W.Local Q

def Final : Prop := ∀ W : SymmetricPowerDeduction.AutomorphicData, NumberTheoryFacts → SymmetricPowerDeduction.LocalFacts W → SymmetricPowerDeduction.AutFacts W → SymmetricPowerDeduction.GalFacts W →
  Serre W → SymmetricPowerDeduction.ConverseTheoremPrimeRank W → SymmetricPowerDeduction.TwistFamilyLocalParameters W → SymmetricPowerDeduction.PartialRankinSelbergProperty W →
  (∀ m : ℕ, m.Prime → m ≠ 2 → ∃ (W9 : World m) (J : ℕ) (Q : ℕ → ℕ),
    Nonempty (SelfDualFormsDictionary W9 W) ∧ GaloisComparisonHypotheses W9 J Q) →
  SymmetricPowerDeduction.Hyp W ∧ SymmetricPowerDeduction.C1 W ∧ SymmetricPowerDeduction.WeakTensorProductTransfer W ∧ SymmetricPowerDeduction.C2 W ∧ SymmetricPowerDeduction.TemperedAECriterion W ∧ SymmetricPowerDeduction.ArchimedeanTemperedOfTemperedAE W ∧ SymmetricPowerDeduction.RamanujanRankLeFive₂ W ∧ SymmetricPowerDeduction.SymmetricPowerIsobaricLift W ∧
    SymmetricPowerDeduction.RamanujanSelbergRankTwo W

end GaloisComparison

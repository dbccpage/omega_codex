import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedStatement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime]
def IsLatticeInAttachedGaloisRep (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) : Prop :=
  IsRep (Gal π.k) ρ ∧ IsSemisimpleOn₂ (Gal π.k) (gen ρ) ∧
    ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen ρ g).val) = π.normalizedTwistParameter P hP
def LocalGlobalCompatibilityAtL : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a ρ,
  0 < n → IsCMField π.k → π.π.Wt a → IsConjugateDualPair π F χ → IsShinRegular a → IsLatticeInAttachedGaloisRep π l ι ρ →
  ∀ P hP, (l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP)
def LocalGlobalCorollaryAtL : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a ρ,
  0 < n → IsTotallyReal π.k → π.π.Wt a → IsConjugateDualPair π F χ → IsShinRegular a → IsLatticeInAttachedGaloisRep π l ι ρ →
  ∀ P hP, (l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP)
def LocalGlobalCompatibilityAtLCuspidal : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a ρ,
  0 < n → π.π.Wt a → IsConjugateDualPair π F χ → IsShinRegular a → IsLatticeInAttachedGaloisRep π l ι ρ →
  ∀ P hP, (l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP)
def AttachedGaloisRepExistence : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι,
  0 < n → π.π.IsRegularAlgebraic → IsConjugateDualPair π F χ → ∃ ρ, IsLatticeInAttachedGaloisRep π l ι ρ
def IsPolarizedPair₃ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop :=
  IsConjugateDualPair π F χ ∧ (IsCMField π.k → ∀ v, χ.re v (-1) = (-1) ^ n)
def PolarizedGaloisRepExistenceGeneral : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι,
  0 < n → π.π.IsRegularAlgebraic → IsPolarizedPair₃ π F χ → ∃ (ρ : Rep n (Ol l)) (ν : G → Ql l) (w : ℤ), IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    (IsTotallyOddPolarized π.k (gen ρ) fun g => eps l g ^ (1 - (n : ℤ)) * ν g) ∧
    (∀ P hP, (l : Zb) ∉ P → ∀ a ∈ π.normalizedTwistParameter P hP, a.2 = -(w : ℝ) / 2) ∧
    ∀ a j c, π.π.Wt a → IsCx c → htOf ι a (j.comp (c : Qb →+* Qb)) = (htOf ι a j).map (w - ·)
section
variable {A : Type} [Field A]
def IsStableSubmodule₃ (H : Subgroup G) (r : Rep n A) (V : Submodule A (Fin n → A)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ V, (r g).val *ᵥ v ∈ V
def IsSemisimplificationOn (H : Subgroup G) (r s : Rep n A) : Prop := ∃ (X : GL (Fin n) A) (b : Fin n → ℕ),
  (∀ g ∈ H, (X * r g * X⁻¹).val.BlockTriangular b ∧
    ∀ i j, (s g).val i j = if b i = b j then (X * r g * X⁻¹).val i j else 0) ∧
  ∀ V, IsStableSubmodule₃ H s V → ∃ V', IsStableSubmodule₃ H s V' ∧ IsCompl V V'
def MaxIrr (H : Subgroup G) (r : Rep n A) (d : ℕ) : Prop := IsGreatest
  {e | ∃ V, Minimal (fun V => V ≠ ⊥ ∧ IsStableSubmodule₃ H r V) V ∧ Module.finrank A V = e} d
end
def Syl (l : ℕ) (k : Fld) : Subgroup G := (⨆ Q ∈ {Q : Subgroup G | Maximal (fun Q : Subgroup G => Q ≤ Gal k ∧
  IsClosed (Q : Set G) ∧ ∀ g ∈ Q, Tendsto (fun m => g ^ l ^ m) atTop (nhds 1)) Q}, Q).topologicalClosure
def IsPolarizedAutomorphicPair (F : Fld) (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (μ : G → Ql l) : Prop :=
  ∃ (_ : NumberField F) (χ : Hecke F) (ν : G → Ql l), π.π.IsRegularAlgebraic ∧ IsPolarizedPair₃ π F χ ∧ IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    ∀ g ∈ Gal F, μ g = eps l g ^ (1 - (n : ℤ)) * ν g
def PDg (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsDiagonalizableLift phD k' P ρ
def RegAt (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop := ∃ h, PadicHodge.deRhamWithHodgeTateWeights n l k P ρ h ∧ Regular n P h
def PotDiagonalizableLevelPotPrimeToL (π : FC n) (ρ : Rep n (Ol l)) : Prop :=
  π.LevelPotentiallyPrimeTo l ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PDg π.k P ρ
def AutBarP (F k : Fld) (ι : Ql l ≃+* ℂ) (rb : Rep n (kl l)) (μb : G → kl l) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)) (μ' : G → Ql l) (s : Rep n (kl l)), π.k = k ∧ IsPolarizedAutomorphicPair F π ι ρ μ' ∧
    (π.IsIotaOrdinary l ι ∨ PotDiagonalizableLevelPotPrimeToL π ρ) ∧ IsSemisimplificationOn (Gal k) (red ρ) s ∧ Iso (Gal k) rb s ∧ IsResidualCharacter F μ' μb
def PolarizedAutomorphyLiftingGeneral : Prop := ∀ (n d : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) rb μ μb,
  0 < n → Plus F k → IsCMField k → l ≠ 2 → IsRep (Gal k) R → IsChr (Gal F) μ → IsPolarizedPair k (gen R) μ →
  UnrAE k (gen R) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RegAt k P R) → Irr (Gal k) (gen R) →
  IsSemisimplificationOn (Gal k) (red R) rb → MaxIrr (Syl l k) rb d →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PDg k P R) →
  Irr (Gal k ⊓ Gal (cyc l)) rb → 2 * (d + 1) ≤ l → NoZeta l k → IsResidualCharacter F μ μb → AutBarP F k ι rb μb →
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ IsPolarizedAutomorphicPair F π ι ρ μ ∧ PotDiagonalizableLevelPotPrimeToL π ρ ∧ Iso (Gal k) (gen R) (gen ρ)
def IsAlgebraicGaloisCharacter (F : Fld) (μ : G → Ql l) : Prop := ∃ M : Rep 1 (Ol l), IsRep (Gal F) M ∧ IsAlgebraicGaloisRep F M ∧
  ∀ g ∈ Gal F, μ g = (gen M g).val 0 0
def ChangeOfWeightLevelGeneral : Prop := ∀ (n : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (rb : Rep n (kl l)) (μ : G → Ql l) μb
  (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep n (Ol l)), 0 < n → Plus F k → IsCMField k →
  2 * (n + 1) < l → NoZeta l k → (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F k) →
  (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) → IsAlgebraicGaloisCharacter F μ → IsResidualCharacter F μ μb →
  IsHom (Gal k) rb → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, rb g = 1) → IsPolarizedPair k rb μb →
  (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) →
    Unram k P rb ∧ ∀ g ∈ Ine P ⊓ Gal F, μb g = 1) →
  AutBarP F k ι rb μb → Irr (Gal k ⊓ Gal (cyc l)) rb →
  (∀ P ∈ T, IsRep (loc k P) (ρ P) ∧ (∀ g ∈ loc k P, red (ρ P) g = rb g) ∧
    ((l : Zb) ∈ P → PDg k P (ρ P) ∧ RegAt k P (ρ P))) →
  ∃ (π : FC n) (ρ' : Rep n (Ol l)) (s : Rep n (kl l)), π.k = k ∧ IsSemisimplificationOn (Gal k) (red ρ') s ∧ Iso (Gal k) s rb ∧
    IsPolarizedAutomorphicPair F π ι ρ' μ ∧ π.LevelPotentiallyPrimeTo l ∧ (∀ P hP, (∀ P' ∈ T, ¬ Same F P' P) → (π.loc P hP).Sph) ∧
    ∀ P ∈ T, LocalLiftingRing.simB phD n l k P (ρ P) ρ'
def SemisimpleReductionIrreducibility : Prop := ∀ (n : ℕ) (k : Fld) [NumberField k] (M : Type) [Field M] [NumberField M] (E : Emb M)
  (R : Sys k M n), R.IsWeaklyCompatibleSystem E → R.Reg → ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] lam,
    (l : 𝓞 M) ∈ lam.asIdeal → l ∈ 𝓛 → ∀ (m : ℕ) (s : Rep m (Ol l)), IsSub (Gal k) s (R.r l lam) →
      Irr (Gal k) (gen s) → ∃ sb, IsSemisimplificationOn (Gal k) (red s) sb ∧ Irr (Gal k ⊓ Gal (cyc l)) sb
def Hecke.Unr {K : Type} [Field K] [NumberField K] (χ : Hecke K) (v : AdelicSymplecticBasics.Pl K) : Prop :=
  ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖(u : AdelicSymplecticBasics.Fv K v)‖ = 1 → χ.loc v u = 1
def TotallyRealPotentialAutomorphy : Prop := ∀ (n : ℕ) (F : Fld) [NumberField F] (M : Type) [Field M] [NumberField M] (E : Emb M)
  (R : Sys F M n) (μ : Sys F M 1), 0 < n → IsTotallyReal F → R.IsWeaklyCompatibleSystem E → μ.IsWeaklyCompatibleSystem E → μ.S = R.S → (∃ w, ∀ τ, μ.H τ = {w}) →
  (∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → IsTotallyOddPolarized F (gen (R.r l lam)) fun g => (gen (μ.r l lam) g).val 0 0) →
  R.Reg → R.Irr → ∃ (π : FC n) (χ : Hecke π.k) (i : M →+* ℂ), GalOver F π.k ∧ IsTotallyReal π.k ∧ π.π.IsRegularAlgebraic ∧
    IsPolarizedPair₃ π π.k χ ∧ ∀ P hP, (ptk F P hP).v ∉ R.S → ((π.loc P hP).Sph ∧ polyOf (SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter P hP)) =
      polyOf (((R.Q (ptk F P hP).v).map i).roots.map (· ^ relativeResidueDegree₂ F π.k P))) ∧ χ.Unr (π.pt P hP).v ∧
      {(χ.loc (π.pt P hP).v (SymplecticTransfer.unif _) : ℂ) * (SymplecticTransfer.qv (π.pt P hP).v : ℂ) ^ (n - 1)} =
        ((μ.Q (ptk F P hP).v).map i).roots.map (· ^ relativeResidueDegree₂ F π.k P)
def CjD (k : Fld) (r : Rep n (Ql l)) (μ : G → Ql l) : Prop := ∀ c, IsCx c → ∃ X : GL (Fin n) (Ql l),
  ∀ g ∈ Gal k, (r (c * g * c)).val * X.val * (r g).valᵀ = μ g • X.val
def UnitaryThorneMinimalAutomorphyLifting : Prop := ∀ (n : ℕ) (k : Fld) (l : ℕ) [Fact l.Prime] ι (R R' ρ : Rep n (Ol l)) (π : FC n),
  2 ≤ n → (Odd n ∨ l ≠ 2) → FiniteDimensional ℚ k → IsCMField k → IsRep (Gal k) R →
  CjD k (gen R) (fun g => eps l g ^ (1 - (n : ℤ))) → IsAdequateSubgroup (red R '' (Gal k ⊓ Gal (cyc l) : Subgroup G)) →
  UnrAE k (gen R) → π.k = k → π.IsRegularAlgebraicConjSelfDualCM → IsGal0 π l ι ρ → IsRep (Gal k) R' → Iso (Gal k) (gen R') (gen ρ) →
  Iso (Gal k) (red R) (red R') → (∀ P : Ideal Zb, P.IsMaximal → LocalLiftingRing.thorneRelation phD n l k P R R') →
  ∃ (π' : FC n) (ρ' : Rep n (Ol l)), π'.k = k ∧ π'.IsRegularAlgebraicConjSelfDualCM ∧ IsLatticeInAttachedGaloisRep π' l ι ρ' ∧ Iso (Gal k) (gen R) (gen ρ')
def IsAutomorphicGaloisLattice (π : FC n) (ι : Ql l ≃+* ℂ) (ν : G → Ql l) (r : Rep n (Ol l)) : Prop :=
  IsRep (Gal π.k) r ∧ IsSemisimpleOn₂ (Gal π.k) (gen r) ∧ CjD π.k (gen r) (fun g => eps l g ^ (1 - (n : ℤ)) * ν g) ∧
  (∀ P hP, (l : Zb) ∉ P → ∀ w ∈ WW π.k P, ι (gen r w).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) w) ∧
  ∀ P hP, (l : Zb) ∈ P → (∀ a, π.π.Wt a → PadicHodge.deRhamWithHodgeTateWeights n l π.k P r (htOf ι a)) ∧
    ((π.loc P hP).Sph → PadicHodge.cris n l π.k P r)
def ThorneOrdinaryAutomorphyLiftingPolarized : Prop := ∀ (n : ℕ) (F k : Fld) [NumberField F] [NumberField k] (l : ℕ) [Fact l.Prime] (E : Cf l)
  (ρ ρ' : Rep n (OE E)) (μ μ' : G → OE E) ι (π : FC n) (χ : Hecke F) r, 0 < n → l ≠ 2 → Plus F k → IsCMField k →
  FiniteDimensional ℚ_[l] E → (∀ j : k →+* Ql l, ∀ a, j a ∈ E) → IsRep (Gal k) (push (oE E) ρ) →
  (IsChr (Gal F) fun g => (μ g : Ql l)) →
  CjD k (gen (push (oE E) ρ)) (fun g => eps l g ^ (1 - (n : ℤ)) * μ g) →
  (∀ c c', IsCx c → IsCx c' → μ c = μ c') → UnrAE k (gen (push (oE E) ρ)) →
  (∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∈ v.asIdeal → IsOrdinaryAtPlace E (ptV k v) ρ) →
  Irr (Gal k) (red (push (oE E) ρ)) → IsAdequateSubgroup (push (residueMapToResidueField E) ρ '' (Gal k ⊓ Gal (cyc l) : Subgroup G)) →
  NoZeta l k → IsRep (Gal k) (push (oE E) ρ') → π.k = k → π.π.IsRegularAlgebraic → IsPolarizedPair₃ π F χ →
  IsAutomorphicGaloisLattice π ι (fun g => (μ' g : Ql l)) r → Iso (Gal k) (gen (push (oE E) ρ')) (gen r) →
  (IsGaloisCharacterOfHecke ι χ fun g => (μ' g : Ql l)) → (∀ g ∈ Gal k, push (residueMapToResidueField E) ρ g = push (residueMapToResidueField E) ρ' g) →
  (∀ g ∈ Gal F, residueMapToResidueField E (μ g) = residueMapToResidueField E (μ' g)) → π.IsIotaOrdinary l ι →
  ∃ (ι' : Ql l ≃+* ℂ) (π' : FC n) (χ' : Hecke F) (ν' : G → Ql l) (r' : Rep n (Ol l)), π'.k = k ∧ π'.π.IsRegularAlgebraic ∧
    IsPolarizedPair₃ π' F χ' ∧ IsGaloisCharacterOfHecke ι' χ' ν' ∧ π'.IsIotaOrdinary l ι' ∧ IsAutomorphicGaloisLattice π' ι' ν' r' ∧ Iso (Gal k) (gen (push (oE E) ρ)) (gen r')
def rationalityField {H : Type} [Group H] (ρ : Rp H) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {a | ∀ σ : ℂ ≃+* ℂ, IsAutC σ ρ ρ → σ a = a}
def ClozelCAlgebraicRationality : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) ρ, π.IsRegularAlgebraic → π.IsFin ρ →
  ((∃ (I : Type) (b : Module.Basis I ℂ ρ.Y), ∀ g i j, b.repr (ρ.π g (b i)) j ∈ rationalityField ρ) ∧
    FiniteDimensional ℚ (rationalityField ρ)) ∧
  ∀ σ : ℂ ≃+* ℂ, ∃ (π' : Cusp K (Fin n)) (ρ' : _), π'.IsFin ρ' ∧ IsAutC σ ρ ρ' ∧
    ∀ τ, π'.inf τ = π.inf (σ.symm.toRingHom.comp τ)
def TwistedSymmetricSquareHolomorphy : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (r : ℕ) (π : Cusp K.K (Fin r)) (ω χ : Hecke K.K) (e : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin 2)
  (z : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℂ) (S : Finset (SymmetricPowerDeduction.Pl K)) α, 0 < r → π.IsCC ω → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) →
  (∀ x, ‖(χ.χ x : ℂ)‖ = 1) → (∀ w (y : ℝˣ), (χ.re (rp w) y : ℂ) ^ r * (ω.re (rp w) y : ℂ) ^ 2 =
    ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ (e w).val * ((|(y : ℝ)| : ℝ) : ℂ) ^ z w) →
  (∀ w, Sum.inr w ∈ S) → (∀ v, Sum.inl v ∉ S ↔ (π.loc v).Sph ∧ χ.Unr v) → HeckeS π S α →
  ∃ (N : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℕ) (F : ℂ → ℂ) (x₀ : ℝ), DifferentiableOn ℂ F {0, 1}ᶜ ∧
    ((∃ x, χ.χ x ^ r * ω.χ x ^ 2 ≠ 1) → Differentiable ℂ F) ∧ ∀ s : ℂ, x₀ < s.re → ∀ a,
      HasProd (fun v : SymmetricPowerDeduction.AutomorphicData.Out S =>
        (SymplecticTransfer.iSym (α v.1) (χ.loc v.1 (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a →
      F s = a * ∏ w, (Complex.Gammaℝ (r * s - r + 1 + z w + (e w).val))⁻¹ ^ N w
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
def PolarizedAutomorphyLiftingEven : Prop := ∀ (n d : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) rb μ μb,
  0 < n → Plus F k → IsCMField k → l ≠ 2 → IsRep (Gal k) R → IsChr (Gal F) μ →
  IsCyclotomicPowerModTwoUpToFinite F μ (1 - (n : ℤ)) → IsPolarizedPair k (gen R) μ →
  UnrAE k (gen R) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RegAt k P R) → Irr (Gal k) (gen R) →
  IsSemisimplificationOn (Gal k) (red R) rb → MaxIrr (Syl l k) rb d →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PDg k P R) →
  Irr (Gal k ⊓ Gal (cyc l)) rb → 2 * (d + 1) ≤ l → NoZeta l k → IsResidualCharacter F μ μb → AutBarP F k ι rb μb →
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ IsPolarizedAutomorphicPair F π ι ρ μ ∧ PotDiagonalizableLevelPotPrimeToL π ρ ∧ Iso (Gal k) (gen R) (gen ρ)
def ChangeOfWeightLevelEvenUnramified : Prop := ∀ (n : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (rb : Rep n (kl l)) (μ : G → Ql l) μb
  (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep n (Ol l)), 0 < n → Plus F k → IsCMField k →
  2 * (n + 1) < l → NoZeta l k → (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F k) →
  (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) → IsAlgebraicGaloisCharacter F μ → IsResidualCharacter F μ μb →
  IsCyclotomicPowerModTwoUpToFinite F μ (1 - (n : ℤ)) → (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) →
    Ine P ⊓ Gal F ≤ Gal k ∧ ∀ g ∈ Ine P ⊓ Gal F, μ g = 1) →
  IsHom (Gal k) rb → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, rb g = 1) → IsPolarizedPair k rb μb →
  (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) →
    Unram k P rb ∧ ∀ g ∈ Ine P ⊓ Gal F, μb g = 1) →
  AutBarP F k ι rb μb → Irr (Gal k ⊓ Gal (cyc l)) rb →
  (∀ P ∈ T, IsRep (loc k P) (ρ P) ∧ (∀ g ∈ loc k P, red (ρ P) g = rb g) ∧
    ((l : Zb) ∈ P → PDg k P (ρ P) ∧ RegAt k P (ρ P))) →
  ∃ (π : FC n) (ρ' : Rep n (Ol l)) (s : Rep n (kl l)), π.k = k ∧ IsSemisimplificationOn (Gal k) (red ρ') s ∧ Iso (Gal k) s rb ∧
    IsPolarizedAutomorphicPair F π ι ρ' μ ∧ π.LevelPotentiallyPrimeTo l ∧ (∀ P hP, (∀ P' ∈ T, ¬ Same F P' P) → (π.loc P hP).Sph) ∧
    ∀ P ∈ T, LocalLiftingRing.simB phD n l k P (ρ P) ρ'
def SymSquareHolomorphyConclusion {K : SymmetricPowerDeduction.TotallyRealSubfield} {r : ℕ} (S : Finset (SymmetricPowerDeduction.Pl K)) (α : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Fin r → ℂ) (e : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin 2)
    (z : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℂ) : Prop := ∃ (N : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℕ) (F : ℂ → ℂ) (x₀ : ℝ), DifferentiableOn ℂ F {0, 1}ᶜ ∧
  ∀ s : ℂ, x₀ < s.re → ∀ a, SymAt S α s a →
    F s = a * ∏ w, (Complex.Gammaℝ (r * s - r + 1 + z w + (e w).val))⁻¹ ^ N w
def SymSquareHolomorphyHypotheses {K : SymmetricPowerDeduction.TotallyRealSubfield} {r : ℕ} (π : Cusp K.K (Fin r)) (ω : Hecke K.K) (e : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin 2) (z : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℂ) :
    Prop := 2 ≤ r ∧ π.IsCC ω ∧ (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧ Cen π.1 0 ∧ ∀ w (y : ℝˣ), (ω.re (rp w) y : ℂ) ^ 2 =
    ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ (e w).val * ((|(y : ℝ)| : ℝ) : ℂ) ^ z w
def SymSquareHolomorphyMinimalSet : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (r : ℕ) (π : Cusp K.K (Fin r)) ω e z (S : Finset (SymmetricPowerDeduction.Pl K)) α, SymSquareHolomorphyHypotheses π ω e z →
  (∀ w, Sum.inr w ∈ S) → (∀ v, Sum.inl v ∉ S ↔ (π.loc v).Sph) → HeckeS π S α → SymSquareHolomorphyConclusion S α e z
def SymSquareHolomorphyLargeSets : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (r : ℕ) (π : Cusp K.K (Fin r)) ω e z, SymSquareHolomorphyHypotheses π ω e z →
  ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∀ α, HeckeS π S α → SymSquareHolomorphyConclusion S α e z
def BlomerBrumleyTwistedSymSquare : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π : Cusp K.K (Fin n)) (ω : Hecke K.K) (S : Finset (SymmetricPowerDeduction.Pl K)) α,
  2 ≤ n → π.IsCC ω → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → Cen π.1 0 → (∀ w, Sum.inr w ∈ S) → HeckeS π S α →
  ∃ (L : ℂ → ℂ) (x₀ : ℝ), MeromorphicOn L Set.univ ∧ ∀ s : ℂ, x₀ < s.re → ∀ a, SymAt S α s a → L s = a
end AutomorphicRepresentationsGL
end
end

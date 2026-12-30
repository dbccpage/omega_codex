import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
structure Ext {m : ℕ} (W : World m) where
  V : World (m * m)
  wl : W.Cusp → (Fin m → ℤ) → Prop
  hw : ∀ (l : ℕ) [Fact l.Prime], Ideal Zb → (G → (Ol l)ˣ) → G → ℤ
  autE : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Fld → Fld → Rep m (Ol l) → Prop

variable {m : ℕ} (W : World m) (X : Ext W)

structure LiftingLiteratureInputs : Prop where
  automorphy_descent_rank_sq : ∀ (F F' E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep (m * m) (Ol l)), TR F → TR F' → ImaginaryQuadratic E₀ →
    SolStep F F' → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (X.V.Auto F E₀ l ι R ↔ X.V.Auto F' E₀ l ι R)
  tho17 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep (m * m) (Ol l)), Odd (m * m) → TR F →
    ImaginaryQuadratic E₀ → Adm F E₀ R → Adm F E₀ R' → X.V.Auto F E₀ l ι R' →
    Iso (Gal (F ⊔ E₀)) (red R) (red R') → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → X.V.simB l (F ⊔ E₀) P R R') → X.V.Auto F E₀ l ι R
  tho12 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, l ≠ 2 →
    NoZeta l (F ⊔ E₀) → W.RC F E₀ π → W.w0 π → Adm F E₀ R →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.st π P ∧
      ∃ χ, Flag (loc (F ⊔ E₀) P) R χ ∧ ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), χ g = 1) → W.Auto F E₀ l ι R
  b221 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) θ, TR F → ImaginaryQuadratic E₀ → Adm F E₀ R →
    Irr (Gal (F ⊔ E₀)) (gen R) → Ch W F E₀ θ → (X.autE l ι F E₀ (tw R θ) ↔ W.Auto F E₀ l ι R)
  b224 : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (R w : Rep m (Ol l)) θ, TR F → ImaginaryQuadratic E₀ →
    Cyc m F F' E₀ σ → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) → Ch W F' E₀ θ →
    IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w → Irr (Gal (F ⊔ E₀)) (gen (tens R w)) →
    X.V.Auto F E₀ l ι (tens R w) → X.autE l ι F' E₀ (tw R θ)
  ai : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (R w : Rep m (Ol l)) θ, m.Prime → m ≠ 2 → TR F →
    ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ → Adm F E₀ R → Ch W F' E₀ θ → IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w →
    Irr (Gal (F ⊔ E₀)) (gen (tens R w)) → X.autE l ι F' E₀ (tw R θ) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' k a b, P'.IsMaximal ∧ Same F P' P ∧
      F ⊔ E₀ ≤ k ∧ FiniteDimensional ℚ k ∧ IsRep (loc k P') (dg a) ∧ IsRep (loc k P') (dg b) ∧
      W.cris l k P' (dg a) ∧ W.cris l k P' (dg b) ∧
      X.V.simB l k P' (tens R w) (tens (dg a) (dg b)) ∧
      ∀ g ∈ Dec P', Function.Injective fun x : Fin m × Fin m =>
        X.hw l P' (a x.1) g + X.hw l P' (b x.2) g) → X.V.Auto F E₀ l ι (tens R w)
  a25 : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] (T : Finset (Ideal Zb))
    (ψ : Ideal Zb → Fin m → G → (Ol l)ˣ), Odd m → TR F → ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ →
    (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F (F' ⊔ E₀)) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) →
    (∀ P ∈ T, IsRep (loc (F ⊔ E₀) P) (dg (ψ P)) ∧
      ((l : Zb) ∈ P → W.cris l (F ⊔ E₀) P (dg (ψ P)))) →
    ∃ θ, Ch W F' E₀ θ ∧ ∀ P ∈ T, ∀ j, ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ ((σ j)⁻¹ * g * σ j) = ψ P j g
  tame : ∀ (l : ℕ) [Fact l.Prime] (s : ℕ) (P : Ideal Zb), s.Prime → s ≠ l → P.IsMaximal →
    (s : Zb) ∉ P → Dec P ≤ Gal (cyc s) → ∃ ψ : G → (Ol l)ˣ, IsRep (Dec P) (dg (n := m) fun _ => ψ) ∧
      ∃ x ∈ Ine P, IsLocalRing.residue (Ol l) (ψ x) ≠ 1
  chr_fin : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (θ : G → (Ol l)ˣ), FiniteDimensional ℚ k →
    IsRep (Gal k) (dg (n := m) fun _ => θ) → ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal N, θ g = 1
  potentiallyCrystalline_of_type : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P ρ q θ, FiniteDimensional ℚ k → W.pct l k P ρ q θ → IsPotentiallyCrystalline W l k P ρ
  cris_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) P ρ, FiniteDimensional ℚ k → FiniteDimensional ℚ k' →
    loc k' P ≤ loc k P → W.cris l k P ρ → W.cris l k' P ρ
  cris_ine : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P (a b : Fin m → G → (Ol l)ˣ), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) (dg a) → IsRep (loc k P) (dg b) →
    (∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) → W.cris l k P (dg b) → W.cris l k P (dg a)
  sim_symm : ∀ (l : ℕ) [Fact l.Prime] k P ρ ρ', W.simB l k P ρ ρ' → W.simB l k P ρ' ρ
  sim_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) P ρ ρ' σ σ', FiniteDimensional ℚ k →
    FiniteDimensional ℚ k' → loc k' P ≤ loc k P → Iso (loc k' P) ρ σ → Iso (loc k' P) ρ' σ' →
    W.simB l k P ρ ρ' → W.simB l k' P σ σ'
  sim_resV : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) P ρ ρ' σ σ', FiniteDimensional ℚ k →
    FiniteDimensional ℚ k' → loc k' P ≤ loc k P → Iso (loc k' P) ρ σ → Iso (loc k' P) ρ' σ' →
    X.V.simB l k P ρ ρ' → X.V.simB l k' P σ σ'
  sim_trans : ∀ (l : ℕ) [Fact l.Prime] k (P : Ideal Zb) ρ ρ' ρ'', (l : Zb) ∈ P → W.simB l k P ρ ρ' →
    W.simB l k P ρ' ρ'' → W.simB l k P ρ ρ''
  sim_transV : ∀ (l : ℕ) [Fact l.Prime] k (P : Ideal Zb) ρ ρ' ρ'', (l : Zb) ∈ P →
    X.V.simB l k P ρ ρ' → X.V.simB l k P ρ' ρ'' → X.V.simB l k P ρ ρ''
  sim_tens : ∀ (l : ℕ) [Fact l.Prime] k P ρ ρ' σ σ', W.simB l k P ρ ρ' → W.simB l k P σ σ' →
    X.V.simB l k P (tens ρ σ) (tens ρ' σ')
  auxiliary_characterisation : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P (a b : Fin m → G → (Ol l)ˣ), FiniteDimensional ℚ k →
    P.IsMaximal → IsRep (loc k P) (dg a) → IsRep (loc k P) (dg b) →
    (∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) → (∀ g ∈ loc k P, red (dg a) g = red (dg b) g) →
    ((l : Zb) ∈ P → W.cris l k P (dg a) ∧ W.cris l k P (dg b)) →
    ((l : Zb) ∉ P → Unram k P (dg a)) → W.simB l k P (dg a) (dg b)
  sim_unrV : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P (ρ ρ' : Rep (m * m) (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → Unram k P (gen ρ) → Unram k P (gen ρ') → X.V.simB l k P ρ ρ'
  same_simV : ∀ (F E₀ N : Fld) (l : ℕ) [Fact l.Prime] P P' (R R' : Rep (m * m) (Ol l)), TR F → ImaginaryQuadratic E₀ →
    FiniteDimensional ℚ N → IsGaloisOverRat₂ N → F ⊔ E₀ ≤ N → Adm F E₀ R → Adm F E₀ R' →
    Irr (Gal (F ⊔ E₀)) (red R) → Irr (Gal (F ⊔ E₀)) (red R') → Same F P P' →
    X.V.simB l N P R R' → X.V.simB l N P' R R'
  same_diag : ∀ (F E₀ N : Fld) (l : ℕ) [Fact l.Prime] (P P' : Ideal Zb) (R : Rep m (Ol l)), TR F →
    ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → IsGaloisOverRat₂ N → F ⊔ E₀ ≤ N → Adm F E₀ R → Irr (Gal (F ⊔ E₀)) (red R) →
    (l : Zb) ∈ P → Same F P P' → IsCrystallineDiagonalizable W l N P R → IsCrystallineDiagonalizable W l N P' R
  hodgeTateWeights_eq_consecutive : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ χ, FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∈ P → W.eta l k P ρ → W.simB l k P ρ (dg χ) → ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m),
      ∀ j, X.hw l P (χ j) g = (e j).val
  hodge_tate_weights_eq : ∀ F E₀ π lam (l : ℕ) [Fact l.Prime] ι (k : Fld) (P : Ideal Zb) χ, W.RC F E₀ π → X.wl π lam →
    F ⊔ E₀ ≤ k → FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P →
    W.simB l k P (W.r π l ι) (dg χ) → ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m),
      ∀ j, X.hw l P (χ j) g = lam (e j) + ((m : ℤ) - 1 - (e j).val)
  wl_det : ∀ F E₀ π lam, W.RC F E₀ π → X.wl π lam → ∑ j, lam j = 0 → ∀ (l : ℕ) [Fact l.Prime] ι,
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal (F ⊔ E₀),
      ((gen (W.r π l ι) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1

def W2 : Prop :=
  ∀ (F E₀ : Fld) π (l : ℕ) [Fact l.Prime] ι (lam : Fin m → ℤ), W.RC F E₀ π → l ≠ m →
    (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (m : Zb) ∈ P ∨ ¬ UnramAt P F) → SplitAt P F E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m ≤ qq F P) → W.w0 π →
    (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π P) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → W.unr π P) →
    Irr (Gal (F ⊔ E₀)) (red (W.r π l ι)) → Antitone lam → (∀ j, lam j + lam j.rev = 0) →
    ∃ π₁, W.RC F E₀ π₁ ∧ X.wl π₁ lam ∧ Iso (Gal (F ⊔ E₀)) (red (W.r π₁ l ι)) (red (W.r π l ι)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π₁ P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → W.unr π₁ P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsPotentiallyCrystalline W l (F ⊔ E₀) P (W.r π₁ l ι)

open AlgebraicGeometry IsLocalRing in
def LiftingRingGeometryAwayFromEll : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → loc k P ≤ Gal (cyc l) → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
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
        𝔭 ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E (Ql l)) x₂)) → W.simB l k P ρ ρ')

def ResidualImageStructure (J : ℕ) : Prop :=
  ∀ D : Data, Ok m D → (∀ i, J < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] ι,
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

def UnitaryHeckeAlgebraExistsOverRank : Prop :=
  ∀ (D : Data) [NumberField ↥(D.F ⊔ D.E₀)] [NumberField.IsCMField ↥(D.F ⊔ D.E₀)]
    (C : AdConj ↥(D.F ⊔ D.E₀)) (V : Finset (Pl ↥(D.F ⊔ D.E₀))) (ζ : ℂ), Ok m D →
    IsPrimitiveRoot ζ (D.t 0 * D.t 1) →
    (∀ v ∈ V, conjPlace _ v ≠ v ∧ ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 ↥(D.F ⊔ D.E₀)) = v.asIdeal →
      (m : Zb) ∉ P ∧ ∀ i, ¬ Same D.F (D.w i) P) →
    ∃ (B Γ : Type) (_ : DivisionRing B) (_ : Algebra ↥(D.F ⊔ D.E₀) B) (_ : StarRing B) (_ : Group Γ)
      (_ : TopologicalSpace Γ) (A : Adelic m (D.t 0) (D.t 1) ζ ↥(D.F ⊔ D.E₀) C V B Γ)
      (eig : W.Cusp → (A.alg →ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ)),
      (∀ φ, ∃ π, IsSteinbergOfGivenTypes W D π ∧ eig π = φ) ∧
      (∀ (σ : ℂ ≃ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ) π, IsSteinbergOfGivenTypes W D π →
        eig (W.act σ.toRingEquiv π) = (σ : ℂ →ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ).comp (eig π)) ∧
      ∃ B₀ : Finset ℕ, ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B₀ P → IsFrob D.F P φ → φ ∈ Gal D.E₀ →
        ∃ a, ∀ π, IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), (l : Zb) ∉ P →
          ι (gen (W.r π l ι) φ⁻¹).val.trace = eig π a

structure LiftingAssumptions (J : ℕ) : Prop where
  pd : PD W
  w2 : W2 W X
  triv : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∉ P → W.simB l k P ρ (fun _ => 1) → Unram k P (gen ρ)
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  steinbergDeformation : SteinbergDeformationData W
  geom72 : TensorProductLifting.LiftingRingGeometryAwayFromEll W
  seed : ∀ (F E₀ N : Fld), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
      W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
      (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
        Irr (Gal N') (gen (W.r π₀ l ι))) ∧
      ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
  ind : IndLift m
  p92 : ResidualImageStructure W J
  p63 : UnitaryHeckeAlgebraExistsOverRank W

def Chain : Prop := ∀ (m : ℕ) (W : World m) (X : Ext W) (J : ℕ), m.Prime → m ≠ 2 → NumberTheoryFacts → Tower →
  MaassForm.ExplicitHypotheses.CitedGaloisHypotheses W → LiftingLiteratureInputs W X → LiftingAssumptions W X J → W.IrreducibleOverFiniteExtensions → TransferViaTensorProduct W → W.SelfDualTotallyRealBaseChange

def TransferViaTensorProductOfInputs : Prop := ∀ (m : ℕ) (W : World m) (X : Ext W) (J : ℕ), m.Prime → m ≠ 2 → NumberTheoryFacts → Tower →
  CycEx → Teich → IndEx → InducedCharacterAbsIrreducible → AdequateIrreducibleImage → MaassForm.ExplicitHypotheses.CitedGaloisHypotheses W → LiftingLiteratureInputs W X → LiftingAssumptions W X J → TransferViaTensorProduct W

end TensorProductLifting

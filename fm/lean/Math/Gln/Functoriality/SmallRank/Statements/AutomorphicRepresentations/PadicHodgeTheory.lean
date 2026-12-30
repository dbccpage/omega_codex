import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
section
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def bd {d : ℕ} {A : Type} [CommRing A] (ρ : Fin d → Rep n A) : Rep (n * d) A := fun g =>
  toGL (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (ρ i g).val))
def IsKroneckerTensor {n' : ℕ} {A : Type} [CommRing A] (r : Rep n A) (r' : Rep n' A) (t : Rep (n * n') A) : Prop :=
  ∀ g, (t g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) (r g).val (r' g).val)
def j0 (l : ℕ) [Fact l.Prime] (P : Ideal Zb) : Qb →+* Ql l := Classical.epsilon fun j => PadicHodge.Ind j P
structure PadicHodgeFacts : Prop where
  emb : ∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb) j, P.IsMaximal → (l : Zb) ∈ P →
    (PadicHodge.Ind j P ↔ ∃ g ∈ Dec P, j = (j0 l P).comp (g : Qb →+* Qb))
  emb' : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ PadicHodge.Ind j P
  deRhamRestrict : ∀ n (l : ℕ) [Fact l.Prime] (k k' : Fld) P (ρ ρ' : Rep n (Ol l)) M (a : ℤ), k ≤ k' →
    FiniteDimensional ℚ k' → IsRep (loc k' P) ρ' → Iso (loc k' P) (gen ρ') (twE (gen ρ) a) →
    PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M → PadicHodge.deRhamWithHodgeTateWeights n l k' P ρ' fun j => (M j).map (· - a)
  deRhamWeightsUnique : ∀ n (l : ℕ) [Fact l.Prime] k P (ρ : Rep n (Ol l)) M M', PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M →
    PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M' → ∀ j, PadicHodge.Ind j P → M j = M' j ∧ (M j).card = n
  deRhamConj : ∀ n (l : ℕ) [Fact l.Prime] (k : Fld) P (ρ : Rep n (Ol l)) M (s : G),
    (∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k) → PadicHodge.deRhamWithHodgeTateWeights n l k (s • P) ρ M →
    PadicHodge.deRhamWithHodgeTateWeights n l k P (fun g => ρ (s * g * s⁻¹)) fun j => M (j.comp (s⁻¹ : G))
  deRhamDirectSum : ∀ n d (l : ℕ) [Fact l.Prime] k P (ρ : Fin d → Rep n (Ol l)) (M : Fin d → _), 0 < d →
    (∀ i, PadicHodge.deRhamWithHodgeTateWeights n l k P (ρ i) (M i)) → PadicHodge.deRhamWithHodgeTateWeights (n * d) l k P (bd ρ) fun j => ∑ i, M i j
  deRhamTensor₂ : ∀ n n' (l : ℕ) [Fact l.Prime] k P (ρ : Rep n (Ol l)) (ρ' : Rep n' (Ol l)) t M M',
    IsKroneckerTensor ρ ρ' t → PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M → PadicHodge.deRhamWithHodgeTateWeights n' l k P ρ' M' →
    PadicHodge.deRhamWithHodgeTateWeights (n * n') l k P t fun j => (M j).bind fun a => (M' j).map (a + ·)
  crystalline_tensor : ∀ n n' (l : ℕ) [Fact l.Prime] k P (ρ : Rep n (Ol l)) (ρ' : Rep n' (Ol l)) t,
    IsKroneckerTensor ρ ρ' t → PadicHodge.cris n l k P ρ → PadicHodge.cris n' l k P ρ' → PadicHodge.cris (n * n') l k P t
  cris_res : ∀ n (l : ℕ) [Fact l.Prime] (k k' : Fld) P (ρ ρ' : Rep n (Ol l)), k ≤ k' →
    FiniteDimensional ℚ k' → IsRep (loc k' P) ρ' → Iso (loc k' P) (gen ρ') (gen ρ) →
    PadicHodge.cris n l k P ρ → PadicHodge.cris n l k' P ρ'
  cris_dR : ∀ n (l : ℕ) [Fact l.Prime] k P (ρ : Rep n (Ol l)), PadicHodge.cris n l k P ρ → ∃ M, PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M
  hw : ∀ n (l : ℕ) [Fact l.Prime] k P (χ : Fin n → G → (Ol l)ˣ) M, PadicHodge.deRhamWithHodgeTateWeights n l k P (TensorProductLifting.dg χ) M →
    ∀ g ∈ Dec P, M ((j0 l P).comp (g : Qb →+* Qb)) = Finset.univ.val.map fun i => PadicHodge.hw l P (χ i) g
  wd_cris : ∀ n (l : ℕ) [Fact l.Prime] k P (ρ : Rep n (Ol l)) V, PadicHodge.wd l k P ρ V →
    (phD.IsPotentiallyCrystalline₂ k P ρ ↔ V.N = 0) ∧ (PadicHodge.cris n l k P ρ → ∀ g : WW k P, (g : G) ∈ LocalInertiaGroup k P → V.ρ g = 1)
  potentiallyCrystallineCharacter : ∀ n (l : ℕ) [Fact l.Prime] k P (θ : G → (Ol l)ˣ), 0 < n →
    phD.IsPotentiallyCrystalline₂ k P (TensorProductLifting.dg (n := n) fun _ => θ) → phD.IsPotentiallyCrystalline₂ k P (TensorProductLifting.dg (n := 1) fun _ => θ)
  ht : ∀ n (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep n (Ol l)) (r : Rep n (Ql l))
    (H : (k →+* Ql l) → Multiset ℤ), Iso (Gal k) (gen ρ) r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.deRhamWithHodgeTateWeights n l k P ρ fun j => H (j.comp (algebraMap k Qb))) → PadicHodge.isHodgeTateAboveEll k r ∧ ∀ τ, PadicHodge.ht k r τ = H τ
end AutomorphicRepresentationsGL
end
end
section
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.T
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def IsUnramifiedSpecialParam (x : Pt) (n : ℕ) (φ : Par x) : Prop := ∃ a z, IsUnramifiedIrreducible a ∧ φ = {((a, n - 1), z)}
structure WeilDeligneFacts : Prop where
  wd : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (r : Rep n (Ql l)), (l : Zb) ∉ x.P → IsRepQ x.D r →
    IsAttachedWeilDeligne x.k x.P (fun g => (r g).val) (wd x.k x.P fun g => (r g).val)
  unr : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) ι (r : Rep n (Ql l)), (l : Zb) ∉ x.P → IsRepQ x.D r →
    (Unr (wdPar x ι fun g => (r g).val) ↔ Unram x.k x.P r)
  frob : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) ι (r : Rep n (Ql l)), (l : Zb) ∉ x.P → IsRepQ x.D r →
    Unr (wdPar x ι fun g => (r g).val) → ∀ φ, IsFrob x.k x.P φ →
    (r φ⁻¹).val.charpoly.map ι.toRingHom = polyOf (sat (wdPar x ι fun g => (r g).val))
  n0 : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n),
    (V.N = 0 ↔ ∀ a ∈ (V.map ι.toRingHom).par, a.1.2 = 0) ∧
    (V.N = 0 → (∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → V.ρ g = 1) → Unr (l := locOf x) (V.map ι.toRingHom).par)
  sp : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n), 0 < n →
    ((∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔ IsUnramifiedSpecialParam x n (V.map ι.toRingHom).par)
  specialAwayFromL : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) ι (ρ : Rep n (Ol l)), 0 < n → (l : Zb) ∉ x.P → IsRep x.D ρ →
    (WeilDeligneTheory.sp l x.k x.P ρ ↔ IsUnramifiedSpecialParam x n (wdPar x ι fun g => (gen ρ g).val))
  typ : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) (φ : Par x) c q θ,
    (V.map ι.toRingHom).par = shift (l := locOf x) c φ → (HasInertialTypeFrobeniusOrbit x n φ q θ ↔ V.N = 0 ∧ ∃ X : GL (Fin n) (Ql l),
      ∀ g : x.W, (g : G) ∈ Ine x.P → X.val * V.ρ g * X⁻¹.val =
        diagonal fun j : Fin n => ((pull ι θ g ^ q ^ j.val : (Ql l)ˣ) : Ql l))
  typNe : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) ι (ρ : Rep n (Ol l)) (φ : Par x) c q θ (t : ℕ), 0 < t →
    (∀ g, θ g ^ t = 1) → (l : Zb) ∉ x.P → IsRep x.D ρ →
    (wdPar x ι fun g => (gen ρ g).val) = shift (l := locOf x) c φ →
    (HasInertialTypeFrobeniusOrbit x n φ q θ ↔ TypeAt x.k x.P ρ q (pull ι θ))
  trans : ∀ (x y : Pt) (s : G) (φ : Par x), y.P = s • x.P → (∀ g, g ∈ Gal x.k ↔ s * g * s⁻¹ ∈ Gal y.k) →
    (Unr φ → Unr (resP x y s φ)) ∧ (∀ n, IsUnramifiedSpecialParam x n φ → IsUnramifiedSpecialParam y n (resP x y s φ)) ∧
    ((∀ a ∈ φ, a.1.2 = 0) → ∀ a ∈ resP x y s φ, a.1.2 = 0) ∧
    ∀ n q θ, HasInertialTypeFrobeniusOrbit x n φ q θ → HasInertialTypeFrobeniusOrbit y n (resP x y s φ) q fun g => θ (s⁻¹ * g * s)
  dual : ∀ (x : Pt) (φ : Par x), (Unr φ → Unr (dualP φ)) ∧ (∀ n, IsUnramifiedSpecialParam x n φ → IsUnramifiedSpecialParam x n (dualP φ)) ∧
    ∀ n q θ, HasInertialTypeFrobeniusOrbit x n φ q θ → HasInertialTypeFrobeniusOrbit x n (dualP φ) q fun g => (θ g)⁻¹
  aut : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (σ : ℂ ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) φ φ' c q θ,
    (V.map ι.toRingHom).par = shift (l := locOf x) c φ →
    (V.map (ι.trans σ).toRingHom).par = shift (l := locOf x) c φ' → HasInertialTypeFrobeniusOrbit x n φ q θ →
    HasInertialTypeFrobeniusOrbit x n φ' q fun g => Units.map σ.toRingHom.toMonoidHom (θ g)
  iso : ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) ι (r r' : Rep n (Ql l)), (l : Zb) ∉ x.P → IsRepQ x.D r →
    Iso x.D r r' → (wdPar x ι fun g => (r g).val) = wdPar x ι fun g => (r' g).val
  pure : ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ql l)) (c : ℝ) φ, (l : Zb) ∉ x.P →
    IsRepQ x.D r → (∀ a ∈ wdPar x ι fun g => (r g).val, a.2 = c) → IsFrob x.k x.P φ →
    ∃ (N : Matrix (Fin m) (Fin m) (Ql l)) (t : G → Ql l) (w : ℝ), IsNilpotent N ∧
      (∀ σ ∈ Ine x.P ⊓ Gal x.k, ∃ (g : Matrix (Fin m) (Fin m) (Ql l)) (n : ℕ), 0 < n ∧ g ^ n = 1 ∧
        Commute g N ∧ (r σ).val = g * IsNilpotent.exp (t σ • N)) ∧
      (∃ σ ∈ Ine x.P ⊓ Gal x.k, t σ ≠ 0) ∧
      N * (r φ⁻¹).val = (GaloisComparison.qq x.k x.P : Ql l) • ((r φ⁻¹).val * N) ∧
      ResidualImage.IsPure (GaloisComparison.qq x.k x.P) (Matrix.toLin' ((r φ⁻¹).val.map ι)) (Matrix.toLin' (N.map ι)) w
end AutomorphicRepresentationsGL.T
end
end
section
open Filter
noncomputable section
namespace AutomorphicRepresentationsGL.T
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
def ExistsTwistedInducedCuspForm : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (v₀ : TotallyRealFieldFinitePlace K), (2 * n + 1).Prime → Dv v₀ 2 →
  ∃ τ : UC K.K, Sp.Form n {τ} ∧ ∃ a, τ.par (.inl v₀) = {((a, 0), 0)}
def ExistsIsobaricSumOfInduced : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ), 0 < n → (∀ w, Sp.Reg (lam w)) →
  ∃ S : Multiset (UC K.K), Sp.Form n S ∧ ∀ w, Sp.parI S (.inr w) = Sp.discreteSeriesSumParameter (lam w)
def GlobalizationDataExist : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K), (2 * n + 1).Prime → Dv v₀ 2 →
  (∀ w, Spread 1 (lam w)) → Nonempty (GlobalData K n lam v₀)
end AutomorphicRepresentationsGL.T
end
end

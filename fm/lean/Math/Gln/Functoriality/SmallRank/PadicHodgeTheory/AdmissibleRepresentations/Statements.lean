import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement

open scoped TensorProduct Matrix Classical Pointwise Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PadicHodge
def D : LocalLiftingRing.PH := ⟨cris, deRhamWithHodgeTateWeights⟩
namespace T
variable (p : ℕ) [Fact p.Prime]
structure Trans : Prop where
  ex : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ j : Qb →+* Ql p, Ind j P
  ind : ∀ j : Qb →+* Ql p, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ Ind j P
  conj : ∀ (P : Ideal Zb) (j j' : Qb →+* Ql p), Ind j P → Ind j' P →
    ∃ γ : Γ p, ∀ x, j' x = γ (j x)
  inj : ∀ j : Qb →+* Ql p, Function.Injective (res j) ∧ Continuous (res j) ∧ DenseRange j
  range : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), Ind j P → (res j).range = Dec P
  op : ∀ (P : Ideal Zb) (j : Qb →+* Ql p) (k : Fld), Ind j P → FiniteDimensional ℚ k →
    IsOpen (localGaloisComap j k P : Set (Γ p)) ∧ localGaloisComap j k P = (Gal k).comap (res j) ∧
    ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) →
      ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap j k' P ≤ U
  exact : ∀ (P : Ideal Zb) (j : Qb →+* Ql p) (k : Fld), Ind j P → FiniteDimensional ℚ k →
    ∀ U ≤ localGaloisComap j k P, IsOpen (U : Set (Γ p)) → ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap j k' P = U
  rep : ∀ (n : ℕ) (P : Ideal Zb) (j : Qb →+* Ql p) (k : Fld) (ρ : Rep n (Ol p)), Ind j P →
    FiniteDimensional ℚ k → (IsRep (loc k P) ρ ↔ IsRepL (localGaloisComap j k P) (localPullbackRep j ρ))
  push : ∀ (n : ℕ) (P : Ideal Zb) (j : Qb →+* Ql p) (H : Subgroup (Γ p)) (ρ : LRep p n), Ind j P →
    IsRepL H ρ → IsIntegralRepOn H ρ → ∃ σ : Rep n (Ol p), ∀ g ∈ H, localPullbackRep j σ g = ρ g
  eps : ∀ (j : Qb →+* Ql p) g, eps p (res j g) = epsL g
  ine : ∀ (P : Ideal Zb) (j : Qb →+* Ql p) g, Ind j P → (res j g ∈ Ine P ↔ Deg g 0 0)
  fixed : ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) →
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup = H
  fld : ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → IsIntegralRepOn H ρ →
    ∀ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ → ∃ (E : PadicCoeffField p) (ρ' : Γ p → GL (Fin n) (OE E)), E₀ ≤ E ∧
      FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, toL ρ' g = ρ g
  lat : ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ →
    ∃ X : GL (Fin n) (Qp p), IsIntegralRepOn H fun g => X * ρ g * X⁻¹

structure HodgeTateDeRhamProperties : Prop where
  cris_dR : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → DeR H ρ
  hodgeTateOfDeRham : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), DeR H ρ → IsHodgeTateLocal H ρ
  res : ∀ n (H H' : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) (s : Γ p), IsOpen (H' : Set (Γ p)) →
    (∀ g ∈ H', s⁻¹ * g * s ∈ H) → (∀ g ∈ H', ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹) →
    (Crys H ρ → Crys H' ρ') ∧ (SSt H ρ → SSt H' ρ') ∧ (DeR H ρ → DeR H' ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ' ∧ ∀ γ M, HasHT H ρ (γ * s) M ↔ HasHT H' ρ' γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ' (fun g => r (s⁻¹ * g * s)) N
  desc : ∀ n (H H' : Subgroup (Γ p)) (ρ : LRep p n), H' ≤ H → IsRepL H ρ →
    (DeR H' ρ → DeR H ρ) ∧ (IsHodgeTateLocal H' ρ → IsHodgeTateLocal H ρ)
  dep : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) γ, ∀ g ∈ H, HodgeTateSpace H ρ (γ * g) = HodgeTateSpace H ρ γ
  tens : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') (τ : LRep p (n * n')),
    (∀ g ∈ H, (τ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ' g).val)) →
    (Crys H ρ → Crys H ρ' → Crys H τ) ∧ (DeR H ρ → DeR H ρ' → DeR H τ) ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H ρ' → IsHodgeTateLocal H τ ∧ ∀ γ M M', HasHT H ρ γ M → HasHT H ρ' γ M' →
      HasHT H τ γ (M.bind fun a => M'.map (a + ·)))
  dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n), (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) →
    (Crys H ρ → Crys H τ) ∧ (DeR H ρ → DeR H τ) ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H τ ∧ ∀ γ M, HasHT H ρ γ M → HasHT H τ γ (M.map fun a => -a))
  twist : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ),
    (∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) →
    (Crys H ρ → Crys H τ) ∧ (SSt H ρ → SSt H τ) ∧ (DeR H ρ → DeR H τ) ∧
    ∀ γ i, HodgeTateSpace H τ γ i = HodgeTateSpace H ρ γ (i + c)
  triv : ∀ n (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → Crys H (1 : LRep p n) ∧
    ∀ γ, HasHT H (1 : LRep p n) γ (Multiset.replicate n 0)
  diag : ∀ n (H : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ), IsOpen (H : Set (Γ p)) →
    (Crys H (dgL χ) ↔ ∀ l, Crys H (dgL fun _ : Fin 1 => χ l)) ∧
    (DeR H (dgL χ) ↔ ∀ l, DeR H (dgL fun _ : Fin 1 => χ l)) ∧
    ∀ γ (a : Fin n → ℤ), (∀ l, IsHodgeTateLocal H (dgL fun _ : Fin 1 => χ l) ∧
      HasHT H (dgL fun _ : Fin 1 => χ l) γ {a l}) → HasHT H (dgL χ) γ (Finset.univ.val.map a)
  unr : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → (∀ g ∈ H, Deg g 0 0 → ρ g = 1) →
    Crys H ρ ∧ ∀ γ, HasHT H ρ γ (Multiset.replicate n 0)
structure WeilDeligneProperties : Prop where
  cris : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, IsWeilDeligneRepOf H ρ r N →
    ((∃ H' ≤ H, Crys H' ρ) ↔ N = 0) ∧ (SSt H ρ → ∀ g ∈ H, Deg g 0 0 → r g = 1) ∧
    (N = 0 → ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → (∀ g ∈ H', Deg g 0 0 → r g = 1) → Crys H' ρ)
  ord : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, SSt H ρ → DeR H ρ → IsWeilDeligneRepOf H ρ r N → N ^ (n - 1) ≠ 0 →
    (∀ γ, HasHT H ρ γ (Finset.univ.val.map fun i : Fin n => (i.val : ℤ))) →
    ∃ (χ : Γ p → (Qp p)ˣ) (X : GL (Fin n) (Qp p)), (∀ g ∈ H, Deg g 0 0 → χ g = 1) ∧ ∀ g ∈ H,
      (X * ρ g * X⁻¹).val.BlockTriangular id ∧
      ∀ i : Fin n, (X * ρ g * X⁻¹).val i i = χ g * ((epsL g : Qp p) ^ i.val)⁻¹

structure ConnectsRelationProperties : Prop where
  crit : LocalLiftingRing.T.Crit D
  latticesConnectOverExtension₂ : LocalLiftingRing.T.LatticesConnectOverExtension D
  trans : ∀ (n l : ℕ) [Fact l.Prime] k (P : Ideal Zb) ρ ρ' ρ'', (l : Zb) ∈ P →
    LocalLiftingRing.simB D n l k P ρ ρ' → LocalLiftingRing.simB D n l k P ρ' ρ'' → LocalLiftingRing.simB D n l k P ρ ρ''
  res : ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) P ρ ρ' σ σ', FiniteDimensional ℚ k →
    FiniteDimensional ℚ k' → loc k' P ≤ loc k P → Iso (loc k' P) ρ σ → Iso (loc k' P) ρ' σ' →
    LocalLiftingRing.simB D n l k P ρ ρ' → LocalLiftingRing.simB D n l k' P σ σ'
def GlobalPotDiagonalizable : Prop := ∀ (m : ℕ) (W : World m), W.cris = cris m → W.simB = LocalLiftingRing.simB D m → TensorProductLifting.PD W
end T
end PadicHodge

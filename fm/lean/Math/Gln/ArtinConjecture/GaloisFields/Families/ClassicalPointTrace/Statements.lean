import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.TraceStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8t_cl
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false

def ConvergentSequencesHensel : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (ev : ℕ → A →+* Ql p) (lim : A →+* Ql p),
  (∀ a, Tendsto (fun n => ev n a) NatHyperfilter₂ (𝓝 (lim a))) →
  (∀ a, (∀ n, ev n a = 0) → a = 0) →
  (∀ (s : ℕ → Ql p) (l : Ql p), Tendsto s NatHyperfilter₂ (𝓝 l) → ∃ a, ∀ n, ev n a = s n) →
  ∀ (𝔯 : Ideal A) [𝔯.IsPrime], 𝔯 = RingHom.ker lim →
  ∀ (A' : Type) [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] (ρ : A' →+* 𝔯.ResidueField),
    ρ.comp (algebraMap A A') = algebraMap A 𝔯.ResidueField →
    ∃ σ : ℕ → (A' →+* Ql p), (∀ᶠ n in NatHyperfilter₂, (σ n).comp (algebraMap A A') = ev n) ∧
      ∀ (a' : A') (a : A), ρ a' = algebraMap A 𝔯.ResidueField a → Tendsto (fun n => σ n a') NatHyperfilter₂ (𝓝 (lim a))

def BreveLevelCharacterProperties : Prop := CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (χ : Arith D),
  (∀ n, χ.μ ^ (B.p ^ n) = 1 → χ.δ ^ (B.p ^ n) = 1 → ∃ e : Sbr D c n →+* ℂ_[B.p], IsEvalByCharacter χ n e) ∧
  (∀ n (e : Sbr D c n →+* ℂ_[B.p]) (g : LevelWeightDiamondAlgebra D c n →+* Ql B.p), IsEvalByCharacter χ n e → EvS χ n g →
    ∀ s, e (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (g s)) ∧
  (∀ n (e : Sbr D c n →+* ℂ_[B.p]), IsEvalByCharacter χ n e → ∀ s, ‖e s‖ ≤ 1) ∧
  (IsOfFinOrder χ.μ → ∀ᶠ n in NatHyperfilter₂, χ.μ ^ (B.p ^ n) = 1 ∧ χ.δ ^ (B.p ^ n) = 1)

def IsFreeSummandComplex {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (m : ℕ) {A' : Type} [CommRing A']
    (s' : bS D c →+* A') (θ : bT D c →+* A') (e : List (bT D c × A')) (r rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A') : Prop :=
  s' (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1 ∧ θ.comp (levelwiseAlgebraMap D c) = s' ∧ (e.map fun p => p.2 * θ p.1).sum = 1 ∧
  (∀ i, dD (i + 1) * dD i = 0) ∧ (∀ i < m + 1, rD i = 0) ∧
  (∀ i, matrixFamilyInAlgebra s' (r i) (r (i + 1)) (fun n => C.d n i) * f i = f (i + 1) * dD i) ∧
  (∀ i, dD i * g i = g (i + 1) * matrixFamilyInAlgebra s' (r i) (r (i + 1)) (fun n => C.d n i)) ∧
  ChainHomotopic (fun i => matrixFamilyInAlgebra s' (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => C.opE s' r e i * C.opE s' r e i) (C.opE s' r e) ∧
  ChainHomotopic dD (fun i => g i * f i) 1 ∧
  ChainHomotopic (fun i => matrixFamilyInAlgebra s' (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => f i * g i) (C.opE s' r e) ∧
  dD (m + 1) = 0 ∧
  ∀ t : bT D c, g (m + 1) * matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) (fun n => C.opT n (t.at n) (m + 1)) * f (m + 1) = θ t • 1

def ChainRelationOfCohomologyAction : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (m : ℕ) (A' : Type) [CommRing A']
  (s' : bS D c →+* A') (θ : bT D c →+* A') (e : List (bT D c × A')) (r rD : ℕ → ℕ)
  (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
  (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'), IsFreeSummandComplex C m s' θ e r rD dD f g →
  ∀ (L : Type) [Field L] (yb : A' →+* L) (yt : bT D c →+* L), yt = yb.comp θ →
  ∀ (u : Matrix (Fin (rankAtPoint yt fun n => C.rk n (m + 1))) (Fin (rankAtPoint yt fun n => C.rk n (m + 1))) L) (z : L),
  (∀ x ∈ GEy yt C.rk C.d C.opT (m + 1), u *ᵥ x - z • x ∈ BoundariesAtPoint₂ yt C.rk C.d (m + 1)) →
  ∀ h : rankAtPoint yt (fun n => C.rk n (m + 1)) = r (m + 1),
    (g (m + 1)).map yb * Matrix.reindex (finCongr h) (finCongr h) u * (f (m + 1)).map yb = z • 1

def CohomologyActionOfChainRelation : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (m : ℕ) (A' : Type) [CommRing A']
  (s' : bS D c →+* A') (θ : bT D c →+* A') (e : List (bT D c × A')) (r rD : ℕ → ℕ)
  (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
  (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'), IsFreeSummandComplex C m s' θ e r rD dD f g →
  ∀ (L : Type) [Field L] (yb : A' →+* L) (yt : bT D c →+* L), yt = yb.comp θ →
  ∀ (u : Matrix (Fin (rankAtPoint yt fun n => C.rk n (m + 1))) (Fin (rankAtPoint yt fun n => C.rk n (m + 1))) L) (w : L),
  ArtinGalois.FA.IsMid (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1)) u →
  ∀ h : rankAtPoint yt (fun n => C.rk n (m + 1)) = r (m + 1),
  (g (m + 1)).map yb * Matrix.reindex (finCongr h) (finCongr h) u * (f (m + 1)).map yb = w • 1 →
  ∀ x ∈ GEy yt C.rk C.d C.opT (m + 1),
    ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum *ᵥ
      (u *ᵥ x - w • x) ∈ BoundariesAtPoint₂ yt C.rk C.d (m + 1)

def PTr : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (K K' : Type) [Field K] [Field K']
  (ι : K ≃+* K') (y : bT D c →+* K) (β : ℕ), C.IsUnobstructed₂ β y → C.IsUnobstructed₂ β ((ι : K →+* K').comp y)

def N_join : Prop := ConvergentSequencesHensel → BreveLevelCharacterProperties → ChainRelationOfCohomologyAction → CohomologyActionOfChainRelation → ArtinGalois.Fam.F8_trace.PCl
end ArtinGalois.Fam.F8t_cl

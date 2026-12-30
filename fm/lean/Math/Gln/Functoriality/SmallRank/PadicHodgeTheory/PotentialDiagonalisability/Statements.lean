import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
section

open scoped TensorProduct Matrix Classical
open Ideal Polynomial

namespace PadicHodge.T
def Disc {V : Type} [CommRing V] [IsDomain V] (u : V) (x : FractionRing V) : Prop :=
  x = 0 ∨ ∃ (a b : ℕ) (w : Vˣ), x * algebraMap V (FractionRing V) (u ^ a) = algebraMap V (FractionRing V) (w.val * u ^ b)
def TorusDegeneration : Prop := ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (n N : ℕ) (S : SpecialFibreDatum V n N)
  (u : V) act, S.Act u act → ∀ (h : S.Tp V) (g : S.J → GL (Fin n) (FractionRing V))
    (G : S.J → Fin (N + 1) → Matrix (Fin n) (Fin n) (FractionRing V)),
  (∀ ψ, (g (S.prev ψ)).val.map S.φF = (g ψ).val * (S.mat h ψ).map (algebraMap V (FractionRing V))) →
  (∀ ψ, G ψ 0 = (g ψ).val * (h ψ 0).val.map (algebraMap V (FractionRing V))) →
  (∀ ψ (i : Fin N), G ψ i.succ =
    G ψ i.castSucc * (Dm n (S.d ψ i) (S.a i) * (h ψ i.succ).val).map (algebraMap V (FractionRing V))) →
  (∀ ψ i (k : ℕ) (r c : Fin k → Fin n), Disc u ((G ψ i).submatrix r c).det) →
  ∃ w h', S.IsDiagonalChain w h' ∧ S.Sol h' ∧ S.Conn h h'
def SpecialFibreChainLemma : Prop := ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (n N : ℕ) (S : SpecialFibreDatum V n N)
  [Finite S.J] (u : V) act, S.Act u act → ∀ w w' h, S.IsDiagonalChain w h → S.Sol h →
  (∀ ψ l, (Finset.univ.filter fun i => act ψ i ∧ ((w ψ i)⁻¹ l).val < S.a i).card =
    (Finset.univ.filter fun i => act ψ i ∧ ((w' ψ i)⁻¹ l).val < S.a i).card) →
  ∃ h', S.IsDiagonalChain w' h' ∧ S.Sol h' ∧ S.Conn h h'
def PermutationConvexHull : Prop := ∀ (n : ℕ) (I : Type) [Fintype I] (a : I → ℕ) (w : I → Equiv.Perm (Fin n)),
  ∃ m₀ > 0, ∀ m, m₀ ∣ m → ∃ W : Fin m → Equiv.Perm (Fin n), ∀ l,
    m * (Finset.univ.filter fun i => ((w i)⁻¹ l).val < a i).card =
      ∑ b, (Finset.univ.filter fun i => ((W b)⁻¹ l).val < a i).card
def SmithF : Prop := ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra ℚ V]
  (ξ : V) (n N : ℕ) (d : Fin N → V) (a : Fin N → ℕ) (act : Fin N → Prop)
  (h : Fin (N + 1) → Matrix (Fin n) (Fin n) V[X]) (lam : Fin n → ℕ) (s₀ s₁ : V), Irreducible ξ →
  (∀ i, (act i → Associated (d i) ξ) ∧ (¬ act i → IsUnit (d i))) →
  (∀ l, lam l = (Finset.univ.filter fun i => act i ∧ l.val < a i).card) →
  (∀ s ∈ ({s₀, s₁} : Set V), ∃ H H' : GL (Fin n) V, (tup h fun i => Dm n (C (d i)) (a i)).map (eval s) =
    H.val * (Matrix.diagonal fun l => ξ ^ lam l) * H'.val) →
  ∃ F : V[X], IsUnit (F.eval s₀) ∧ IsUnit (F.eval s₁) ∧ ∀ (T : Type) [CommRing T] (f : V[X] →+* T),
    IsUnit (f F) → ∃ H H' : GL (Fin n) T, (tup h fun i => Dm n (C (d i)) (a i)).map f =
      H.val * (Matrix.diagonal fun l => f (C ξ) ^ lam l) * H'.val

variable (p : ℕ) [Fact p.Prime]
def Unit : Prop := ∀ (E : PadicCoeffField p) (F : (BdRPlusWithCoefficients p (OE E))[X]), FiniteDimensional ℚ_[p] E →
  IsUnit (F.eval 0) → IsUnit (F.eval 1) → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A)
    (S : Dom E A), IsUnit (F.eval₂ (xD S.o) (coeffAinfToBdRPlus p A (aR p A S.s)))

section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
def FrobeniusMatrixLiftingOver : Prop := ∀ (n h N : ℕ) (ϖ : A) (𝒜 ℬ Z₀ Y₀ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)),
  ϖ ∣ p → (∃ k, (p : A) ∣ ϖ ^ k) → 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _) →
  (∀ i j, aR p A ϖ ∣ (Z₀.map (mφ p A).R - Z₀ * 𝒜) i j) →
  (∀ i j, aR p A ϖ ∣ (Z₀ * Y₀ - iR p A (tm (pb p)) ^ N • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))) i j) →
  ∃ Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), Z.map (mφ p A).R = Z * 𝒜 ∧
    Z * Y = iR p A (mu1 p) ^ h • (1 : Matrix _ _ _) ∧ ∀ i j, aR p A ϖ ∣ (Z - Z₀) i j
def DworkA : Prop := ∀ (n h : ℕ) (𝒜 ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)), (∀ i j, IsNiceWithCoefficients (𝒜 i j)) →
  𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _) → (∃! X, IsFrobeniusGaugeMatrix 𝒜 X) ∧
  ∀ Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A),
    (∃ x, nF x < 1 ∧ ∀ i j, rB p A (iR p A (tm x)) ∣ Y i j) →
    Y * 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) =
      𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) * Y.map (mφ p A).B → Y = 0
variable {p A} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {o : OE E →ₐ[ℤ_[p]] A}
structure ConnectionDatumProperties (δ : Dat lam o) : Prop where
  near : ∃ κ m, ∀ γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A), (∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j)) →
    ∃ δ' : Dat lam o, δ'.A0 = δ.A0 ∧ δ'.γ.val = γ'
  uq : ∀ δ' : Dat lam o, δ'.A0 = δ.A0 → δ'.γ = δ.γ →
    ∃ (c c' : Matrix (Fin n) (Fin n) A) (k : ℕ), c * c' = (p : A) ^ (2 * k) • (1 : Matrix _ _ _) ∧
      (p : BmaxPlusWithCoefficients p A) ^ k • δ'.P = c.map ((rB p A).comp (aR p A)) * δ.P
  gal : (∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j)) → ∃ H ρ, GalOn δ H ρ
  map : ∀ (A' : Type) [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (o' : OE E →ₐ[ℤ_[p]] A'),
    Coef p A' → x.comp o = o' → ∃ δ' : Dat lam o', Over x δ δ' ∧ ∀ H ρ, GalOn δ H ρ →
      GalOn δ' H fun g => Matrix.GeneralLinearGroup.map x.toRingHom (ρ g)
end
def FrobeniusMatrixLifting : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → FrobeniusMatrixLiftingOver p A
def Dwork : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → DworkA p A
def L5 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (n : ℕ) (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) (δ : Dat lam o), Coef p A → ConnectionDatumProperties δ
def MkDat : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (n : ℕ) (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)),
  Coef p A → IsNiceBreuilKisinFargues 𝒜 → Exact lam o 𝒜 → ∃ δ : Dat lam o, IsDatOf 𝒜 δ

structure AttachedRepresentationLaws : Prop where
  symm : ∀ (n : ℕ) (ρ ρ' : LRep p n), Rel ρ ρ' → Rel ρ' ρ
  ex : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)), FiniteDimensional ℚ_[p] E' → (∃ ρ, IsAttachedToDatum δ ρ) ∧
    (∀ ρ ρ', IsAttachedToDatum δ ρ → IsAttachedToDatum δ ρ' → Rel ρ ρ') ∧ (∀ H ρ, GalOn δ H ρ → IsAttachedToDatum δ (toL ρ)) ∧
    (∀ (δ' : Dat lam (inc h)) (u u' : GL (Fin n) (BdRPlusWithCoefficients p (OE E'))), δ'.A0 = δ.A0 → δ'.γ = δ.γ * u →
      Del lam (inc h) * u.val = u'.val * Del lam (inc h) → ∀ ρ, IsAttachedToDatum δ ρ → IsAttachedToDatum δ' ρ) ∧
    ∀ (δ' : Dat lam (inc h)) (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))),
      (∀ i j, Smooth (fun g => (mσ _ g).B) (c.val i j)) →
      c.val * δ'.A0.val = δ.A0.val * c.val.map (mφ p _).B →
      c.val.map (iota p _) * δ'.γ.val = δ.γ.val → ∀ ρ, IsAttachedToDatum δ ρ → IsAttachedToDatum δ' ρ
  fam : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (lam : Sg E → Fin n → ℕ) (A : Type)
    [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A) (δ : Dat lam S.o) (x y : S.X)
    (δx : Dat lam (inc (S.le x))) (δy : Dat lam (inc (S.le y))), Over (S.pt x) δ δx →
    Over (S.pt y) δ δy → ∀ ρ, IsAttachedToDatum δx ρ → IsAttachedToDatum δy ρ
  ext : ∀ (E E' E'' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (h' : E' ≤ E'') (n : ℕ)
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (δ' : Dat lam (inc (h.trans h'))),
    FiniteDimensional ℚ_[p] E'' → Over (inc h') δ δ' → ∀ ρ, IsAttachedToDatum δ ρ ↔ IsAttachedToDatum δ' ρ

structure CoeffAinfFacts : Prop where
  fin : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → Finite (SpecialFibreComponents E)
  th : ∀ (E : PadicCoeffField p) (σ : Sg E), ∃ f, IsTh σ f
  red_φ : ∀ (E : PadicCoeffField p) (ψ : SpecialFibreComponents E) r, red ψ (coeffTensorMap _ φA r) = red (frobeniusInvComponent ψ) r ^ p
  surj : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → ∀ b : SpecialFibreComponents E → Fl p, ∃ r, Nice r ∧ ∀ ψ, red ψ r = b ψ
  ker : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → ∀ (ϖ : OE E) (r : IntegersTensorAinf E), IsUnif E ϖ →
    ((∀ ψ, red ψ r = 0) ↔ algebraMap _ _ ϖ ∣ r)
  unit : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → ∀ r : IntegersTensorAinf E, (∀ ψ, IsUnit (red ψ r)) → IsUnit r
  nice : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → ∃ S : Subalgebra (OE E) (IntegersTensorAinf E),
    (∀ r, r ∈ S ↔ Nice r) ∧ (∀ r ∈ S, coeffTensorMap _ φA r ∈ S) ∧ (∀ u : (IntegersTensorAinf E)ˣ, u.val ∈ S → u⁻¹.val ∈ S) ∧
    ∀ r ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A), IsNiceWithCoefficients (toR o r)
  niceR : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], ∃ S : Subring (AinfWithCoefficients p A),
    (∀ r, r ∈ S ↔ IsNiceWithCoefficients r) ∧ ∀ a, aR p A a ∈ S
  step : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], Nonempty (XiGeneratorFamily E)
  div : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) σ r, Nice (X.ξ σ * r) → Nice r
  th_surj : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) σ f, IsTh σ f →
    ∀ (a : PadicComplexIntegers₃ p) (b : SpecialFibreComponents E → Fl p), ∃ r, Nice r ∧ f r = a ∧ ∀ ψ, ψ ≠ X.j σ → red ψ r = b ψ
  th_unit : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) σ f r, IsTh σ f →
    ‖f r‖ = 1 → IsUnit (red (X.j σ) r)
  ram : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (m : ℕ), 0 < m →
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (h : E ≤ E') (X' : XiGeneratorFamily E')
      (b : Sg E × Fin m ≃ Sg E'),
      (∀ σ i, (b (σ, i)).comp (IntermediateField.inclusion h) = σ ∧
        (X'.j (b (σ, i))).comp (inc h) = X.j σ) ∧
      (Function.Bijective fun ψ : SpecialFibreComponents E' => ψ.comp (inc h)) ∧
      ∀ σ, Associated (tensorAinfInclusion h (X.ξ σ)) (∏ i, X'.ξ (b (σ, i)))

structure Pts : Prop where
  ex : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ) (st : Fin N → Sg E × ℕ)
    (z : (X.sf n st).Tp (Fl p)), ∃ h, X.Pt st h ∧ tupleReduction X st h = z
  eq : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ) (st : Fin N → Sg E × ℕ)
    h (z : (X.sf n st).Tp (Fl p)), X.Pt st h → (X.sf n st).SameLatticeChain (tupleReduction X st h) z →
    ∃ h' c, X.Pt st h' ∧ tupleReduction X st h' = z ∧ (∀ i j, Nice (c.val i j)) ∧
      X.mat st h' = (c⁻¹ : GL (Fin n) (IntegersTensorAinf E)).val * X.mat st h * c.val.map (coeffTensorMap _ φA)
  dg : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ) (st : Fin N → Sg E × ℕ)
    (w : Sg E → Equiv.Perm (Fin n)) (z : (X.sf n st).Tp (Fl p)),
    (X.sf n st).IsDiagonalChain (fun _ i => w (st i).1) z → ∃ h v, X.Pt st h ∧ tupleReduction X st h = z ∧
      ∀ i, (h i).val = dgT (fun i => w (st i).1) v i
structure Mov : Prop where
  ex : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ) (st : Fin N → Sg E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)), X.Pt st h → (X.sf n st).Sol (tupleReduction X st h) →
    IsNiceBreuilKisinFargues ((X.mat st h).map (algebraMap _ (AinfWithCoefficients p (OE E))))
  fam : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ) (st : Fin N → Sg E × ℕ)
    (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)), X.Pt st h → X.Pt st h' →
    (X.sf n st).IsFamilyEndpoints (tupleReduction X st h) (tupleReduction X st h') →
    ∀ ρ, IsAttachedToMatrix (lamOf n st) (X.mat st h) ρ ↔ IsAttachedToMatrix (lamOf n st) (X.mat st h') ρ
  conj : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (c : GL (Fin n) (IntegersTensorAinf E)), (∀ i j, Nice (c.val i j)) →
    ∀ ρ, IsAttachedToMatrix lam 𝒜 ρ → IsAttachedToMatrix lam (c⁻¹.val * 𝒜 * c.val.map (coeffTensorMap _ φA)) ρ
  ext : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (n : ℕ)
    (lam : Sg E → Fin n → ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) ρ, IsAttachedToMatrix lam 𝒜 ρ →
    IsAttachedToMatrix (fun σ' : Sg E' => lam (σ'.comp (IntermediateField.inclusion h))) (𝒜.map (tensorAinfInclusion h)) ρ
def Start : Prop := ∀ (n h : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → IsIntegralRepOn H ρ →
  (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
  ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (X : XiGeneratorFamily E) (N : ℕ) (st : Fin N → Sg E × ℕ)
    (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)), X.Pt st t ∧ (X.sf n st).Sol (tupleReduction X st t) ∧
    IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ
def End : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ)
  (st : Fin N → Sg E × ℕ) (w : Sg E → Equiv.Perm (Fin n)) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) v ρ,
  X.Pt st h → (X.sf n st).Sol (tupleReduction X st h) → (∀ i, (h i).val = dgT (fun i => w (st i).1) v i) →
  IsAttachedToMatrix (lamOf n st) (X.mat st h) ρ → ∃ χ H, Crys H (dgL χ) ∧ IsIntegralRepOn H (dgL χ) ∧ Rel ρ (dgL χ)
def LocalPotDiagonalizableBounded : Prop := ∀ (n h : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → IsIntegralRepOn H ρ →
  (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
  ∃ χ H', Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ Rel ρ (dgL χ)
def LocalPotDiagonalizable : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → IsIntegralRepOn H ρ →
  ∃ χ H', Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ Rel ρ (dgL χ)

end PadicHodge.T
end
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge
noncomputable section
variable {T T' : Type} [CommRing T] [CommRing T'] {n N : ℕ}

theorem cons_succ' {α : Type} (c : α) (q : Fin (N + 1) → α) (i : Fin (N + 1)) :
    (Fin.cons c q : Fin (N + 2) → α) i.succ = (Fin.cons (q 0) fun i => q i.succ : Fin (N + 1) → α) i := by
  induction i using Fin.cases <;> simp
theorem snoc_succ' {α : Type} (e : α) (q : Fin (N + 1) → α) (i : Fin (N + 1)) :
    (Fin.snoc q e : Fin (N + 2) → α) i.succ = (Fin.snoc (fun i => q i.succ) e : Fin (N + 1) → α) i := by
  induction i using Fin.lastCases with
  | last => simp [Fin.succ_last]
  | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
theorem tup_fin_one_eq_apply_zero (h : Fin 1 → Matrix (Fin n) (Fin n) T) (D) : tup h D = h 0 := by simp [tup]
theorem tupleProduct_succ (h : Fin (N + 2) → Matrix (Fin n) (Fin n) T) (D : Fin (N + 1) → _) :
    tup h D = h 0 * D 0 * tup (fun i => h i.succ) fun i => D i.succ := by
  simp [tup, List.ofFn_succ, Matrix.mul_assoc]
theorem partialDiagonal_map (f : T →+* T') (d : T) (a : ℕ) : (Dm n d a).map f = Dm n (f d) a := by
  rw [Dm, Matrix.diagonal_map (map_zero _), Dm]
  simp [apply_ite f]
theorem tupleProduct_map (f : T →+* T') (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D) :
    (tup h D).map f = tup (fun i => (h i).map f) fun i => (D i).map f := by
  induction N with
  | zero => simp [tup_fin_one_eq_apply_zero]
  | succ N ih => rw [tupleProduct_succ, tupleProduct_succ, Matrix.map_mul, Matrix.map_mul, ih]
theorem tupleProduct_conj (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D) (c e : GL (Fin n) T)
    (q q' : Fin N → GL (Fin n) T) (hq : ∀ i, (q' i).val * D i = D i * (q i).val) :
    tup (fun i => ((Fin.cons c q : Fin (N + 1) → _) i)⁻¹.val * h i *
      ((Fin.snoc q' e : Fin (N + 1) → _) i).val) D = c⁻¹.val * tup h D * e.val := by
  induction N generalizing c with
  | zero => simp [tup_fin_one_eq_apply_zero, Fin.snoc_zero]
  | succ N ih =>
    have := ih (fun i => h i.succ) (fun i => D i.succ) (q 0) (fun i => q i.succ) (fun i => q' i.succ)
      fun i => hq _
    rw [tupleProduct_succ, tupleProduct_succ]
    have e1 : (fun i : Fin (N + 1) => ((Fin.cons c q : Fin (N + 2) → _) i.succ)⁻¹.val * h i.succ *
        ((Fin.snoc q' e : Fin (N + 2) → _) i.succ).val) = fun i =>
        ((Fin.cons (q 0) fun i => q i.succ : Fin (N + 1) → _) i)⁻¹.val * h i.succ *
        ((Fin.snoc (fun i => q' i.succ) e : Fin (N + 1) → _) i).val := by
      funext i
      rw [cons_succ', snoc_succ']
    rw [e1, this, Fin.cons_zero, show (0 : Fin (N + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
      Matrix.mul_assoc _ (q' 0).val, hq]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
theorem partialDiagonal_mul (d d' : T) (a : ℕ) : Dm n (d * d') a = Dm n d a * Dm n d' a := by
  rw [Dm, Dm, Dm, Matrix.diagonal_mul_diagonal]
  congr 1; funext l; split_ifs <;> simp
theorem partialDiagonal_one (a : ℕ) : Dm n (1 : T) a = 1 := by simp [Dm]
def dgU (v : Fin n → Tˣ) : GL (Fin n) T :=
  ⟨Matrix.diagonal fun l => (v l).val, Matrix.diagonal fun l => (v l)⁻¹.val,
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
theorem diagonalUnit_mul (v w : Fin n → Tˣ) : dgU (v * w) = dgU v * dgU w :=
  Units.ext (by simp [dgU, Matrix.diagonal_mul_diagonal])
theorem diagonalUnit_one : dgU (1 : Fin n → Tˣ) = 1 := Units.ext (by simp [dgU])
theorem diagonalUnit_inv (v : Fin n → Tˣ) : dgU v⁻¹ = (dgU v)⁻¹ := Units.ext (by simp [dgU])
theorem permMatrix_map_mul₂ (w w' : Equiv.Perm (Fin n)) : pm T (w * w') = pm T w * pm T w' := by
  ext i j; simp [pm, Matrix.mul_apply]; congr
theorem pm_one : pm T (1 : Equiv.Perm (Fin n)) = 1 := by ext i j; simp [pm, Matrix.one_apply]; congr
theorem permMatrix_map_ringHom (f : T →+* T') (w : Equiv.Perm (Fin n)) : (pm T w).map f = pm T' w := by
  ext i j; simp [pm, apply_ite f]
theorem permMatrix_mul_diagonal (w : Equiv.Perm (Fin n)) (v : Fin n → T) :
    pm T w * Matrix.diagonal v = Matrix.diagonal (fun l => v (w⁻¹ l)) * pm T w := by
  ext i j
  by_cases h : i = w j <;> simp [pm, h]
variable (T) in
def pmU (w : Equiv.Perm (Fin n)) : GL (Fin n) T :=
  ⟨pm T w, pm T w⁻¹, by rw [← permMatrix_map_mul₂, mul_inv_cancel, pm_one], by rw [← permMatrix_map_mul₂, inv_mul_cancel, pm_one]⟩
theorem permUnit_mul_diagonalUnit (w : Equiv.Perm (Fin n)) (v : Fin n → Tˣ) :
    pmU T w * dgU v = dgU (fun l => v (w⁻¹ l)) * pmU T w := Units.ext (permMatrix_mul_diagonal w _)
theorem diagonalUnit_mul_partialDiagonal_comm (v : Fin n → Tˣ) (d : T) (a) : (dgU v).val * Dm n d a = Dm n d a * (dgU v).val := by
  simp [dgU, Dm, Matrix.diagonal_mul_diagonal, mul_comm]

theorem mono_aux (m : Fin (N + 1) → Equiv.Perm (Fin n)) (v : Fin (N + 1) → Fin n → Tˣ) (c : Fin n → Tˣ) :
    ∃ (q : Fin N → Fin n → Tˣ) (u : Fin n → Tˣ), ∀ i,
      ((Fin.cons (dgU c) fun i => dgU (q i) : Fin (N + 1) → _) i)⁻¹ * (dgU (v i) * pmU T (m i)) *
        (Fin.snoc (fun i => dgU (q i)) 1 : Fin (N + 1) → _) i =
      pmU T (m i) * if i = Fin.last N then dgU u else 1 := by
  have k : ∀ (w : Equiv.Perm (Fin n)) (x : Fin n → Tˣ), dgU x * pmU T w = pmU T w * dgU fun l => x (w l) :=
    fun w x => by rw [permUnit_mul_diagonalUnit]; simp
  induction N generalizing c with
  | zero =>
    refine ⟨Fin.elim0, fun l => (c⁻¹ * v 0) (m 0 l), fun i => ?_⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [if_pos (show (0 : Fin (0 + 1)) = Fin.last 0 from rfl), ← k, diagonalUnit_mul, diagonalUnit_inv]
    simp [Fin.snoc_zero, mul_assoc]
  | succ N ih =>
    obtain ⟨q, u, hq⟩ := ih (fun i => m i.succ) (fun i => v i.succ) (fun l => (c⁻¹ * v 0) (m 0 l))⁻¹
    refine ⟨Fin.cons (fun l => (c⁻¹ * v 0) (m 0 l))⁻¹ q, u, fun i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, if_neg (Fin.last_pos.ne), show (0 : Fin (N + 2)) = Fin.castSucc 0 from rfl,
        Fin.snoc_castSucc, Fin.cons_zero, ← mul_assoc, ← diagonalUnit_inv, ← diagonalUnit_mul, k, diagonalUnit_inv]
      simp
    | succ i =>
      have := hq i
      rw [cons_succ', snoc_succ', ← Fin.succ_last]
      simpa only [Fin.succ_inj, Fin.cons_zero, Fin.cons_succ] using this

namespace SpecialFibreDatum
variable {V : Type} [CommRing V] [IsDomain V] (S : SpecialFibreDatum V n N)
theorem SameLatticeChain.sol {h h' : S.Tp V} (e : S.SameLatticeChain h h') (s : S.Sol h) : S.Sol h' := by
  obtain ⟨c, q, q', h1, h2⟩ := e
  obtain ⟨g, hg⟩ := s
  refine ⟨fun ψ => g ψ * Matrix.GeneralLinearGroup.map (algebraMap _ _) (c ψ), fun ψ => ?_⟩
  have : S.mat h' ψ = (c ψ)⁻¹.val * S.mat h ψ * (c (S.prev ψ)).val.map S.φ := by
    refine Eq.trans ?_ (tupleProduct_conj (fun i => (h ψ i).val) _ (c ψ)
      (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) (q ψ) (q' ψ) (h1 ψ))
    simp only [mat, h2, Units.val_mul]
  rw [this, Units.val_mul, Units.val_mul, Matrix.map_mul, hg, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc]
  have e1 : (Matrix.GeneralLinearGroup.map (algebraMap V (FractionRing V)) (c ψ)).val *
      (c ψ)⁻¹.val.map (algebraMap _ _) = 1 :=
    (Matrix.GeneralLinearGroup.map (algebraMap V (FractionRing V)) (c ψ)).mul_inv
  rw [e1, Matrix.one_mul]
  congr 1
  ext i j
  simp [φF, IsFractionRing.map]
theorem isFamilyEndpoints_refl {h : S.Tp V} (s : S.Sol h) : S.IsFamilyEndpoints h h := by
  obtain ⟨g, hg⟩ := s
  refine ⟨fun ψ i => Matrix.GeneralLinearGroup.map C (h ψ i),
    ⟨fun ψ => Matrix.GeneralLinearGroup.map C (g ψ), fun ψ => ?_⟩, fun ψ i => ⟨?_, ?_⟩⟩
  · have e : S.familyFrobeniusMatrix (fun ψ i => Matrix.GeneralLinearGroup.map C (h ψ i)) ψ = (S.mat h ψ).map C := by
      rw [mat, tupleProduct_map]; simp only [partialDiagonal_map]; rfl
    have := congrArg (·.map (C : _ →+* (FractionRing V)[X])) (hg ψ)
    simp only [Matrix.map_mul] at this
    rw [e]
    convert this using 1
    · ext1 i j; simp
    · congr 1; ext1 i j; simp
  · ext1 i j; simp
  · ext1 i j; simp
theorem mono_eq (w : S.J → Fin N → Equiv.Perm (Fin n)) (h : S.Tp V)
    (e : ∀ ψ i, ∃ v : Fin n → Vˣ, h ψ i = dgU v * pmU V (((Fin.cons 1 (w ψ) : Fin (N + 1) → _) i)⁻¹ *
      (Fin.snoc (w ψ) 1 : Fin (N + 1) → _) i)) : ∃ h', S.IsDiagonalChain w h' ∧ S.SameLatticeChain h h' := by
  choose v hv using e
  choose q u hq using fun ψ => mono_aux (fun i => ((Fin.cons 1 (w ψ) : Fin (N + 1) → _) i)⁻¹ *
      (Fin.snoc (w ψ) 1 : Fin (N + 1) → _) i) (v ψ) 1
  refine ⟨fun ψ i => _, ⟨fun ψ l => (u ψ l).val, fun ψ i => ?_⟩, fun _ => 1, fun ψ i => dgU (q ψ i),
    fun ψ i => dgU (q ψ i), fun ψ i => diagonalUnit_mul_partialDiagonal_comm _ _ _, fun ψ i => rfl⟩
  have := hq ψ i
  rw [diagonalUnit_one, ← hv] at this
  simp only [map_one]
  rw [this, dgT, ← permMatrix_map_mul₂]
  split_ifs <;> rfl
end SpecialFibreDatum

theorem tup_subdivision_eq_tup_Dm_prod (m : ℕ) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (d : Fin N → Fin (m + 1) → T)
    (a : Fin N → ℕ) :
    tup (Fin.cons (h 0) fun k : Fin (N * (m + 1)) => if k.modNat = Fin.last m then h k.divNat.succ else 1)
      (fun k => Dm n (d k.divNat k.modNat) (a k.divNat)) = tup h fun i => Dm n (∏ c, d i c) (a i) := by
  simp only [tup, Fin.cons_zero, Fin.cons_succ]
  congr 1
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  have e1 : ∀ (j : Fin (m + 1)) hj, (⟨i * (m + 1) + j, hj⟩ : Fin (N * (m + 1))).divNat = i := fun j _ =>
    Fin.ext (by simp [Fin.divNat, Nat.add_div, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2, Nat.lt_succ_iff.1 j.2])
  have e2 : ∀ (j : Fin (m + 1)) hj, (⟨i * (m + 1) + j, hj⟩ : Fin (N * (m + 1))).modNat = j := fun j _ =>
    Fin.ext (by simp [Fin.modNat, Nat.mod_eq_of_lt j.2])
  simp only [Function.comp_apply, e1, e2]
  rw [List.ofFn_succ', List.prod_concat, Fin.prod_univ_castSucc, partialDiagonal_mul, Matrix.mul_assoc, if_pos rfl]
  congr 1
  simp only [Fin.castSucc_ne_last, if_false, Matrix.mul_one]
  let f : T →* Matrix (Fin n) (Fin n) T := ⟨⟨fun x => Dm n x (a i), partialDiagonal_one _⟩, fun x y => partialDiagonal_mul x y _⟩
  rw [← List.prod_ofFn]
  exact ((map_list_prod f _).trans (by rw [List.map_ofFn]; rfl)).symm
end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem isUnit_p_bmaxPlus : IsUnit (p : BmaxPlusWithCoefficients p A) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p A) (p : AmaxWithCoefficients p A)
variable (p A) in
def primeUnitBmaxPlus : (BmaxPlusWithCoefficients p A)ˣ := isUnit_p_bmaxPlus.unit
theorem unit_p_val_bmaxPlus : (primeUnitBmaxPlus p A : BmaxPlusWithCoefficients p A) = p := rfl
def ιH (hD : T.DeRhamRingEmbedding p A) : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A := hD.iota.choose
theorem ιH_eq (hD : T.DeRhamRingEmbedding p A) : ⇑(ιH hD) = iota p A := hD.iota.choose_spec.2
theorem deRhamEmbedding_toBmax (hD : T.DeRhamRingEmbedding p A) (r) : ιH hD (rB p A r) = coeffAinfToBdRPlus p A r := hD.iota.choose_spec.1.1 r
def pV (hD : T.DeRhamRingEmbedding p A) : (BdRPlusWithCoefficients p A)ˣ := Units.map (ιH hD).toMonoidHom (primeUnitBmaxPlus p A)
theorem coe_pV_eq_natCast (hD : T.DeRhamRingEmbedding p A) : (pV hD : BdRPlusWithCoefficients p A) = p := map_natCast (ιH hD) p
theorem ι_zpow (hD : T.DeRhamRingEmbedding p A) (a : ℤ) : ιH hD ((primeUnitBmaxPlus p A ^ a : _ˣ) : BmaxPlusWithCoefficients p A) = (pV hD ^ a : _ˣ) := by
  rw [pV, ← map_zpow]; rfl
variable (p A) in
def FB (a : ℤ) : AddSubgroup (BmaxPlusWithCoefficients p A) where
  carrier := {x | ∃ z : AmaxWithCoefficients p A, x = (primeUnitBmaxPlus p A ^ a : _ˣ) * algebraMap _ _ z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by rw [map_add, mul_add]⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, by simp⟩
def PrimeXiPowerSubgroup (hD : T.DeRhamRingEmbedding p A) (κ : ℕ) (a : ℤ) : AddSubgroup (BdRPlusWithCoefficients p A) where
  carrier := {y | ∃ r d, y = (pV hD ^ a : _ˣ) * coeffAinfToBdRPlus p A r + xiD p A ^ κ * d}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, d, rfl⟩ ⟨y, e, rfl⟩; exact ⟨x + y, d + e, by rw [map_add]; ring⟩
  neg_mem' := by rintro _ ⟨x, d, rfl⟩; exact ⟨-x, -d, by rw [map_neg]; ring⟩
theorem mem_FB_natCast_iff_SmB (m : ℕ) (x) : x ∈ FB p A m ↔ IsPowMultipleOfAmax p A m x := by
  simp [FB, IsPowMultipleOfAmax, unit_p_val_bmaxPlus]
theorem mem_GD_natCast_iff_SmD (hD : T.DeRhamRingEmbedding p A) (κ m : ℕ) (x) : x ∈ PrimeXiPowerSubgroup hD κ m ↔ IsSmallInDeRham p A κ m x := by
  simp [PrimeXiPowerSubgroup, IsSmallInDeRham, coe_pV_eq_natCast]
theorem pU_zpow_mul_mem_FB_add_iff (a b : ℤ) (x : BmaxPlusWithCoefficients p A) : (primeUnitBmaxPlus p A ^ b : _ˣ) * x ∈ FB p A (b + a) ↔ x ∈ FB p A a := by
  refine exists_congr fun z => ?_
  rw [zpow_add, Units.val_mul, mul_assoc, Units.mul_right_inj]
theorem pV_zpow_mul_mem_GD_add_iff (hD : T.DeRhamRingEmbedding p A) (κ) (a b : ℤ) (x : BdRPlusWithCoefficients p A) :
    (pV hD ^ b : _ˣ) * x ∈ PrimeXiPowerSubgroup hD κ (b + a) ↔ x ∈ PrimeXiPowerSubgroup hD κ a := by
  constructor
  · rintro ⟨r, d, e⟩
    refine ⟨r, (pV hD ^ b)⁻¹.val * d, (Units.mul_right_inj (pV hD ^ b)).1 ?_⟩
    rw [e, zpow_add, Units.val_mul, mul_add, mul_left_comm _ (xiD p A ^ κ), Units.mul_inv_cancel_left,
      mul_assoc]
  · rintro ⟨r, d, rfl⟩
    exact ⟨r, (pV hD ^ b).val * d, by rw [zpow_add, Units.val_mul]; ring⟩
theorem FB_le_FB_of_le {a b : ℤ} (h : a ≤ b) : FB p A b ≤ FB p A a := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact ⟨p ^ k * z, by simp [zpow_add, unit_p_val_bmaxPlus, mul_assoc]⟩
theorem mul_mem_scaledAmaxLattice {a b : ℤ} {x y} (hx : x ∈ FB p A a) (hy : y ∈ FB p A b) : x * y ∈ FB p A (a + b) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z * w, by rw [zpow_add, Units.val_mul, map_mul]; ring⟩
theorem algebraMap_mem_FB_zero (z : AmaxWithCoefficients p A) : algebraMap _ _ z ∈ FB p A 0 := ⟨z, by simp⟩
theorem exists_mem_FB (x : BmaxPlusWithCoefficients p A) : ∃ a, x ∈ FB p A a := by
  obtain ⟨⟨z, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p A)) x
  refine ⟨-k, (pU_zpow_mul_mem_FB_add_iff _ k _).1 ⟨z, ?_⟩⟩
  simpa [unit_p_val_bmaxPlus, mul_comm] using e
theorem map_mem_FB_of_mem_FB {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') {a x}
    (h : x ∈ FB p A a) : m.B x ∈ FB p A' a := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨m.M z, ?_⟩
  rw [map_mul, Mor.B_alg]
  congr 1
  have : Units.map m.B.toMonoidHom (primeUnitBmaxPlus p A) = primeUnitBmaxPlus p A' := Units.ext (map_natCast m.B p)
  rw [← this, ← map_zpow]; rfl
theorem M_inj (hM : T.AmaxCoefficientProperties p A) : Function.Injective (algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A)) :=
  IsLocalization.injective _ (M := Submonoid.powers (p : AmaxWithCoefficients p A)) (by
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_left.2 hM.tf) k)
theorem algebraMap_mem_FB_iff_pow_dvd (hM : T.AmaxCoefficientProperties p A) (k : ℕ) (z : AmaxWithCoefficients p A) :
    algebraMap _ _ z ∈ FB p A k ↔ (p : AmaxWithCoefficients p A) ^ k ∣ z := by
  rw [mem_FB_natCast_iff_SmB]
  exact exists_congr fun w => by
    rw [← (M_inj hM).eq_iff, map_mul, map_pow, map_natCast]
theorem eq_zero_of_forall_mem_FB_add (hM : T.AmaxCoefficientProperties p A) (a : ℤ) (x) (h : ∀ k : ℕ, x ∈ FB p A (a + k)) : x = 0 := by
  obtain ⟨z, hz⟩ := h 0
  simp only [Nat.cast_zero, add_zero] at hz
  have : z = 0 := hM.complete.toIsHausdorff.haus z fun k => by
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, ← algebraMap_mem_FB_iff_pow_dvd hM,
      ← pU_zpow_mul_mem_FB_add_iff _ a, ← hz]
    exact h k
  simp [hz, this]
theorem exists_limit_of_sub_mem_FB_add (hM : T.AmaxCoefficientProperties p A) (a : ℤ) (f : ℕ → BmaxPlusWithCoefficients p A)
    (h : ∀ k : ℕ, f (k + 1) - f k ∈ FB p A (a + k)) : ∃ L, ∀ k : ℕ, L - f k ∈ FB p A (a + k) := by
  have h0 : ∀ k, f k - f 0 ∈ FB p A a := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simpa using add_mem (FB_le_FB_of_le (by omega) (h k)) ih
  choose z hz using h0
  obtain ⟨L, hL⟩ := hM.complete.toIsPrecomplete.prec (f := z) (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      ← algebraMap_mem_FB_iff_pow_dvd hM, ← pU_zpow_mul_mem_FB_add_iff _ a, map_sub, mul_sub, ← hz, ← hz]
    induction hmn with
    | refl => simp
    | @step k hk ih =>
      have hk' : m ≤ k := hk
      simpa using sub_mem ih (FB_le_FB_of_le (show a + (m : ℤ) ≤ a + (k : ℕ) by omega) (h k)))
  refine ⟨f 0 + (primeUnitBmaxPlus p A ^ a : _ˣ) * algebraMap _ _ L, fun k => ?_⟩
  have := hL k
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
    ← algebraMap_mem_FB_iff_pow_dvd hM, ← pU_zpow_mul_mem_FB_add_iff _ a, map_sub, mul_sub, ← hz] at this
  convert neg_mem this using 1
  ring
theorem GD_le_GD_of_le_of_le (hD : T.DeRhamRingEmbedding p A) {κ κ' : ℕ} {a b : ℤ} (h : κ ≤ κ') (h' : a ≤ b) :
    PrimeXiPowerSubgroup hD κ' b ≤ PrimeXiPowerSubgroup hD κ a := by
  rintro _ ⟨r, d, rfl⟩
  obtain ⟨k, rfl⟩ := Int.le.dest h'
  obtain ⟨j, rfl⟩ := Nat.le.dest h
  exact ⟨p ^ k * r, xiD p A ^ j * d, by simp [zpow_add, coe_pV_eq_natCast, mul_assoc, pow_add]⟩
theorem mul_mem_deRhamLattice (hD : T.DeRhamRingEmbedding p A) {κ} {a b : ℤ} {x y} (hx : x ∈ PrimeXiPowerSubgroup hD κ a) (hy : y ∈ PrimeXiPowerSubgroup hD κ b) :
    x * y ∈ PrimeXiPowerSubgroup hD κ (a + b) := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨s, e, rfl⟩ := hy
  exact ⟨r * s, d * ((pV hD ^ b : _ˣ) * coeffAinfToBdRPlus p A s + xiD p A ^ κ * e) + (pV hD ^ a : _ˣ) * coeffAinfToBdRPlus p A r * e,
    by rw [zpow_add, Units.val_mul, map_mul]; ring⟩
theorem int_pow (hD : T.DeRhamRingEmbedding p A) (h : ℕ) (r) (e : xiD p A ^ h ∣ coeffAinfToBdRPlus p A r) : iR p A (xi p) ^ h ∣ r := by
  induction h generalizing r with
  | zero => simp
  | succ h ih =>
    obtain ⟨r', rfl⟩ := hD.int r ((dvd_pow_self _ h.succ_ne_zero).trans e)
    rw [pow_succ', map_mul] at e
    rw [pow_succ']
    obtain ⟨d, hd⟩ := e
    exact mul_dvd_mul_left _ (ih r' ⟨d, (mul_cancel_left_mem_nonZeroDivisors hD.nzd).1
      (hd.trans (mul_assoc _ _ _))⟩)

def ab (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A) : Ab (BmaxPlusWithCoefficients p A) (BdRPlusWithCoefficients p A) where
  π := p
  ι := ιH hD
  φ := (mφ p A).B
  ξ := xiD p A
  F := FB p A
  G := PrimeXiPowerSubgroup hD
  Fmono := FB_le_FB_of_le
  Gmono := GD_le_GD_of_le_of_le hD
  Filtration_mul_mem := mul_mem_deRhamLattice hD
  Gxi κ a d := ⟨0, d, by simp⟩
  φF := map_mem_FB_of_mem_FB _
  πF h := by simpa using mul_mem_scaledAmaxLattice (algebraMap_mem_FB_zero (p : AmaxWithCoefficients p A)) h
  complete := exists_limit_of_sub_mem_FB_add hM
  sepB := eq_zero_of_forall_mem_FB_add hM
  iota κ a x h := by
    have h1 : (primeUnitBmaxPlus p A ^ (κ - a) : _ˣ) * x ∈ FB p A κ := by
      simpa using (pU_zpow_mul_mem_FB_add_iff a (κ - a) x).2 h
    have h2 := (mem_GD_natCast_iff_SmD hD κ 0 _).2 (hD.iota.choose_spec.1.2 κ _ ((mem_FB_natCast_iff_SmB _ _).1 h1))
    change ιH hD _ ∈ _ at h2
    rw [map_mul, ι_zpow] at h2
    exact (pV_zpow_mul_mem_GD_add_iff hD κ _ (κ - a) _).1 (by simpa using h2)
  bdd κ y := by
    obtain ⟨c, hc⟩ := hD.bdd κ y
    refine ⟨-c, (pV_zpow_mul_mem_GD_add_iff hD κ _ c _).1 ?_⟩
    simpa [coe_pV_eq_natCast] using (mem_GD_natCast_iff_SmD hD κ 0 _).2 hc
  sep κ a y h := by
    have := hD.sep κ ((pV hD ^ (-a) : _ˣ) * y) fun m => (mem_GD_natCast_iff_SmD hD κ m _).1 (by
      simpa using (pV_zpow_mul_mem_GD_add_iff hD κ _ (-a) y).2 (h m))
    exact (Units.dvd_mul_left).1 this
  div h a z := by
    rintro ⟨r, d, e⟩
    obtain ⟨r', rfl⟩ := int_pow hD h r ((Units.dvd_mul_left (u := pV hD ^ a)).1
      ⟨z - xiD p A ^ h * d, by rw [mul_sub, e]; ring⟩)
    refine ⟨r', d, (mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd h)).1 ?_⟩
    rw [e, map_mul, map_pow]
    change _ * (xiD p A ^ h * _) + _ = _
    ring
  fs1 h := by
    obtain ⟨c, hc⟩ := hF.fs1 h
    refine ⟨c, ?_⟩
    rintro a _ ⟨r, d, rfl⟩
    obtain ⟨x, h1, h2, e, he⟩ := hc r
    refine ⟨(primeUnitBmaxPlus p A ^ a : _ˣ) * x, (pU_zpow_mul_mem_FB_add_iff (-c) a x).2 ((pU_zpow_mul_mem_FB_add_iff _ c _).1 ?_), ?_,
      ⟨(pV hD ^ a : _ˣ) * e - d, ?_⟩⟩
    · simpa [unit_p_val_bmaxPlus] using (mem_FB_natCast_iff_SmB 0 _).2 h1
    · have : Units.map (mφ p A).B.toMonoidHom (primeUnitBmaxPlus p A) = primeUnitBmaxPlus p A :=
        Units.ext (map_natCast (mφ p A).B p)
      have h3 : (mφ p A).B ((primeUnitBmaxPlus p A ^ a : _ˣ) : BmaxPlusWithCoefficients p A) = (primeUnitBmaxPlus p A ^ a : _ˣ) := by
        conv_rhs => rw [← this, ← map_zpow]
        rfl
      rw [map_mul, h2, h3]; ring
    · rw [map_mul, ι_zpow, ιH_eq]
      linear_combination ((pV hD ^ a : _ˣ) : BdRPlusWithCoefficients p A) * he
end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
section
variable {T : Type} [CommRing T] {n : ℕ}
theorem smul_cancel {s : T} (hs : s ∈ nonZeroDivisors T) {X Y : Matrix (Fin n) (Fin n) T}
    (h : s • X = s • Y) : X = Y := Matrix.ext fun i j =>
  (mul_cancel_left_mem_nonZeroDivisors hs).1 (congrFun (congrFun h i) j)
theorem mul_comm_of_smul {s : T} (hs : s ∈ nonZeroDivisors T) {X Y : Matrix (Fin n) (Fin n) T}
    (h : X * Y = s • 1) : Y * X = s • 1 := by
  have hd : X.det ∈ nonZeroDivisors T := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact (mul_mem_nonZeroDivisors.1 (this ▸ pow_mem hs _)).1
  apply smul_cancel hd
  have : X.adjugate * (X * Y * X) = X.adjugate * (X * (s • 1)) := by rw [h]; simp
  rwa [Matrix.mul_assoc X, ← Matrix.mul_assoc, ← Matrix.mul_assoc X.adjugate X (s • 1),
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
theorem right_cancel {s : T} (hs : s ∈ nonZeroDivisors T) {P Q X Y : Matrix (Fin n) (Fin n) T}
    (h : P * Q = s • 1) (e : X * P = Y * P) : X = Y := by
  apply smul_cancel hs
  have := congrArg (· * Q) e
  simpa [Matrix.mul_assoc, h] using this
theorem idem_mul {ι : Type} [Fintype ι] {e : ι → T} (he : CompleteOrthogonalIdempotents e)
    (a b : ι → T) : (∑ i, e i * a i) * ∑ i, e i * b i = ∑ i, e i * (a i * b i) := by
  classical
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · linear_combination a i * b i * (he.idem i).eq
  · linear_combination a i * b j * he.ortho hj.symm
theorem map_smul_one {T' : Type} [CommRing T'] (f : T →+* T') (s : T)
    (X : Matrix (Fin n) (Fin n) T) : (s • X).map f = f s • X.map f :=
  Matrix.ext fun _ _ => map_mul f _ _
end

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem Del_compl (hC : T.Cmp p) (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) :
    ∃ (h : ℕ) (Δ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)), 0 < h ∧ Del lam o * Δ' = xiD p A ^ h • 1 ∧
      Δ' * Del lam o = xiD p A ^ h • 1 := by
  obtain ⟨h, hh⟩ := (Set.finite_range fun x : Sg E × Fin n => lam x.1 x.2).bddAbove
  have he := (hC.idem E).1.map (xD o)
  have key : ∀ l, (∑ σ, xD o (eS E σ) * xiD p A ^ lam σ l) *
      ∑ σ, xD o (eS E σ) * xiD p A ^ (h + 1 - lam σ l) = xiD p A ^ (h + 1) := fun l => by
    refine (idem_mul he _ _).trans ?_
    rw [← one_mul (xiD p A ^ (h + 1)), ← he.complete, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : lam σ l ≤ h := hh ⟨(σ, l), rfl⟩
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  refine ⟨h + 1, Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * xiD p A ^ (h + 1 - lam σ l),
    h.succ_pos, ?_, ?_⟩ <;>
  · rw [Del, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1; funext l
    first | simpa using key l | simpa [mul_comm] using key l

theorem exists_p_pow_smul_eq_t_pow_smul_matrix (hF : T.FundamentalExactSequence p A) (j : ℕ) (W : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (h1 : W.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ j • W) (V) (h2 : W.map (iota p A) = xiD p A ^ j • V) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ a : Matrix (Fin n) (Fin n) A,
      (p : BmaxPlusWithCoefficients p A) ^ k • W = tB p A ^ j • a.map ((rB p A).comp (aR p A)) := by
  choose a c h using fun i l => hF.fs2 j (W i l) (congrFun (congrFun h1 i) l)
    ⟨V i l, congrFun (congrFun h2 i) l⟩
  obtain ⟨k₀, hk⟩ := (Set.finite_range fun x : Fin n × Fin n => c x.1 x.2).bddAbove
  refine ⟨k₀, fun k hk' => ⟨Matrix.of fun i l => p ^ (k - c i l) * a i l, Matrix.ext fun i l => ?_⟩⟩
  have : c i l ≤ k₀ := hk ⟨(i, l), rfl⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
    map_natCast, RingHom.comp_apply]
  rw [mul_left_comm, ← h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem exists_eq_t_pow_smul (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A) (k : ℕ)
    (W : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (C : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (h1 : W.map (mφ p A).B = W * C.val) (V) (h2 : W.map (ιH hD) = xiD p A ^ k • V) :
    ∃ W', W = tB p A ^ k • W' := by
  induction k generalizing W C V with
  | zero => exact ⟨W, by simp⟩
  | succ k ih =>
    have it : ∀ m, ∃ X, W.map ((mφ p A).B^[m]) = W * X := fun m => by
      induction m with
      | zero => exact ⟨1, by simp⟩
      | succ m ih =>
        obtain ⟨X, hX⟩ := ih
        exact ⟨C.val * X.map (mφ p A).B, by
          rw [Function.iterate_succ', ← Matrix.map_map, hX, Matrix.map_mul, h1, Matrix.mul_assoc]⟩
    choose w hw using fun i l => hF.fs4 (W i l) fun m => by
      obtain ⟨X, hX⟩ := it (m + 1)
      have := congrArg (·.map (ιH hD)) hX
      simp only [Matrix.map_mul, h2, Matrix.smul_mul] at this
      have := congrFun (congrFun this i) l
      rw [← ιH_eq hD]
      exact Dvd.intro _ (by rw [pow_succ', Matrix.smul_apply, smul_eq_mul, mul_assoc] at this
                            exact this.symm)
    have e : W = tB p A • (Matrix.of w * C⁻¹.val) := by
      have : W * C.val = tB p A • Matrix.of w := h1 ▸ Matrix.ext hw
      rw [← Matrix.smul_mul, ← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    generalize Matrix.of w * C⁻¹.val = W₁ at e
    subst e
    obtain ⟨u, hu⟩ := hD.iota_t
    rw [← ιH_eq hD] at hu
    obtain ⟨W', rfl⟩ := ih W₁ (Units.map (algebraMap (BmaxPlusWithCoefficients p A) _).toMonoidHom (primeUnitBmaxPlus p A)⁻¹ * C) (by
        apply smul_cancel (mul_mem (primeUnitBmaxPlus p A).isUnit.mem_nonZeroDivisors hM.t_nzd)
        rw [map_smul_one, hM.t_phi] at h1
        rw [unit_p_val_bmaxPlus, h1]
        simp [Algebra.algebraMap_eq_smul_one, smul_smul, ← unit_p_val_bmaxPlus, mul_right_comm])
      (u.val • V) (by
        apply smul_cancel (mul_mem hD.nzd u⁻¹.isUnit.mem_nonZeroDivisors)
        rw [map_smul_one] at h2
        rw [smul_smul, smul_smul, ← hu, Units.mul_inv_cancel_right, h2, hu]
        congr 1
        rw [mul_right_comm _ _ u.val, hu, pow_succ'])
    exact ⟨W', by rw [smul_smul, pow_succ']⟩

namespace Dat
variable (δ : Dat lam o)
theorem datumQ_mul_datumP_eq_t_pow_smul_one (hM : T.AmaxCoefficientProperties p A) : δ.Q * δ.P = tB p A ^ δ.c • 1 :=
  mul_comm_of_smul (pow_mem hM.t_nzd _) δ.PQ
theorem mul_map_frobenius_eq_p_pow_smul (hM : T.AmaxCoefficientProperties p A) : δ.A0.val * δ.Q.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ δ.c • δ.Q := by
  have h := congrArg (·.map (mφ p A).B) δ.PQ
  simp only [Matrix.map_mul, δ.phi, map_smul_one, map_pow, hM.t_phi,
    Matrix.map_one _ (map_zero _) (map_one _)] at h
  apply smul_cancel (pow_mem hM.t_nzd δ.c)
  have := congrArg (δ.Q * ·) h
  simp only [← Matrix.mul_assoc, δ.datumQ_mul_datumP_eq_t_pow_smul_one hM, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at this
  rw [this, smul_smul, mul_pow, mul_comm]
theorem lat' (hD : T.DeRhamRingEmbedding p A) : δ.P.map (ιH hD) = δ.M.val * Del lam o * δ.γ⁻¹.val := by
  rw [← δ.lat, ιH_eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
theorem mul_map_deRham_eq_t_pow_smul_for_lattice (hD : T.DeRhamRingEmbedding p A) :
    Del lam o * δ.γ⁻¹.val * δ.Q.map (ιH hD) = ιH hD (tB p A) ^ δ.c • δ.M⁻¹.val := by
  have h := congrArg (fun X => δ.M⁻¹.val * X.map (ιH hD)) δ.PQ
  simp only [Matrix.map_mul, δ.lat' hD, map_smul_one, map_pow,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.mul_one] at h
  rw [← h]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem uq0 (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A) (δ' : Dat lam o)
    (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ c : Matrix (Fin n) (Fin n) A,
      (p : BmaxPlusWithCoefficients p A) ^ k • δ'.P = c.map ((rB p A).comp (aR p A)) * δ.P := by
  obtain ⟨u, hu⟩ := hD.iota_t.symm
  obtain ⟨k₀, hk⟩ := exists_p_pow_smul_eq_t_pow_smul_matrix hF δ.c (δ'.P * δ.Q) (by
      rw [Matrix.map_mul, δ'.phi, h1, Matrix.mul_assoc, δ.mul_map_frobenius_eq_p_pow_smul hM, Matrix.mul_smul])
    (u.val ^ δ.c • (δ'.M.val * δ.M⁻¹.val)) (by
      rw [← ιH_eq hD, Matrix.map_mul, δ'.lat' hD, h2, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Del lam o), δ.mul_map_deRham_eq_t_pow_smul_for_lattice hD, Matrix.mul_smul, smul_smul, ← mul_pow, hu, ιH_eq])
  refine ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨a, ha⟩ := hk k hk'
  refine ⟨a, smul_cancel (pow_mem hM.t_nzd δ.c) ?_⟩
  rw [← Matrix.smul_mul, ← ha, Matrix.smul_mul, Matrix.mul_assoc, δ.datumQ_mul_datumP_eq_t_pow_smul_one hM, Matrix.mul_smul,
    Matrix.mul_one, smul_comm]

theorem uq (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A) (δ' : Dat lam o)
    (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ) :
    ∃ (c c' : Matrix (Fin n) (Fin n) A) (k : ℕ), c * c' = (p : A) ^ (2 * k) • (1 : Matrix _ _ _) ∧
      (p : BmaxPlusWithCoefficients p A) ^ k • δ'.P = c.map ((rB p A).comp (aR p A)) * δ.P := by
  obtain ⟨k₁, a1⟩ := δ.uq0 hM hD hF δ' h1 h2
  obtain ⟨k₂, a2⟩ := δ'.uq0 hM hD hF δ h1.symm h2.symm
  obtain ⟨c, e1⟩ := a1 (max k₁ k₂) (le_max_left _ _)
  obtain ⟨c', e2⟩ := a2 (max k₁ k₂) (le_max_right _ _)
  refine ⟨c, c', _, ?_, e1⟩
  apply Matrix.map_injective (f := (rB p A).comp (aR p A)) (hM.inj.comp hc.inj)
  refine right_cancel (pow_mem hM.t_nzd _) δ'.PQ ?_
  simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast,
    Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.mul_assoc, ← e2, Matrix.mul_smul, ← e1, smul_smul, ← pow_add, two_mul,
    Matrix.smul_mul, Matrix.one_mul]
end Dat
end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem scalarUnit_mul_val {T : Type} [CommRing T] (u : Tˣ) (X : GL (Fin n) T) :
    (Units.map (algebraMap T (Matrix (Fin n) (Fin n) T)).toMonoidHom u * X).val = u.val • X.val :=
  (Algebra.smul_def u.val X.val).symm
theorem isUnit_one_add_p (hA : Coef p A) (a : A) : IsUnit (1 + p * a) := by
  have := hA.2
  have h := IsAdicComplete.le_jacobson_bot (span {(p : A)}) (mem_span_singleton_self _)
  simpa [add_comm, mul_comm] using Ideal.mem_jacobson_bot.1 h a

theorem det_add_sub {T : Type} [CommRing T] (I : Ideal T) (X Y : Matrix (Fin n) (Fin n) T)
    (h : ∀ i j, Y i j ∈ I) : (X + Y).det - X.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (h i j)]

theorem det_near (s : BmaxPlusWithCoefficients p A) (b : ℤ) (hs : s ∈ FB p A b) (m : ℤ) (hm : 0 ≤ m)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (hN : ∀ i j, N i j ∈ FB p A (b + m)) :
    (s • (1 : Matrix _ _ _) + N).det - s ^ n ∈ FB p A (n * b + m) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨z, rfl⟩ := hs
  choose w hw using hN
  have e : ((primeUnitBmaxPlus p A ^ b : _ˣ) * algebraMap _ _ z : BmaxPlusWithCoefficients p A) • (1 : Matrix _ _ _) + N =
      ((primeUnitBmaxPlus p A ^ b : _ˣ) : BmaxPlusWithCoefficients p A) • (z • (1 : Matrix _ _ _) + (p : AmaxWithCoefficients p A) ^ m • Matrix.of w).map
        (algebraMap _ _) := by
    ext i j
    by_cases h : i = j <;> simp [hw, h, zpow_add, unit_p_val_bmaxPlus, mul_add, mul_assoc]
  obtain ⟨v, hv⟩ := mem_span_singleton'.1 (det_add_sub (span {(p : AmaxWithCoefficients p A) ^ m}) (z • 1)
    ((p : AmaxWithCoefficients p A) ^ m • Matrix.of w) fun i j => mem_span_singleton.2 (Dvd.intro _ rfl))
  refine ⟨v, ?_⟩
  rw [e, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_add_of_sub_eq hv.symm]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, map_add, map_mul, map_pow,
    map_natCast, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, mul_pow,
    mul_comm (n : ℤ) b, zpow_mul]
  ring

theorem coef_near (hM : T.AmaxCoefficientProperties p A) (j : ℕ) : ∃ c : ℕ, ∀ (k s : ℕ) (a : A),
    tB p A ^ j * rB p A (aR p A a) ∈ FB p A ((k + s + c : ℕ) : ℤ) → (p : A) ^ (k + s) ∣ a := by
  obtain ⟨c, hc⟩ := hM.fs3 j
  exact ⟨c, fun k s a h => hc a _ ((mem_FB_natCast_iff_SmB _ _).1 h)⟩

theorem inv_near (hD : T.DeRhamRingEmbedding p A) (κ : ℕ) (hκ : 0 < κ) (m : ℤ) (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (hX : ∀ i j, X i j ∈ PrimeXiPowerSubgroup hD κ m) :
    ∃ u : GL (Fin n) (BdRPlusWithCoefficients p A), u.val = 1 + X ∧ ∀ i j, (u⁻¹.val - 1) i j ∈ PrimeXiPowerSubgroup hD κ m := by
  let S : Subring (BdRPlusWithCoefficients p A) :=
    { PrimeXiPowerSubgroup hD κ 0 with
      mul_mem' := fun a b => by simpa using mul_mem_deRhamLattice hD a b
      one_mem' := ⟨1, 0, by simp⟩ }
  have hS : ∀ i j, (1 + X) i j ∈ S := fun i j => add_mem (by
    rw [Matrix.one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]) (GD_le_GD_of_le_of_le hD le_rfl (by omega) (hX i j))
  let I : Ideal S :=
    { carrier := {x | x.1 ∈ PrimeXiPowerSubgroup hD κ 1}
      add_mem' := fun a b => (PrimeXiPowerSubgroup hD κ 1).add_mem a b
      zero_mem' := zero_mem (PrimeXiPowerSubgroup hD κ 1)
      smul_mem' := fun c x hx => by simpa using mul_mem_deRhamLattice hD c.2 hx }
  let X' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨X i j, GD_le_GD_of_le_of_le hD le_rfl (by omega) (hX i j)⟩
  have eX : (1 + X').map S.subtype = 1 + X := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]; rfl
  have h1 := det_add_sub I 1 X' fun i j => GD_le_GD_of_le_of_le hD le_rfl hm (hX i j)
  obtain ⟨y', hy, e⟩ := hD.inv κ _ hκ ((mem_GD_natCast_iff_SmD hD κ 1 _).1 h1)
  have hu : IsUnit (1 + X').det := by
    refine IsUnit.of_mul_eq_one ⟨1 + y', add_mem S.one_mem (GD_le_GD_of_le_of_le hD le_rfl zero_le_one
      ((mem_GD_natCast_iff_SmD hD κ 1 _).2 hy))⟩ (Subtype.ext ?_)
    simpa using e
  obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
  refine ⟨Matrix.GeneralLinearGroup.map S.subtype v, by rw [← eX, ← hv]; rfl, fun i j => ?_⟩
  have : v⁻¹.val - 1 = -(v⁻¹.val * X') := by
    have := v.inv_mul
    rw [hv, Matrix.mul_add, Matrix.mul_one] at this
    rw [← this]; abel
  have e2 := congrArg Subtype.val (congrFun (congrFun this i) j)
  have e3 : ((Matrix.GeneralLinearGroup.map S.subtype v)⁻¹.val - 1) i j = ((v⁻¹.val - 1) i j).1 := by
    by_cases h : i = j <;> simp [h, ← map_inv]
  rw [e3, e2, Matrix.neg_apply, Matrix.mul_apply]
  push_cast
  exact neg_mem (sum_mem fun k _ => by simpa [X'] using mul_mem_deRhamLattice hD (v⁻¹.val i k).2 (hX k j))

theorem Dat.near (δ : Dat lam o) (hA : Coef p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A)
    (hC : T.Cmp p) : ∃ κ m, ∀ γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A),
      (∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j)) → ∃ δ' : Dat lam o, δ'.A0 = δ.A0 ∧ δ'.γ.val = γ' := by
  obtain ⟨h, Δ', h0, hΔ, hΔ'⟩ := Del_compl hC lam o
  obtain ⟨u, hu⟩ := hD.iota_t.symm
  rw [← ιH_eq hD] at hu
  let S := ab hM hD hF
  let Q := δ.γ.val * Δ' * δ.M⁻¹.val
  have hQP : Q * δ.P.map (ιH hD) = xiD p A ^ h • 1 := by
    simp only [Q, δ.lat' hD, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc Δ', hΔ']; simp
  obtain ⟨bt, hbt⟩ := exists_mem_FB (tB p A ^ h)
  obtain ⟨c, hc⟩ := coef_near hM (h * n)
  obtain ⟨m, hm⟩ := S.exists_N h (δ.P.map (ιH hD)) Q (u.val ^ h • Q) hQP
    (bt + max 0 (1 + c - n * bt))
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) h δ.γ⁻¹.val
  refine ⟨h, (max 1 m - b).toNat, fun γ' hγ => ?_⟩
  have h1 : S.HasEntriesInLattice h (max 1 m) ((γ' - δ.γ.val) * δ.γ⁻¹.val) :=
    (Ab.HasEntriesInLattice.mul (S := S) (fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (hγ i j)) hb).mono le_rfl (by omega)
  obtain ⟨w, hw, hw'⟩ := inv_near hD h h0 _ (le_max_left _ _) _ h1
  have hγ' : (w * δ.γ).val = γ' := by
    rw [Units.val_mul, hw, Matrix.add_mul, Matrix.mul_assoc, Units.inv_mul]; simp
  obtain ⟨N, z, v, n1, n2, n3, n4⟩ := hm (w⁻¹.val - 1) fun i j =>
    GD_le_GD_of_le_of_le hD le_rfl (le_max_right _ _) (hw' i j)
  change N.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ h • N at n2
  change Q * N.map (ιH hD) = xiD p A ^ h • z at n3
  change N.map (ιH hD) + _ = xiD p A ^ h • v at n4
  let U := tB p A ^ h • (1 : Matrix _ _ _) + N
  have φU : U.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ h • U := by
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow, hM.t_phi, n2, smul_add,
      Matrix.map_one _ (map_zero _) (map_one _), smul_smul, mul_pow]
  have ιU : U.map (ιH hD) = (xiD p A * u) ^ h • (1 : Matrix _ _ _) + N.map (ιH hD) := by
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow, hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have QU : Q * U.map (ιH hD) = xiD p A ^ h • (u.val ^ h • Q + z) := by
    rw [ιU, Matrix.mul_add, n3, smul_add, smul_smul, mul_pow]; simp
  let L := δ.M⁻¹.val * (u.val ^ h • (1 : Matrix _ _ _) + v)
  have hPQ := mul_comm_of_smul (pow_mem hD.nzd h) hQP
  have key : Del lam o * (w * δ.γ)⁻¹.val * (u.val ^ h • Q + z) = xiD p A ^ h • L := by
    have e1 : Del lam o * (w * δ.γ)⁻¹.val = δ.M⁻¹.val * (δ.P.map (ιH hD) * w⁻¹.val) := by
      simp only [δ.lat' hD, mul_inv_rev, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    have e2 : δ.P.map (ιH hD) * (u.val ^ h • Q + z) = U.map (ιH hD) := by
      apply smul_cancel (pow_mem hD.nzd h)
      rw [← Matrix.mul_smul, ← QU, ← Matrix.mul_assoc, hPQ, Matrix.smul_mul, Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_smul (δ.M⁻¹).val, smul_add (xiD p A ^ h), ← n4, smul_smul,
      ← mul_pow, ← add_assoc, ← ιU, ← e2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, add_sub_cancel]
  have key2 : Del lam o * (w * δ.γ)⁻¹.val * Q * U.map (ιH hD) = (xiD p A ^ h * xiD p A ^ h) • L := by
    rw [Matrix.mul_assoc, QU, Matrix.mul_smul, key, smul_smul]
  have dΔ : (Del lam o).det * Δ'.det = xiD p A ^ (h * n) := by
    rw [← Matrix.det_mul, hΔ]; simp [pow_mul]
  obtain ⟨e, he⟩ : IsUnit ((w * δ.γ)⁻¹.val.det * δ.γ.val.det * δ.M⁻¹.val.det) :=
    ((Matrix.isUnits_det_units _).mul (Matrix.isUnits_det_units _)).mul (Matrix.isUnits_det_units _)
  have dU : e * ιH hD U.det = xiD p A ^ (h * n) * L.det := by
    have := congrArg Matrix.det key2
    simp only [Q, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul] at this
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd (h * n))).1 ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he, ← mul_assoc (xiD p A ^ (h * n)) (_ ^ _), ← this,
      ← dΔ]
    ring
  obtain ⟨a, k, ha⟩ := hF.fs2 (h * n) U.det (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, φU]; simp [pow_mul])
    (by rw [← ιH_eq hD]; exact (Units.dvd_mul_left (u := e)).1 (Dvd.intro _ dU.symm))
  obtain ⟨a', ha'⟩ := hc k 1 (a - p ^ k) (by
    have := (pU_zpow_mul_mem_FB_add_iff _ k _).2 (det_near _ bt hbt _ (le_max_left _ _) N n1)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, mul_sub, ha, ← pow_mul] at this
    refine FB_le_FB_of_le (b := k + (n * bt + max 0 (1 + c - n * bt))) (by push_cast; omega) ?_
    convert this using 1
    simp only [map_sub, map_pow, map_natCast]; ring)
  obtain ⟨r, hr⟩ := ((isUnit_one_add_p hA a').map (aR p A)).map (rB p A)
  have dU' : U.det = tB p A ^ (h * n) * r := by
    refine (isUnit_p_bmaxPlus.pow k).mul_left_cancel ?_
    rw [ha, hr, eq_add_of_sub_eq ha']
    simp only [map_add, map_mul, map_pow, map_natCast, map_one]; ring
  have φr : (mφ p A).B r = r := by rw [hr, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  obtain ⟨L', hL'⟩ : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [dU', map_mul, map_pow, ← hu, mul_pow, ← mul_assoc, mul_comm e.val, mul_assoc, mul_assoc,
      mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd _)] at dU
    exact dU ▸ (u.isUnit.pow _).mul (e.isUnit.mul (r.isUnit.map _)))
  let W := U.adjugate * (tB p A ^ h • δ.P)
  have UW : U * W = (tB p A ^ (h * n) * r) • tB p A ^ h • δ.P := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, dU', Matrix.smul_mul, Matrix.one_mul]
  have nz : tB p A ^ (h * n) * r ∈ nonZeroDivisors _ :=
    mul_mem (pow_mem hM.t_nzd _) r.isUnit.mem_nonZeroDivisors
  have canc : ∀ X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), U * X = U * Y → X = Y := fun X Y e => by
    apply smul_cancel nz
    have := congrArg (U.adjugate * ·) e
    simpa only [← Matrix.mul_assoc, Matrix.adjugate_mul, dU', Matrix.smul_mul, Matrix.one_mul] using this
  have lat0 : ∀ (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) s, U * X = s • tB p A ^ h • δ.P →
      X.map (ιH hD) * (w * δ.γ).val = ιH hD s • ((u.val ^ h • L'⁻¹.val) * Del lam o) := fun X s e => by
    have e1 := congrArg (fun Y => L'⁻¹.val * (Del lam o * (w * δ.γ)⁻¹.val * Q * Y.map (ιH hD)) *
      (w * δ.γ).val) e
    simp only [Matrix.map_mul, map_smul_one, map_pow, ← hu, Matrix.mul_smul, Matrix.smul_mul] at e1
    rw [← Matrix.mul_assoc _ _ (X.map _), key2, Matrix.mul_assoc _ Q, hQP, ← hL', Matrix.smul_mul,
      Matrix.mul_smul, Units.inv_mul_cancel_left] at e1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, Units.inv_mul,
      smul_smul] at e1
    apply smul_cancel (mul_mem (pow_mem hD.nzd h) (pow_mem hD.nzd h))
    rw [e1, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1; ring
  obtain ⟨P', hP'⟩ := exists_eq_t_pow_smul hM hD hF (h * n) W
    (Units.map (algebraMap (BmaxPlusWithCoefficients p A) _).toMonoidHom (primeUnitBmaxPlus p A ^ (h * n)) * δ.A0) (by
      apply smul_cancel (isUnit_p_bmaxPlus.pow h).mem_nonZeroDivisors
      apply canc
      have := congrArg (·.map (mφ p A).B) UW
      simp only [Matrix.map_mul, φU, map_smul_one, map_mul, map_pow, hM.t_phi, φr, δ.phi] at this
      rw [Matrix.mul_smul, ← Matrix.smul_mul, this, Matrix.mul_smul, ← Matrix.mul_assoc, UW, scalarUnit_mul_val]
      simp only [smul_smul, unit_p_val_bmaxPlus, mul_pow, Matrix.mul_smul, Matrix.smul_mul, Units.val_pow_eq_pow_val]
      congr 1; ring)
    ((u.val ^ (h * n) * ιH hD r) • ((u.val ^ h • L'⁻¹.val) * Del lam o * (w * δ.γ)⁻¹.val)) (by
      rw [smul_smul, ← mul_assoc, ← mul_pow, hu, ← map_pow, ← map_mul, ← Matrix.smul_mul,
        ← lat0 W _ UW, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
  have UP : U * (r⁻¹.val • P') = (1 : BmaxPlusWithCoefficients p A) • tB p A ^ h • δ.P := by
    apply smul_cancel nz
    rw [one_smul, ← UW, hP', Matrix.mul_smul, Matrix.mul_smul, smul_smul, Units.mul_inv_cancel_right]
  have comm : U * U.adjugate = U.det • 1 := Matrix.mul_adjugate U
  refine ⟨⟨r⁻¹.val • P', δ.Q * U, δ.c + h, canc _ _ ?_, δ.A0, ?_, δ.sm, w * δ.γ,
    Units.map (algebraMap (BdRPlusWithCoefficients p A) _).toMonoidHom (u ^ h) * L'⁻¹, ?_⟩, rfl, hγ'⟩
  · rw [← Matrix.mul_assoc, UP, one_smul, Matrix.smul_mul, ← Matrix.mul_assoc, δ.PQ]
    simp [smul_smul, pow_add, mul_comm]
  · apply smul_cancel (isUnit_p_bmaxPlus.pow h).mem_nonZeroDivisors
    apply canc
    have := congrArg (·.map (mφ p A).B) UP
    simp only [Matrix.map_mul, φU, map_smul_one _ (tB p A ^ h), map_pow, hM.t_phi, δ.phi,
      one_smul] at this
    rw [Matrix.mul_smul, ← Matrix.smul_mul, this, Matrix.mul_smul, ← Matrix.mul_assoc, UP]
    simp [smul_smul, mul_pow]
  · rw [← ιH_eq hD, lat0 _ 1 UP]
    rw [scalarUnit_mul_val, map_one, one_smul, Units.val_pow_eq_pow_val]
end
end PadicHodge
end

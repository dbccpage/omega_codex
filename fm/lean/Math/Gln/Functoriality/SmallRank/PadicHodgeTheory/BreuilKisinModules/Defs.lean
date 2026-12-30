import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Ideal

namespace BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
abbrev iB : Ainf p →+* BmaxPlusWithCoefficients p A := (rB p A).comp (iR p A)
abbrev aB : A →+* BmaxPlusWithCoefficients p A := (rB p A).comp (aR p A)
abbrev fB : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A := (mφ p A).B
abbrev gB (g : Γ p) : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A := (mσ A g).B
variable (p) in
def FF : Prop := Module.Finite ℤ_[p] A ∧ Module.Free ℤ_[p] A
def K0 (K : PadicCoeffField p) : Set (BmaxPlusWithCoefficients p A) := {b | ∃ c : ℕ, (p : BmaxPlusWithCoefficients p A) ^ c * b ∈
  AddSubgroup.closure {y | ∃ a, ∃ w ∈ WittResidueFieldSet K, y = aB A a * iB A w}}
variable {A} {n : ℕ}
def Hom (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
def IsPadicContinuousAtOne (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) : Prop :=
  ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, (p : A) ^ k ∣ ((ρ g).val - 1) i j
def Inv (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) {d : ℕ}
    (P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) : Prop :=
  ∀ g ∈ H, ((ρ g).val.map (aB A) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) *
    (P.map (gB A g) : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) = P
def TPowMemSpanInvariants (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (h : ℕ) : Prop :=
  ∃ (d : ℕ) (P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) (Q : Matrix (Fin d) (Fin n) (BmaxPlusWithCoefficients p A)),
    Inv H ρ P ∧ P * Q = tB p A ^ h • (1 : Matrix (Fin n) (Fin n) _)
def IsCrystallineWithBasis (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (h : ℕ) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A),
    Inv H ρ P ∧ P * Q = tB p A ^ h • (1 : Matrix (Fin n) (Fin n) _)
def tw (a : ℤ) (ρ : Γ p → GL (Fin n) A) : Γ p → GL (Fin n) A := fun g =>
  Matrix.GeneralLinearGroup.scalar _ (Units.map (algebraMap ℤ_[p] A).toMonoidHom
    (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ a)) * ρ g
def dualCyclotomicTwist (h : ℕ) (ρ : Γ p → GL (Fin n) A) : Γ p → GL (Fin n) A := tw (-h) fun g => W.inverseTransposeGL (ρ g)
abbrev psh {A' : Type} [CommRing A'] (f : A →+* A') (ρ : Γ p → GL (Fin n) A) :
    Γ p → GL (Fin n) A' := fun g => Matrix.GeneralLinearGroup.map f (ρ g)
end
def PeriodIntersectionModule {N : ℕ} (P : Matrix (Fin N) (Fin N) (B0 p)) : Set (Fin N → Ainf p) :=
  {x | ∃ y, iB ℤ_[p] ∘ x = P *ᵥ y}
def RigidDiscClosure (K : PadicCoeffField p) (v : Fl p) : Set (B0 p) :=
  {b | ∀ k, ∃ (c : ℕ) (b' : B0 p), ∃ s ∈ Sfr K v, (p : B0 p) ^ c * b' = iB _ s ∧ IsPowMultipleOfAmax p _ k (b - b')}
structure IsBoundedPowerSeriesFunctional (K : PadicCoeffField p) (v : Fl p) (l : B0 p →+ B0 p) : Prop where
  lin : ∀ o ∈ RigidDiscClosure K v, ∀ b, l (o * b) = o * l b
  mem : ∀ b, l b ∈ RigidDiscClosure K v
  int : ∀ a, ∃ s ∈ Sfr K v, l (iB _ a) = iB _ s
  bdd : ∀ m b, IsPowMultipleOfAmax p _ (m + p) b → IsPowMultipleOfAmax p _ m (l b)
def Un (K : PadicCoeffField p) (u : Fl p) : Prop :=
  FiniteDimensional ℚ_[p] K ∧ ∃ π, IsUnif K π ∧ (u.untilt : ℂ_[p]) = π
structure Per (K : PadicCoeffField p) (N h : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]) where
  P : Matrix (Fin N) (Fin N) (B0 p)
  Q : Matrix (Fin N) (Fin N) (B0 p)
  A0 : GL (Fin N) (B0 p)
  inv : Inv K.fixingSubgroup ρ P
  PQ : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))
  phi : P.map (fB _) = P * A0.val
  k0 : ∀ i j, A0.val i j ∈ K0 ℤ_[p] K ∧ A0⁻¹.val i j ∈ K0 ℤ_[p] K
structure Bs {N : ℕ} (h : ℕ) (P : Matrix (Fin N) (Fin N) (B0 p)) where
  Z : Matrix (Fin N) (Fin N) (Ainf p)
  X : GL (Fin N) (B0 p)
  Y : Matrix (Fin N) (Fin N) (Ainf p)
  𝒜 : Matrix (Fin N) (Fin N) (Ainf p)
  ℬ : Matrix (Fin N) (Fin N) (Ainf p)
  ZX : Z.map (iB _) * X.val = P
  gen : ∀ x ∈ PeriodIntersectionModule P, ∃ a, x = Z *ᵥ a
  ZY : Z * Y = mu p ^ h • (1 : Matrix (Fin N) (Fin N) _)
  phi : Z.map φA = Z * 𝒜
  ht : 𝒜 * ℬ = φA (xi p) ^ h • (1 : Matrix (Fin N) (Fin N) _)

namespace T
variable (p)
section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
structure CoefficientPeriodRingProperties : Prop where
  dec : ∀ (h k : ℕ) (b : BmaxPlusWithCoefficients p A), ∃ (c : ℕ) (r : AinfWithCoefficients p A) (z : BmaxPlusWithCoefficients p A), IsPowMultipleOfAmax p A k z ∧
    (p : BmaxPlusWithCoefficients p A) ^ c * (b - iB A (mu p) ^ h * z) = rB p A r
  tdiv : ∀ h, ∃ c, ∀ m y, IsPowMultipleOfAmax p A (m + c) (tB p A ^ h * y) → IsPowMultipleOfAmax p A m y
  mu_int : ∀ h r, iB A (mu p) ^ h ∣ rB p A r → iR p A (mu p) ^ h ∣ r
  tcrit : ∀ h b, (∀ m, xiD p A ^ h ∣ iota p A ((fB A)^[m] b)) → tB p A ^ h ∣ b
  mu1 : ∀ h b, tB p A ^ h ∣ fB A b → iB A (PadicHodge.mu1 p) ^ h ∣ b
  dvdOfTeichmullerDvd : ∀ x r, x ≠ 0 → iB A (tm x) ∣ rB p A r → iR p A (tm x) ∣ r
  bdd : ∀ (c : ℕ) b, (∀ m, ∃ z, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ c * z) ∧ b = (fB A)^[m] z) →
    ∃ r, (p : BmaxPlusWithCoefficients p A) ^ c * b = rB p A r
  phi_inj : Function.Injective (fB (p := p) A)
  xi_div : ∀ m h b, iB A (Ψ m (xi p)) ^ h ∣ fB A b → iB A (Ψ (m + 1) (xi p)) ^ h ∣ b
  loss : ∀ m w, IsPowMultipleOfAmax p A 0 (iB A (Ψ m (xi p)) * w) → IsPowMultipleOfAmax p A 0 (iB A (tm (rt m (pb p))) * w)
  loss' : ∀ w, IsPowMultipleOfAmax p A 0 (iB A (tm (pb p)) * w) → IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) * w)
  surj : ∀ h, ∃ c, ∀ b, IsPowMultipleOfAmax p A c b → ∃ w, IsPowMultipleOfAmax p A 0 w ∧ xiD p A ^ h ∣ iota p A w ∧
    fB A w - (p : BmaxPlusWithCoefficients p A) ^ h * w = b
structure FiniteFlatCoefficientCoordinates {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) : Prop where
  R : Function.Bijective fun b : Fin d → Ainf p => ∑ i, aR p A (e i) * iR p A (b i)
  M : Function.Bijective fun b : Fin d → AmaxWithCoefficients p ℤ_[p] =>
    ∑ i, aM p A (aR p A (e i)) * (mx (Algebra.ofId ℤ_[p] A)).M (b i)
  B : Function.Bijective fun b : Fin d → B0 p =>
    ∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i)
  D : Function.Bijective fun b : Fin d → BdRPlus p => ∑ i, coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (b i)
structure PeriodRingInvariants (K : PadicCoeffField p) : Prop where
  B : ∀ (d : ℕ) (b : BmaxPlusWithCoefficients p A), (∀ g ∈ K.fixingSubgroup, gB A g b = W.zB p A (chi g) ^ d * b) →
    ∃ b' ∈ K0 A K, b = tB p A ^ d * b'
  fix : ∀ b ∈ K0 A K, (mπ p A).B b = b ∧ fB A b ∈ K0 A K ∧ ∀ g ∈ K.fixingSubgroup, gB A g b = b
  D : ∀ y : BdRPlusWithCoefficients p A, (∀ g ∈ K.fixingSubgroup, gD A g y = y) → y ∈
    AddSubgroup.closure {z | ∃ a, ∃ x ∈ K, z = coeffAinfToBdRPlus p A (aR p A a) * jD p A (algClosureToBdRPlus p x)}
  phi : ∀ (n c : ℕ) (ρ : Γ p → GL (Fin n) A) (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)),
    Inv K.fixingSubgroup ρ P → P * Q = tB p A ^ c • (1 : Matrix (Fin n) (Fin n) _) →
    ∃ a : GL (Fin n) (BmaxPlusWithCoefficients p A), P.map (fB A) = P * a.val ∧
      ∀ i j, a.val i j ∈ K0 A K ∧ a⁻¹.val i j ∈ K0 A K
end
def PeriodRingPropertiesAll : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → CoefficientPeriodRingProperties p A
def Fn : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], FF p A → Coef p A ∧
  ∀ (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A), FiniteFlatCoefficientCoordinates p A e
def PeriodRingInvariantsAll : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (K : PadicCoeffField p), FF p A →
  FiniteDimensional ℚ_[p] K → PeriodRingInvariants p A K
def WkR : Prop := ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K → ∃ S : Subring (Ainf p),
  (S : Set (Ainf p)) = WittResidueFieldSet K ∧ IsDiscreteValuationRing S ∧ Irreducible (p : S) ∧
  IsAdicComplete (span {(p : S)}) S ∧ Finite (S ⧸ span {(p : S)}) ∧ Set.BijOn φA (WittResidueFieldSet K) (WittResidueFieldSet K) ∧
  ∀ a ∈ WittResidueFieldSet K, ∀ b, a = p * b → b ∈ WittResidueFieldSet K
def RectangularToSquare : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
  (ρ : Γ p → GL (Fin n) A), FF p A → IsReduced A → IsOpen (H : Set (Γ p)) →
  TPowMemSpanInvariants H ρ h → TPowMemSpanInvariants H (dualCyclotomicTwist h ρ) h → IsCrystallineWithBasis H ρ h
def Int : Prop := ∀ (E : PadicCoeffField p) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → (IsCrystallineWithBasis H ρ h ↔ Crys H (toL ρ) ∧
    ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H (toL ρ) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h)
structure Ops : Prop where
  dual : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A), Coef p A → IsCrystallineWithBasis H ρ h → IsCrystallineWithBasis H (dualCyclotomicTwist h ρ) h
  res : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A),
    ∃ (r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) →+* Matrix (Fin (n * d)) (Fin (n * d)) (B0 p))
      (r₀ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p])
      (c : (Fin (n * d) → B0 p) ≃+ (Fin n → BmaxPlusWithCoefficients p A)),
      (∀ y i, c y i = ∑ k, aB A (e k) * (mx (Algebra.ofId ℤ_[p] A)).B (y (finProdFinEquiv (i, k)))) ∧
      (∀ P y, c (r P *ᵥ y) = P *ᵥ c y) ∧ (∀ a, r (a.map (aB A)) = (r₀ a).map (aB ℤ_[p])) ∧
      (∀ P g, r (P.map (gB A g)) = (r P).map (gB _ g)) ∧ (∀ P, r (P.map (fB A)) = (r P).map (fB _)) ∧
      ∀ b : B0 p, r ((mx (Algebra.ofId ℤ_[p] A)).B b • (1 : Matrix _ _ _)) = b • 1
  pts : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A), FF p A → (∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ TPowMemSpanInvariants H (psh x.toRingHom ρ) h) → TPowMemSpanInvariants H ρ h
def FarguesModuleFree : Prop := ∀ (N h : ℕ) (P Q : Matrix (Fin N) (Fin N) (B0 p)) (a : GL (Fin N) (B0 p)),
  P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p)) →
    P.map (fB _) = P * a.val → Nonempty (Bs h P)
structure BreuilKisinRing (K : PadicCoeffField p) (u : Fl p) : Prop where
  ring : ∀ m > 0, ∃ S : Subring (Ainf p), (S : Set (Ainf p)) = Sfr K (u ^ m)
  closure_subring : ∀ m > 0, ∃ S : Subring (B0 p), (S : Set (B0 p)) = RigidDiscClosure K (u ^ m) ∧ K0 ℤ_[p] K ⊆ S
  phi : Set.BijOn φA (Sfr K u) (Sfr K (u ^ p)) ∧ Sfr K (u ^ p) ⊆ Sfr K u ∧
    ∀ b ∈ RigidDiscClosure K (u ^ p), fB _ b ∈ RigidDiscClosure K (u ^ p)
  sat : ∀ m > 0, ∀ a : Ainf p, p * a ∈ Sfr K (u ^ m) → a ∈ Sfr K (u ^ m)
  closed : ∀ m > 0, ∀ a, (∀ k, ∃ s ∈ Sfr K (u ^ m), a - s ∈ J0 p ^ k) → a ∈ Sfr K (u ^ m)
  mem_Sfr_of_mem_rigidDiscClosure : ∀ a, iB _ a ∈ RigidDiscClosure K (u ^ p) → a ∈ Sfr K (u ^ p)
  pi : ∀ b ∈ RigidDiscClosure K (u ^ p), πB b ∈ K0 ℤ_[p] K ∧ iB _ (tm (u ^ p)) ∣ b - πB b
  gal : ∀ b ∈ RigidDiscClosure K (u ^ p), ∀ g ∈ K.fixingSubgroup,
    iB _ (mu p * tm (u ^ p)) ∣ gB _ g b - b ∧ (σF g u = u → gB _ g b = b)
  eis : ∃ E ∈ Sfr K u, Associated E (xi p)
  rat : ∀ a ∈ K, ∀ h, ∃ c : ℕ, ∃ s ∈ Sfr K u, aD p (xi p) ^ h ∣ (p : BdRPlus p) ^ c * algClosureToBdRPlus p a - aD p s
def BreuilKisinRingAll : Prop := ∀ K u, Un K u → BreuilKisinRing p K u
def Proj : Prop := ∀ (K : PadicCoeffField p) u, Un K u →
  (∃ (J : Type) (e : J → Ainf p) (l : J → B0 p →+ B0 p), (∀ j, IsBoundedPowerSeriesFunctional K (u ^ p) (l j)) ∧
    ∀ b k, {j | ¬ IsPowMultipleOfAmax p _ k (l j b)}.Finite ∧ ∃ F₀ : Finset J, ∀ F ⊇ F₀,
      IsPowMultipleOfAmax p _ k (b - ∑ j ∈ F, iB _ (e j) * l j b)) ∧ (∃ l, IsBoundedPowerSeriesFunctional K (u ^ p) l ∧ l 1 = 1) ∧
  ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
    ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b)
def ProjectionsBounded : Prop := ∀ (K : PadicCoeffField p) u (N h : ℕ) ρ (π : Per K N h ρ), Un K u → Bs h π.P →
  ∃ C : ℕ, ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∀ (x : Fin N → Ainf p) y, iB _ ∘ x = π.P *ᵥ y →
    ∃ x' : Fin N → Ainf p, iB _ ∘ x' = π.P *ᵥ fun i => (p : B0 p) ^ C * l (y i)
def LaurentIndependenceImpliesTilt : Prop := ∀ (K : PadicCoeffField p) u (N : ℕ) (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p])
  (r 𝒜 : Matrix (Fin N) (Fin N) (Fl p)), Un K u →
  (∀ g ∈ K.fixingSubgroup, σF g u = u → (ρ g).map (algebraMap _ _) * r.map (σF g) = r) →
  (∀ i j, 𝒜 i j ∈ c0 '' Sfr K (u ^ p)) → 𝒜.det ≠ 0 → r.map (frobenius _ p) = r * 𝒜 →
  (∀ a : Fin N → Fl p, (∀ i, a i ∈ c0 '' Sfr K (u ^ p)) → r *ᵥ a = 0 → a = 0) → r.det ≠ 0
def Desc : Prop := ∀ (K : PadicCoeffField p) u (N h : ℕ) ρ (π : Per K N h ρ), Un K u →
  ∃ b : Bs h π.P, (∀ i j, b.X.val i j ∈ RigidDiscClosure K (u ^ p) ∧ b.X⁻¹.val i j ∈ RigidDiscClosure K (u ^ p)) ∧
    ∀ i j, b.𝒜 i j ∈ Sfr K (u ^ p)
def CrystallineUniformBound : Prop := ∀ (K : PadicCoeffField p) (h : ℕ), FiniteDimensional ℚ_[p] K → ∃ c : ℕ,
  ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), IsCrystallineWithBasis K.fixingSubgroup ρ h →
    ∃ P Q : Matrix (Fin N) (Fin N) (B0 p), Inv K.fixingSubgroup ρ P ∧
      P * Q = ((p : B0 p) ^ c * tB p _ ^ h) • (1 : Matrix (Fin N) (Fin N) _) ∧
      ∀ i j, IsPowMultipleOfAmax p _ 0 (P i j) ∧ IsPowMultipleOfAmax p _ 0 (Q i j)
end T
end
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Ideal

namespace BreuilKisin.E
section
variable {S B : Type} [CommRing S] [CommRing B] (j : S →+* B) (π : B)
def In (k : ℕ) (b : B) : Prop := ∃ z, b = π ^ k * j z
variable {j π}
theorem In.add {k a b} (h : In j π k a) (h' : In j π k b) : In j π k (a + b) := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨y, rfl⟩ := h'; exact ⟨x + y, by simp [mul_add]⟩
theorem In.mul {k l a b} (h : In j π k a) (h' : In j π l b) : In j π (k + l) (a * b) := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨y, rfl⟩ := h'; exact ⟨x * y, by simp [pow_add]; ring⟩
theorem In.sum {k} {ι : Type} (s : Finset ι) {f : ι → B} (h : ∀ i, In j π k (f i)) :
    In j π k (∑ i ∈ s, f i) := Finset.sum_induction _ _ (fun _ _ => .add) ⟨0, by simp⟩ fun i _ => h i
theorem In.mono (hπ : In j π 0 π) {k l a} (h : In j π l a) (e : k ≤ l) : In j π k a := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e; obtain ⟨y, hy⟩ := hπ
  exact ⟨y ^ d * x, by rw [pow_zero, one_mul] at hy; rw [map_mul, map_pow, ← hy]; ring⟩
theorem In.cancel (hu : IsUnit π) {k l a} (h : In j π (l + k) (π ^ l * a)) : In j π k a := by
  obtain ⟨x, e⟩ := h
  exact ⟨x, (hu.pow l).mul_left_cancel (by rw [e]; ring)⟩
theorem In.pow {a} (h : In j π 0 a) (k : ℕ) : In j π 0 (a ^ k) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨x ^ k, by simp⟩

theorem bound {N : ℕ} (hu : IsUnit π) (hπ : In j π 0 π) (φ : B →+* B) (hφπ : φ π = π)
    (hφ : ∀ b, In j π 0 b → In j π 0 (φ b)) (hb : ∀ b, ∃ C, In j π 0 (π ^ C * b)) {h c : ℕ} {x s : B}
    (hs : ∀ m, ∃ u, In j π 0 u ∧ (φ ^ m) s * u = π) (h1 : ∀ m, In j π (h * (m + 1)) (π ^ c * (φ ^ m) x))
    (h2 : ∀ C, ∃ m, In j π (h * m + C) ((φ ^ m) x)) (W L R E W₁ : Matrix (Fin N) (Fin N) B)
    (hL : ∀ a b, In j π 0 (L a b)) (hR : ∀ a b, In j π 0 (R a b)) (hE : ∀ a b, In j π 0 (E a b))
    (e : s ^ h • W = L * W.map φ * R + x • E) (e1 : W = x • W₁) (a b) : In j π 0 (π ^ c * W a b) := by
  have it : ∀ m b, In j π 0 b → In j π 0 ((φ ^ m) b) := fun m => by
    induction m with
    | zero => exact fun _ h => h
    | succ m ih => exact fun b h => by rw [pow_succ']; exact hφ _ (ih b h)
  have fx : ∀ m, (φ ^ m) π = π := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; exact (congrArg φ ih).trans hφπ
  choose C hC using fun ab : Fin N × Fin N => hb (W₁ ab.1 ab.2)
  obtain ⟨M, hM⟩ := h2 (∑ ab, C ab)
  have key : ∀ m ≤ M, ∀ a b, In j π (h * m) (π ^ c * (φ ^ m) (W a b)) := fun m hm => by
    induction hm using Nat.decreasingInduction with
    | self =>
      intro a b
      have t := (hπ.pow c).mul (hM.mul (it M _ (hC (a, b))))
      refine In.cancel hu (l := C (a, b)) ((In.mono hπ t ?_).imp fun z hz => Eq.trans ?_ hz)
      · have := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
        omega
      · simp only [e1, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, fx]; ring
    | of_succ m _ ih =>
      intro a b
      obtain ⟨u, u1, u2⟩ := hs m
      have e2 := congrArg (φ ^ m) (congrFun (congrFun e a) b)
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, map_add, map_mul,
        map_sum, map_pow, Matrix.map_apply] at e2
      have t : In j π (h * (m + 1)) (π ^ c * ((φ ^ m) s ^ h * (φ ^ m) (W a b))) := by
        rw [e2, mul_add (π ^ c), Finset.mul_sum, ← mul_assoc (π ^ c) ((φ ^ m) x)]
        refine .add (.sum _ fun k => ?_) ((h1 m).mul (it m _ (hE a b)))
        rw [← mul_assoc, Finset.mul_sum]
        refine In.mul (l := 0) (.sum _ fun l => ?_) (it m _ (hR k b))
        rw [mul_left_comm]
        simpa [pow_succ, mul_add] using (it m _ (hL a l)).mul (ih l k)
      refine In.cancel hu (l := h) ((In.mono hπ ((u1.pow h).mul t) (by ring_nf; omega)).imp
        fun z hz => Eq.trans ?_ hz)
      rw [← u2]; ring
  simpa using key 0 (Nat.zero_le _) a b
end

theorem grow {p : ℕ} (hp : 1 < p) (a : ℕ) : ∃ m₀, ∀ m ≥ m₀, a * (m + 1) ≤ p ^ m := by
  refine ⟨2 * (2 * a + 1), fun m hm => ?_⟩
  have h1 : m / 2 < 2 ^ (m / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ p ^ m := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hp m)
  have h3 : 2 * a + 1 ≤ m / 2 := by omega
  have h4 : m + 1 ≤ 2 * (m / 2 + 1) := by omega
  calc a * (m + 1) ≤ a * (2 * (m / 2 + 1)) := Nat.mul_le_mul_left _ h4
    _ = 2 * a * (m / 2 + 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul (by omega) h1).trans h2

variable {p : ℕ} [Fact p.Prime]
theorem nF_lt_one_and_ne_zero_of_Un {K : PadicCoeffField p} {u : Fl p} (h : Un K u) : nF u < 1 ∧ u ≠ 0 := by
  obtain ⟨-, π, h1, h2⟩ := h
  refine ⟨by rw [nF, h2, PadicComplex.norm_extends]; exact h1.2.2.1, ?_⟩
  rintro rfl
  exact h1.2.1 (coe_inj (by rw [← h2, untilt_zero]; simp))
theorem exists_uniformizer_of_finiteDimensional₂ {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) : ∃ u, Un K u := by
  obtain ⟨π, hπ⟩ := (nat_fin K hK).2.2
  obtain ⟨u, hu⟩ := untilt_surj (p := p) ⟨π, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact hπ.2.2.1.le)⟩
  exact ⟨u, hK, π, hπ, by rw [hu]⟩
theorem v_lt {K : PadicCoeffField p} {u : Fl p} (h : Un K u) : nF (u ^ p) < 1 := by
  rw [tiltNorm_pow₃]; exact pow_lt_one₀ (tiltNorm_nonneg₄ _) (nF_lt_one_and_ne_zero_of_Un h).1 (Fact.out : p.Prime).ne_zero
theorem teichmuller_dvd_sub_piA {K : PadicCoeffField p} {v : Fl p} (hv : nF v < 1) {x : Ainf p} (h : x ∈ Sfr K v) :
    tm v ∣ x - piA p x := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨c, hc⟩ := h2 1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hc
  have e : piA p x = a 0 := by
    rw [eq_add_of_sub_eq hc, map_add, map_mul, ainfProj_teichmuller_eq_zero fl1 hv, zero_mul, zero_add]
    exact WittVector.ext fun i => by
      obtain ⟨f, f1, f2⟩ := (h1 0 i).1
      exact (fl1.pi0_fix _ f f1 f2).1
  exact ⟨c, by rw [e, hc]⟩
theorem f_i (a : Ainf p) : fB ℤ_[p] (iB _ a) = iB _ (φA a) := by
  simp only [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
theorem g_i (g : Γ p) (a : Ainf p) : gB ℤ_[p] g (iB _ a) = iB _ (σA g a) := by
  simp only [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
theorem π_i (a : Ainf p) : πB (iB _ a) = iB _ (piA p a) := by
  simp only [πB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
theorem π_f (b : B0 p) : πB (fB _ b) = fB _ (πB b) :=
  (Mor.sq (mφ p _) (mP p) (mP p) (mφ p _) (fun _ => rfl) O.ainfProj_frobenius).2.2.1 b
theorem mπ_eq : mπ p ℤ_[p] = mP p := dif_pos pi_J
theorem in_i (a : Ainf p) : In (mB p ℤ_[p]) p 0 (iB _ a) := ⟨aM p _ (iR p _ a), by simp; rfl⟩
theorem isFiniteFlatAlgebra_padicInt : FF p ℤ_[p] := ⟨inferInstance, inferInstance⟩
theorem ex_per (hI : T.PeriodRingInvariantsAll p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) {N h : ℕ} {ρ}
    {P Q : Matrix (Fin N) (Fin N) (B0 p)} (h1 : Inv K.fixingSubgroup ρ P)
    (h2 : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))) :
    ∃ π : Per K N h ρ, π.P = P :=
  let ⟨a, a1, a2⟩ := (hI _ K isFiniteFlatAlgebra_padicInt hK).phi N h ρ P Q h1 h2
  ⟨⟨P, Q, a, h1, h2, a1, a2⟩, rfl⟩

theorem small {v : Fl p} (hv : nF v < 1) (a : ℕ) : ∃ m₀, ∀ m ≥ m₀,
    In (mB p ℤ_[p]) p (a * (m + 1)) ((fB ℤ_[p] ^ m) (iB _ (tm v))) := by
  obtain ⟨N, z, hz⟩ := (PadicHodge.max ℤ_[p] G.coef_padicInt₂).small v hv
  obtain ⟨m₀, h⟩ := grow (Fact.out : p.Prime).one_lt (N * a)
  refine ⟨m₀, fun m hm => ?_⟩
  have e : ∀ m, (fB ℤ_[p] ^ m) (iB _ (tm v)) = iB _ (tm v) ^ p ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_pow, f_i, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, map_pow,
        ← pow_mul, ← pow_succ']
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (h m hm)
  obtain ⟨w, hw⟩ := (in_i (tm v)).pow d
  refine ⟨z ^ (a * (m + 1)) * w, ?_⟩
  rw [e, hd, pow_add, hw, mul_assoc N, pow_mul]
  erw [hz]
  simp only [map_mul, map_pow]; ring

theorem in_φ (b : B0 p) (h : In (mB p ℤ_[p]) p 0 b) : In (mB p ℤ_[p]) p 0 (fB _ b) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨(mφ p _).M z, by simp only [pow_zero, one_mul]; exact Mor.B_alg _ _⟩
theorem in_bd (b : B0 p) : ∃ C, In (mB p ℤ_[p]) p 0 ((p : B0 p) ^ C * b) := by
  obtain ⟨n, z, h⟩ := exists_p_pow_mul_eq_mB b
  exact ⟨n, z, by simpa using h⟩
theorem in_p : In (mB p ℤ_[p]) p 0 (p : B0 p) := ⟨p, by simp⟩
theorem map_smul' {N : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (x • (1 : Matrix (Fin N) (Fin N) R)).map f = f x • 1 := by
  rw [map_smul_one, Matrix.map_one _ (map_zero _) (map_one _)]
end BreuilKisin.E
end
section

open scoped TensorProduct Matrix
open Ideal

namespace BreuilKisin.E
theorem gen {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] [Module.Finite S M]
    [Finite (MaximalSpectrum S)] (n : ℕ) (h : ∀ P : Ideal S, P.IsMaximal → ∀ x : Fin (n + 1) → M,
      ∃ s : Fin (n + 1) → S, (∃ i, s i ∉ P) ∧ ∑ i, s i • x i ∈ P • (⊤ : Submodule S M)) :
    ∃ y : Fin n → M, Submodule.span S (Set.range y) = ⊤ := by
  let := @Quotient.field
  have z : ∀ (P : Ideal S) (x : M), (1 : S ⧸ P) ⊗ₜ[S] x = 0 ↔ x ∈ P • (⊤ : Submodule S M) :=
    fun P x => by
      rw [← (TensorProduct.quotTensorEquivQuotSMul M P).map_eq_zero_iff,
        TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
  have sm : ∀ (P : Ideal S) (s : S) (x : M), (Ideal.Quotient.mk P s) • ((1 : S ⧸ P) ⊗ₜ[S] x) =
      (1 : S ⧸ P) ⊗ₜ[S] (s • x) := fun P s x => by
    rw [TensorProduct.tmul_smul]; rfl
  have b' : ∀ P : MaximalSpectrum S, ∃ b : Fin n → (S ⧸ P.1) ⊗[S] M,
      Submodule.span (S ⧸ P.1) (Set.range b) = ⊤ := fun P => by
    have hr : Module.finrank (S ⧸ P.1) ((S ⧸ P.1) ⊗[S] M) ≤ n := by
      by_contra hn
      obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 hn))
      choose x hx using fun i => TensorProduct.mk_surjective S M (S ⧸ P.1) Ideal.Quotient.mk_surjective (f i)
      obtain ⟨s, ⟨i, hi⟩, e⟩ := h P.1 P.2 x
      refine hi (Ideal.Quotient.eq_zero_iff_mem.1 (Fintype.linearIndependent_iff.1 hf
        (fun i => Ideal.Quotient.mk _ (s i)) ?_ i))
      rw [← (z _ _).2 e, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hx, ← sm]; rfl
    let b := Module.finBasis (S ⧸ P.1) ((S ⧸ P.1) ⊗[S] M)
    refine ⟨fun i => if h : i.val < _ then b ⟨i, h⟩ else 0, eq_top_iff.2 (b.span_eq.ge.trans
      (Submodule.span_mono ?_))⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le hr⟩, by simp⟩
  choose b' hb' using b'
  choose b hb using fun i => pi_tensorProductMk_quotient_surjective M _
    (fun (_ _ : MaximalSpectrum S) ne => isCoprime_of_isMaximal (MaximalSpectrum.ext_iff.ne.mp ne)) (b' · i)
  refine ⟨b, ?_⟩
  have : (Submodule.span S (Set.range b)).colon Set.univ = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ hn
    have k : (⊤ : Submodule S M) ≤ Submodule.span S (Set.range b) ⊔ P • ⊤ := fun x _ => by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        ((hb' ⟨P, hP⟩).ge (Submodule.mem_top (x := (1 : S ⧸ P) ⊗ₜ[S] x)))
      choose s hs using fun i => Ideal.Quotient.mk_surjective (c i)
      have : x - ∑ i, s i • b i ∈ P • (⊤ : Submodule S M) := by
        rw [← z, TensorProduct.tmul_sub, ← hc, TensorProduct.tmul_sum, sub_eq_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hs, ← sm, ← congrFun (hb i) ⟨P, hP⟩]; rfl
      have k2 : ∑ i, s i • b i ∈ Submodule.span S (Set.range b) := sum_mem fun i _ =>
        Submodule.smul_mem _ (s i) (Submodule.subset_span ⟨i, rfl⟩)
      simpa using add_mem (Submodule.mem_sup_left k2) (Submodule.mem_sup_right this)
    obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (Module.Finite.fg_top (R := S) (M := M)) le_rfl k
    have : r ∈ P := le (Submodule.mem_colon.2 fun x _ => r2 (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem this r1))
  exact eq_top_iff.2 fun x _ => by
    simpa using Submodule.mem_colon.1 (this.ge (Submodule.mem_top (x := 1))) x trivial

theorem gen' {T J : Type} [CommRing T] [Finite J] (S : Subring T) (𝔭 : J → Ideal T) [Nonempty J]
    (h1 : ∀ j, (𝔭 j).IsPrime) (h2 : ∀ s ∈ S, (∀ j, s ∉ 𝔭 j) → ∃ t ∈ S, s * t = 1) {n N : ℕ}
    (z : Fin N → Fin n → T) (h : ∀ j, ∀ x : Fin (n + 1) → Fin N → T, (∀ i k, x i k ∈ S) →
      ∃ (s : Fin (n + 1) → T) (c : Fin N → T), (∀ i, s i ∈ S) ∧ (∃ i, s i ∉ 𝔭 j) ∧
        (∀ k, c k ∈ S ∧ c k ∈ 𝔭 j) ∧ ∑ i, s i • ∑ k, x i k • z k = ∑ k, c k • z k) :
    ∃ y : Fin n → Fin n → T, (∀ j, ∃ σ : Fin N → T, (∀ k, σ k ∈ S) ∧ y j = ∑ k, σ k • z k) ∧
      ∀ k, ∃ σ : Fin n → T, (∀ j, σ j ∈ S) ∧ z k = ∑ j, σ j • y j := by
  let M : Submodule S (Fin n → T) := Submodule.span S (Set.range z)
  have : Module.Finite S M := Module.Finite.span_of_finite _ (Set.finite_range _)
  have mx : ∀ P : Ideal S, P.IsMaximal → ∃ j, P = (𝔭 j).comap S.subtype := fun P hP => by
    have := Fintype.ofFinite J
    obtain ⟨j₀⟩ := ‹Nonempty J›
    obtain ⟨ψ, -, h⟩ := (subset_union_prime (s := Finset.univ) (f := fun j => (𝔭 j).comap S.subtype)
      j₀ j₀ (fun ψ _ _ _ => comap_isPrime _ _) (I := P)).1 fun s hs => by
      by_contra hn
      obtain ⟨t, t1, ht⟩ := h2 s.1 s.2 fun ψ h => hn (Set.mem_iUnion₂.2 ⟨ψ, by simp, h⟩)
      exact hP.ne_top (eq_top_of_isUnit_mem _ hs (.of_mul_eq_one ⟨t, t1⟩ (Subtype.ext ht)))
    exact ⟨ψ, hP.eq_of_le (comap_isPrime _ _).ne_top h⟩
  have : Finite (MaximalSpectrum S) := by
    choose f hf using fun P : MaximalSpectrum S => mx P.1 P.2
    exact Finite.of_injective f fun P Q h => MaximalSpectrum.ext (by rw [hf P, hf Q, h])
  obtain ⟨y, hy⟩ := gen (S := S) (M := M) n fun P hP x => by
    obtain ⟨ψ, rfl⟩ := mx P hP
    choose σ hσ using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (x i).2
    obtain ⟨s, c, s1, s2, c1, e⟩ := h ψ (fun i k => σ i k) fun i k => (σ i k).2
    refine ⟨fun i => ⟨s i, s1 i⟩, s2, ?_⟩
    have e3 : (∑ i, (⟨_, s1 i⟩ : S) • x i) = ∑ k, (⟨_, (c1 k).1⟩ : S) •
        (⟨z k, Submodule.subset_span ⟨k, rfl⟩⟩ : M) := Subtype.ext (by
      simp only [Submodule.coe_sum, Submodule.coe_smul, ← hσ]; exact e)
    rw [e3]
    exact sum_mem fun k _ => Submodule.smul_mem_smul (c1 k).2 trivial
  refine ⟨fun j => (y j).1, fun j => ?_, fun k => ?_⟩
  · obtain ⟨σ, hσ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (y j).2
    exact ⟨fun k => (σ k).1, fun k => (σ k).2, hσ.symm⟩
  · obtain ⟨σ, hσ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hy.ge (Submodule.mem_top (x := (⟨z k, Submodule.subset_span ⟨k, rfl⟩⟩ : M))))
    refine ⟨fun j => (σ j).1, fun j => (σ j).2, ?_⟩
    have := (congrArg Subtype.val hσ).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this

theorem rel {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {n : ℕ}
    (x : Fin (n + 1) → Fin n → V) : ∃ a : Fin (n + 1) → V, (∃ i, a i = 1) ∧ ∑ i, a i • x i = 0 := by
  have : ¬ LinearIndependent V x := fun h => by simpa using h.fintype_card_le_finrank
  obtain ⟨a, h1, j, h2⟩ := Fintype.not_linearIndependent_iff.1 this
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, a i ∣ a k := by
    have : ∀ s : Finset (Fin (n + 1)), ∃ i, ∀ k ∈ s, a i ∣ a k := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert k s _ ih =>
        obtain ⟨i, hi⟩ := ih
        rcases ValuationRing.dvd_total (a i) (a k) with h | h
        · exact ⟨i, by simpa [h] using hi⟩
        · exact ⟨k, by simpa using fun l hl => h.trans (hi l hl)⟩
    simpa using this Finset.univ
  choose c hc using hi
  have h0 : a i ≠ 0 := fun e => h2 (by rw [hc j, e, zero_mul])
  refine ⟨c, ⟨i, mul_left_cancel₀ h0 (by rw [← hc, mul_one])⟩, (smul_eq_zero (r := a i)).1 ?_ |>.resolve_left h0⟩
  rw [← h1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← hc]
end BreuilKisin.E
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

namespace BreuilKisin.FreenessAndGeneration
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem ex_div {ι : Type} [Finite ι] [Nonempty ι] (f : ι → Fl p) : ∃ j, ∀ i, f j ∣ f i :=
  (Finite.exists_max fun i => nF (f i)).imp fun _ h i => (tilt_dvd_iff_nF_le _ _).2 (h i)

theorem rel (Z : Matrix (Fin N) (Fin N) (Fl p)) (x : Fin N → Fl p) : (∃ a, x = Z *ᵥ a) ∨
    ∃ (a₀ : Fl p) (a : Fin N → Fl p) (j : Fin N), nF a₀ < 1 ∧ a j = 1 ∧ a₀ • x = Z *ᵥ a := by
  obtain ⟨f, f0, hf⟩ : ∃ f : Option (Fin N) → Fl p, f ≠ 0 ∧ f none • x = Z *ᵥ fun i => f (some i) := by
    by_cases h : Z.det = 0
    · obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
      exact ⟨fun o => o.elim 0 v, fun e => v0 (funext fun i => congrFun e (some i)), by simpa using hv.symm⟩
    · exact ⟨fun o => o.elim Z.det (cramer Z x), fun e => h (congrFun e none), (mulVec_cramer Z x).symm⟩
  obtain ⟨j, hj⟩ := ex_div f
  choose g hg using hj
  have j0 : f j ≠ 0 := fun e => f0 (funext fun i => by rw [hg i, e, zero_mul]; rfl)
  have g1 : g j = 1 := mul_left_cancel₀ j0 (by rw [← hg, mul_one])
  have e : g none • x = Z *ᵥ fun i => g (some i) := smul_right_injective _ j0 (by
    simp only [smul_smul, ← hg, hf, ← mulVec_smul]
    congr 1
    exact funext fun i => hg _)
  by_cases u : IsUnit (g none)
  · obtain ⟨u, hu⟩ := u
    exact .inl ⟨u⁻¹.val • fun i => g (some i), by rw [mulVec_smul, ← e, smul_smul, ← hu]; simp⟩
  · cases j with
    | none => exact absurd (g1 ▸ isUnit_one) u
    | some j => exact .inr ⟨_, _, j, (tiltNorm_le_one₃ _).lt_of_ne fun h => u ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 h), g1, e⟩

theorem iR_padicInt_surjective₂ : Function.Surjective (iR p ℤ_[p]) := fun r => by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (coef_padicInt₂ (p := p))
  have := coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  refine ⟨∑ i, c r i * algebraMap _ _ (e i), h.inj (funext fun j => ?_)⟩
  classical
  simp [← aR_alg, h.lin, h.base, Pi.single_apply]
theorem iB_injective : Function.Injective (iB (p := p) ℤ_[p]) := fun a b e =>
  sub_eq_zero.1 (haus_eq (h := fun k => by
    obtain ⟨I, e', c, h, -⟩ := coord_ex (coef_padicInt₂ (p := p))
    have e1 : iR p ℤ_[p] (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact completedAinf_to_bmaxPlus_injective coef_padicInt₂ e
    by_cases h0 : a - b = 0
    · simp [h0]
    · refine absurd (h.inj (a₁ := 1) (a₂ := 0) (funext fun i => ?_)) fun e2 =>
        one_ne_zero (coeffToCompletedAinf_injective (p := p) coef_padicInt₂ (by simpa using e2))
      have := h.lin (a - b) 1 i
      rw [e1, zero_mul] at this
      simpa [h0] using this.symm) (I := ⊥))

theorem mor_i (m : Mor p ℤ_[p] ℤ_[p]) (a) : m.B (iB _ a) = iB _ (m.f a) := by
  simp [iB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
theorem small_map_of_morphism (m : Mor p ℤ_[p] ℤ_[p]) {k b} (h : IsPowMultipleOfAmax p _ k b) : IsPowMultipleOfAmax p _ k (m.B b) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨m.M z, by simp [Mor.B_alg]⟩
theorem small_zero_iB (a : Ainf p) : IsPowMultipleOfAmax p _ 0 (iB ℤ_[p] a) := ⟨aM p _ (iR p _ a), by simp [iB, rB]⟩
theorem eq_zero_of_forall_small₂ {b : B0 p} (h : ∀ k, IsPowMultipleOfAmax p _ k b) : b = 0 := by
  obtain ⟨z, rfl⟩ := h 0
  rw [M_haus (z := z) fun n => ?_]; · simp
  obtain ⟨y, e⟩ := h n
  exact ⟨y, amax_to_bmaxPlus_injective (by simpa using e)⟩
theorem exists_pow_mul_small_of_finite {ι : Type} [Finite ι] (f : ι → B0 p) : ∃ c, ∀ i, IsPowMultipleOfAmax p _ 0 ((p : B0 p) ^ c * f i) := by
  choose n z h using fun i => exists_p_pow_mul_eq_mB (f i)
  obtain ⟨c, hc⟩ := (Set.finite_range n).bddAbove
  refine ⟨c, fun i => ⟨p ^ (c - n i) * z i, ?_⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hc ⟨i, rfl⟩)
  simp only [hd, Nat.add_sub_cancel_left, map_mul, map_pow, map_natCast, pow_zero, one_mul, pow_add]
  erw [← h i]; ring
theorem sm0 {b : B0 p} : IsPowMultipleOfAmax p _ 0 b ↔ b ∈ (mB p ℤ_[p]).range := by simp [IsPowMultipleOfAmax, eq_comm]

theorem lift_p {x : Fin N → Ainf p} (h : c0 ∘ x = 0) : ∃ x', x = (p : Ainf p) • x' := by
  choose y hy using fun i => (p_dvd_iff (x i)).2 (congrFun h i)
  exact ⟨y, funext hy⟩
variable {P : Matrix (Fin N) (Fin N) (B0 p)}
theorem i_mv (Z : Matrix (Fin N) (Fin N) (Ainf p)) (a) : iB _ ∘ (Z *ᵥ a) = Z.map (iB ℤ_[p]) *ᵥ (iB _ ∘ a) :=
  funext fun _ => RingHom.map_mulVec _ _ _ _
theorem i_smul (a : Ainf p) (x : Fin N → Ainf p) : iB ℤ_[p] ∘ (a • x) = iB ℤ_[p] a • (iB _ ∘ x) :=
  funext fun _ => map_mul _ _ _
theorem i_sub (y x : Fin N → Ainf p) : iB ℤ_[p] ∘ (y - x) = iB _ ∘ y - (iB _ ∘ x) :=
  funext fun _ => map_sub _ _ _
theorem mv_smul (b : B0 p) (y : Fin N → B0 p) : P *ᵥ (b • y) = b • P *ᵥ y := mulVec_smul _ _ _

theorem step (Z : Matrix (Fin N) (Fin N) (Ainf p)) (W : Matrix (Fin N) (Fin N) (B0 p))
    (h : Z.map (iB _) = P * W) : (∀ x ∈ PeriodIntersectionModule P, ∃ a, ∃ x' ∈ PeriodIntersectionModule P, x = Z *ᵥ a + (p : Ainf p) • x') ∨
    ∃ (Z' : Matrix (Fin N) (Fin N) (Ainf p)) (W' : Matrix (Fin N) (Fin N) (B0 p)),
      Z'.map (iB _) = P * W' ∧ (W.map πB).det = p * (W'.map πB).det := by
  obtain ⟨q, hq⟩ := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])
  have sat : ∀ (x : Fin N → Ainf p) y, iB _ ∘ ((p : Ainf p) • x) = P *ᵥ y →
      iB _ ∘ x = P *ᵥ (q⁻¹.val • y) := fun x y e => by
    rw [mulVec_smul, ← e, i_smul, smul_smul, map_natCast, ← hq]; simp
  have red : ∀ a : Fin N → Fl p, c0 ∘ (Z *ᵥ fun i => tm (a i)) = Z.map c0 *ᵥ a := fun a =>
    funext fun i => (RingHom.map_mulVec _ _ _ _).trans (by simp [Function.comp_def])
  by_cases g : ∀ x ∈ PeriodIntersectionModule P, ∃ a, c0 ∘ x = Z.map c0 *ᵥ a
  · refine .inl fun x hx => ?_
    obtain ⟨a, ha⟩ := g x hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨x', e⟩ := lift_p (x := x - Z *ᵥ fun i => tm (a i)) (funext fun i => 
      (map_sub c0 _ _).trans (sub_eq_zero.2 (congrFun (ha.trans (red a).symm) i)))
    exact ⟨_, x', ⟨_, sat x' (y - W *ᵥ _) (by rw [← e, i_sub, i_mv, h, hy, mulVec_sub, mulVec_mulVec])⟩,
      by rw [← e, add_sub_cancel]⟩
  push Not at g
  obtain ⟨x, ⟨y, hy⟩, g⟩ := g
  obtain ⟨a₀, a, j, h0, h1, e⟩ := (rel (Z.map c0) (c0 ∘ x)).resolve_left fun ⟨a, e⟩ => g a e
  obtain ⟨x', e'⟩ := lift_p (x := (Z *ᵥ fun i => tm (a i)) - tm a₀ • x) (funext fun i => 
    (map_sub c0 _ _).trans (sub_eq_zero.2 ((congrFun ((red a).trans e.symm) i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, coeffZero_teichmuller]; rfl))))
  have e2 := sat x' (W *ᵥ (iB _ ∘ fun i => tm (a i)) - iB _ (tm a₀) • y) (by
    rw [← e', i_sub, i_mv, h, i_smul, hy, mulVec_sub, mulVec_mulVec, mv_smul])
  refine .inr ⟨Z.updateCol j x', W.updateCol j _, by rw [mul_updateCol, ← e2, ← h, map_updateCol], ?_⟩
  have z : πB (iB ℤ_[p] (tm a₀)) = 0 := by
    rw [πB, mor_i]
    change iB _ (piA p _) = _
    rw [show piA p (tm a₀) = tm (pi0 p a₀) from WittVector.map_teichmuller _ _ _, pi0_small fl1 h0, tm,
      WittVector.teichmuller_zero, map_zero]
  rw [map_updateCol, ← det_updateCol_smul]
  have := det_updateCol_sum (W.map πB) j fun i => πB (iB _ (tm (a i)))
  simp only [h1, map_one, one_smul] at this
  rw [← this]
  congr 2
  ext k
  have hq' : (p : B0 p) * πB q⁻¹.val = 1 := by rw [← map_natCast πB, ← map_mul, ← hq]; simp
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, ← mul_assoc, hq', one_mul,
    Pi.sub_apply, map_sub, z, zero_mul, sub_zero, mulVec, dotProduct, map_sum, map_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gen (c : ℕ) (hb : ∀ (x : Fin N → Ainf p) y, iB _ ∘ x = P *ᵥ y → ∀ i, IsPowMultipleOfAmax p _ 0 ((p : B0 p) ^ c * y i))
    (Z₀ : Matrix (Fin N) (Fin N) (Ainf p)) (W₀ : Matrix (Fin N) (Fin N) (B0 p))
    (h₀ : Z₀.map (iB _) = P * W₀) (hu : IsUnit W₀.det) :
    ∃ (Z : Matrix (Fin N) (Fin N) (Ainf p)) (W : Matrix (Fin N) (Fin N) (B0 p)),
      Z.map (iB _) = P * W ∧ ∀ x ∈ PeriodIntersectionModule P, ∃ a, x = Z *ᵥ a := by
  suffices ∃ (Z : Matrix (Fin N) (Fin N) (Ainf p)) (W : Matrix (Fin N) (Fin N) (B0 p)),
      Z.map (iB _) = P * W ∧ ∀ x ∈ PeriodIntersectionModule P, ∃ a, ∃ x' ∈ PeriodIntersectionModule P, x = Z *ᵥ a + (p : Ainf p) • x' by
    obtain ⟨Z, W, h, g⟩ := this
    have := A_complete (p := p)
    have := complete_span (J0 p) p_mem_J
    have := z_pi (ι := Fin N) (p : Ainf p)
    exact ⟨Z, W, h, z_surj (fun _ : Fin N => (p : Ainf p)) (fun _ : Fin N => (p : Ainf p))
      (mulVecLin Z).toAddMonoidHom (fun x => mulVec_smul Z (p : Ainf p) x) (· ∈ PeriodIntersectionModule P)
      fun x hx => let ⟨a, x', h1, h2⟩ := g x hx; ⟨a, x', h1, h2⟩⟩
  by_contra! hn
  have key : ∀ k (Z : Matrix (Fin N) (Fin N) (Ainf p)) (W : Matrix (Fin N) (Fin N) (B0 p)),
      Z.map (iB _) = P * W → IsPowMultipleOfAmax p _ k (((p : B0 p) ^ c) ^ N * (W.map πB).det) := fun k => by
    induction k with
    | zero =>
      intro Z W h
      have := det_smul (W.map πB) ((p : B0 p) ^ c)
      rw [Fintype.card_fin] at this
      rw [← this, sm0]
      choose z hz using fun i j => sm0.1 (small_map_of_morphism (mP p) (hb (fun i => Z i j) (fun i => W i j)
        (funext fun i => congrFun (congrFun h i) j) i))
      refine ⟨(Matrix.of z).det, ?_⟩
      rw [RingHom.map_det]
      congr 1
      ext i j
      simpa [πB] using hz i j
    | succ k ih =>
      intro Z W h
      obtain ⟨Z', W', h1, h2⟩ := (step Z W h).resolve_left fun g => by
        obtain ⟨x, hx, e⟩ := hn Z W h
        obtain ⟨a, x', h3, h4⟩ := g x hx
        exact e a x' h3 h4
      obtain ⟨z, hz⟩ := ih Z' W' h1
      exact ⟨z, by rw [h2, mul_left_comm, hz]; ring⟩
  refine (((isUnit_p_bmaxPlusWithCoefficients.pow c).pow N).mul (hu.map πB)).ne_zero ?_
  rw [RingHom.map_det]
  exact eq_zero_of_forall_small₂ fun k => key k Z₀ W₀ h₀
end
end BreuilKisin.FreenessAndGeneration
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.O Ideal

namespace BreuilKisin.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K E : PadicCoeffField p} {v : Fl p}
theorem mem_J0_pow_of_SmB_iB {a : Ainf p} {k : ℕ} (h : IsPowMultipleOfAmax p _ k (iB ℤ_[p] a)) : a ∈ J0 p ^ k := by
  obtain ⟨z, hz⟩ := h
  have h1 : iR p ℤ_[p] a ∈ CompletedAinfIdeal p _ ^ k := aM_dvd G.coef_padicInt₂ ⟨z, amax_to_bmaxPlus_injective (by rw [map_mul, map_pow, map_natCast]; exact hz)⟩
  rw [CompletedAinfIdeal, ← Ideal.map_pow] at h1
  obtain ⟨b, hb, e⟩ := (mem_map_iff_of_surjective _ FreenessAndGeneration.iR_padicInt_surjective₂).1 h1
  rwa [← FreenessAndGeneration.iB_injective (congrArg (rB p _) e)]
def SO (E : PadicCoeffField p) (S₀ : Subring (Ainf p)) : Subalgebra (OE E) (IntegersTensorAinf E) :=
  Algebra.adjoin _ (iT E '' S₀)
theorem SO_eq (S₀ : Subring (Ainf p)) (h : (S₀ : Set (Ainf p)) = Sfr K v) :
    Subalgebra.toSubmodule (SO E S₀) = BreuilKisinCoeffSubmodule K E v := by
  rw [SO, Algebra.adjoin_eq_span, BreuilKisinCoeffSubmodule, ← h]
  congr 1
  exact congrArg SetLike.coe (Submonoid.closure_eq (S₀.map (iT E)).toSubmonoid)
theorem SO_i {S₀ : Subring (Ainf p)} {a} (h : a ∈ S₀) : iT E a ∈ SO E S₀ :=
  Algebra.subset_adjoin ⟨a, h, rfl⟩
theorem exists_semilinear_tensor_retraction (S₀ : Subring (Ainf p)) (h : (S₀ : Set (Ainf p)) = Sfr K v)
    (hz : ∀ z : ℤ_[p], algebraMap _ _ z ∈ S₀) {l} (hl : IsBoundedPowerSeriesFunctional K v l) :
    ∃ (lA : Ainf p →+ Ainf p) (lT : IntegersTensorAinf E →+ IntegersTensorAinf E), (∀ a, iB _ (lA a) = l (iB _ a)) ∧
      (∀ s ∈ S₀, ∀ a, lA (s * a) = s * lA a) ∧ (∀ o a, lT (o ⊗ₜ a) = o ⊗ₜ lA a) ∧
      (∀ t, lT t ∈ SO E S₀) ∧ ∀ s ∈ SO E S₀, ∀ t, lT (s * t) = s * lT t := by
  choose f f1 f2 using hl.int
  have lin : ∀ s ∈ S₀, ∀ a, f (s * a) = s * f a := fun s hs a => FreenessAndGeneration.iB_injective (by
    rw [← f2, map_mul (iB ℤ_[p]), map_mul (iB ℤ_[p]), ← f2]
    exact hl.lin _ (fun k => ⟨0, iB _ s, s, h ▸ hs, by simp, 0, by simp⟩) _)
  let lA : Ainf p →ₗ[ℤ_[p]] Ainf p := ⟨⟨f, fun a b => FreenessAndGeneration.iB_injective (by simp only [← f2, map_add])⟩,
    fun z a => by simpa [Algebra.smul_def] using lin _ (hz z) a⟩
  refine ⟨lA, (lA.lTensor (OE E)).toAddMonoidHom, fun a => (f2 a).symm, lin, fun _ _ => rfl,
    fun t => ?_, fun s hs => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul o a =>
      have := (SO E S₀).smul_mem (SO_i (a := f a) (show f a ∈ (S₀ : Set (Ainf p)) from h ▸ f1 a)) o
      simpa [ainfInclusion_eq_one_tmul, lA, TensorProduct.smul_tmul'] using this
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul o a => simpa [ainfInclusion_eq_one_tmul, lA] using congrArg (o ⊗ₜ[ℤ_[p]] ·) (lin s hs a)
      | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | algebraMap o =>
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul o a => simp
      | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | add x y _ _ a b => exact fun t => by simp only [add_mul, map_add, a, b]
    | mul x y _ _ a b => exact fun t => by simp only [mul_assoc, a, b]

variable {n N : ℕ}
def ColumnCombination (z : Fin N → Fin n → IntegersTensorAinf E) : (Fin N → Ainf p) →+ Fin n → IntegersTensorAinf E :=
  ⟨⟨fun a => ∑ k, iT E (a k) • z k, by simp⟩, fun a b => by simp [add_smul, Finset.sum_add_distrib]⟩
theorem Lz_eq_sum_iT_smul (z : Fin N → Fin n → IntegersTensorAinf E) (a) : ColumnCombination z a = ∑ k, iT E (a k) • z k := rfl
theorem Lz_smul_eq_iT_smul (z : Fin N → Fin n → IntegersTensorAinf E) (b a) : ColumnCombination z (b • a) = iT E b • ColumnCombination z a := by
  simp [Lz_eq_sum_iT_smul, Finset.smul_sum, smul_smul]

set_option maxHeartbeats 800000 in
theorem free [FiniteDimensional ℚ_[p] E] {u : Fl p} (hu : Un K u) (hS : T.BreuilKisinRingAll p) (hP : T.Proj p)
    (z : Fin N → Fin n → IntegersTensorAinf E) (inj : Function.Injective (ColumnCombination z))
    (st : ∀ (o : OE E) k, ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ algebraMap _ (IntegersTensorAinf E) o • z k = ColumnCombination z s)
    (sat : ∀ w a, (p : IntegersTensorAinf E) • w = ColumnCombination z a → ∃ a', w = ColumnCombination z a') :
    ∃ y : Fin n → Fin n → IntegersTensorAinf E, (∀ j, ∃ σ : Fin N → IntegersTensorAinf E, (∀ k, σ k ∈ BreuilKisinCoeffSubmodule K E (u ^ p)) ∧
      y j = ∑ k, σ k • z k) ∧
      ∀ k, ∃ σ : Fin n → IntegersTensorAinf E, (∀ j, σ j ∈ BreuilKisinCoeffSubmodule K E (u ^ p)) ∧ z k = ∑ j, σ j • y j := by
  obtain ⟨S₀, h0⟩ := (hS K u hu).ring p (Fact.out : p.Prime).pos
  have hz : ∀ z : ℤ_[p], algebraMap _ _ z ∈ S₀ := fun z => by
    change _ ∈ (S₀ : Set (Ainf p))
    rw [h0]
    refine (hS K u hu).closed p (Fact.out : p.Prime).pos _ fun k => ⟨(z.appr k : ℕ), h0 ▸ natCast_mem S₀ _, ?_⟩
    obtain ⟨c, hc⟩ := mem_span_singleton'.1 (PadicInt.appr_spec k z)
    rw [← map_natCast (algebraMap ℤ_[p] (Ainf p)), ← map_sub, ← hc, map_mul, map_pow, map_natCast]
    exact mul_mem_left _ _ (pow_mem_pow p_mem_J k)
  obtain ⟨⟨J, e, l, l1, l2⟩, ⟨l₀, k1, k2⟩, -⟩ := hP K u hu
  have := valRing (fl1 (p := p))
  have := J_fin (E := E)
  have : Nonempty (SpecialFibreComponents E) := ⟨jS E.val⟩
  have mem : ∀ s, s ∈ (SO E S₀).toSubring ↔ s ∈ BreuilKisinCoeffSubmodule K E (u ^ p) := fun s => by
    rw [← SO_eq S₀ h0]; rfl
  simp only [← mem]
  refine gen' _ (fun ψ : SpecialFibreComponents E => (IsLocalRing.maximalIdeal (Fl p)).comap (red ψ).toRingHom)
    (fun _ => comap_isPrime _ _) (fun s hs h => ?_) z fun ψ σ hσ => ?_
  · obtain ⟨t, ht⟩ := (unit_of_red s fun ψ => by_contra (h ψ)).exists_right_inv
    obtain ⟨lA, lT, a1, -, a3, a4, a5⟩ := exists_semilinear_tensor_retraction (E := E) S₀ h0 hz k1
    have : lA 1 = 1 := FreenessAndGeneration.iB_injective (by rw [a1, map_one, k2])
    exact ⟨_, a4 t, by rw [← a5 _ hs, ht, Algebra.TensorProduct.one_def, a3, this]⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1) → Fin n → IntegersTensorAinf E, ∀ i, x i = ∑ k, σ i k • z k := ⟨_, fun _ => rfl⟩
    simp only [← hx]
    obtain ⟨a, ⟨i, hi⟩, ha⟩ := rel fun i j => red ψ (x i j)
    classical
    choose t ht using fun i => red_surj (E := E) (Pi.single ψ (a i))
    obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
    choose w hw using fun j => (red_ker' hϖ ((∑ i, t i • x i) j)).1 fun ψ' => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ht]
      by_cases h : ψ' = ψ
      · subst h; simpa using congrFun ha j
      · simp [Pi.single_eq_of_ne h]
    obtain ⟨j, hj⟩ : ∃ j, ∀ (lA : Ainf p →+ Ainf p) (lT : IntegersTensorAinf E →+ IntegersTensorAinf E),
        (∀ a, iB _ (lA a) = l j (iB _ a)) → (∀ o a, lT (o ⊗ₜ a) = o ⊗ₜ lA a) →
        IsUnit (red ψ (lT (t i))) := by
      by_contra hn
      push Not at hn
      choose lA lT a1 a2 a3 using hn
      have key : ∀ t : IntegersTensorAinf E, ∃ F₀ : Finset J, ∀ F ⊇ F₀,
          red ψ (t - ∑ j ∈ F, iT E (e j) * lT j t) ∈ IsLocalRing.maximalIdeal (Fl p) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => exact ⟨∅, by simp⟩
        | tmul o b =>
          refine (l2 (iB _ b) 1).2.imp fun F₀ h F hF => ?_
          have h1 := mem_J0_pow_of_SmB_iB (a := b - ∑ j ∈ F, e j * lA j b) (k := 1) (by
            simp only [map_sub, map_sum, map_mul, a1]; exact h F hF)
          rw [pow_one, mem_J] at h1
          have : red ψ (o ⊗ₜ b - ∑ j ∈ F, iT E (e j) * lT j (o ⊗ₜ b)) =
              ψ o * c0 (b - ∑ j ∈ F, e j * lA j b) := by
            simp only [a2, red_tmul, reduction_ainfInclusion, mul_sub, Finset.mul_sum, map_sub, map_sum, map_mul,
              mul_left_comm (ψ o)]
          rw [this]
          refine mul_mem_left _ _ fun h2 => ?_
          have := (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 (isUnit_of_dvd_unit h1 h2)
          exact (norm_p_lt (p := p)).ne (tiltNorm_pFlat₄.symm.trans this)
        | add a b ha hb =>
          obtain ⟨F₁, h1⟩ := ha
          obtain ⟨F₂, h2⟩ := hb
          refine ⟨F₁ ∪ F₂, fun F hF => ?_⟩
          have := add_mem (h1 F (Finset.subset_union_left.trans hF)) (h2 F (Finset.subset_union_right.trans hF))
          simp only [map_add, mul_add, Finset.sum_add_distrib, map_sub] at this ⊢
          convert this using 1; ring
      obtain ⟨F, hF⟩ := key (t i)
      have h3 := add_mem (hF F le_rfl) (sum_mem (t := F) fun j _ =>
        mul_mem_left (IsLocalRing.maximalIdeal (Fl p)) (red ψ (iT E (e j))) (a3 j))
      simp only [map_sub, map_sum, map_mul, sub_add_cancel, ht, Pi.single_eq_same, hi] at h3
      exact h3 isUnit_one
    obtain ⟨lA, lT, a1, a2, a3, a4, a5⟩ := exists_semilinear_tensor_retraction (E := E) S₀ h0 hz (l1 j)
    let R : (Fin n → IntegersTensorAinf E) → (Fin n → IntegersTensorAinf E) → Prop := fun w w' =>
      ∃ a, w = ColumnCombination z a ∧ w' = ColumnCombination z (lA ∘ a)
    have R0 : R 0 0 := ⟨0, by simp, by rw [show lA ∘ (0 : Fin N → _) = 0 from funext fun _ => map_zero _]; simp⟩
    have Ra : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d) := by
      rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
      exact ⟨a + b, by simp, by rw [← map_add]; congr 1; funext k; simp⟩
    have Rs : ∀ {ι : Type} (s : Finset ι) (f g : ι → _), (∀ i, R (f i) (g i)) →
        R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun s f g h =>
      Finset.sum_hom_rel R0 fun i _ _ k => Ra (h i) k
    have Rz : ∀ t k, R (t • z k) (lT t • z k) := fun t k => by
      induction t using TensorProduct.induction_on with
      | zero => simpa using R0
      | tmul o b =>
        obtain ⟨s, s1, s2⟩ := st o k
        have : ∀ b, (o ⊗ₜ[ℤ_[p]] b : IntegersTensorAinf E) • z k = ColumnCombination z (b • s) := fun b => by
          rw [Lz_smul_eq_iT_smul, ← s2, smul_smul]; simp [ainfInclusion_eq_one_tmul]
        refine ⟨b • s, this b, ?_⟩
        rw [a3, this]; congr 1; funext i
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_comm _ (s i)]
        exact (a2 _ (show s i ∈ (S₀ : Set (Ainf p)) from h0 ▸ s1 i) b).symm
      | add a b ha hb => simpa [add_smul] using Ra ha hb
    have Rm : ∀ t i, R (t • x i) (lT t • x i) := fun t i => by
      rw [hx, Finset.smul_sum, Finset.smul_sum]
      refine Rs _ _ _ fun k => ?_
      have := Rz (σ i k * t) k
      rw [smul_smul, smul_smul, mul_comm t, mul_comm (lT t)]
      rwa [a5 _ (hσ i k)] at this
    obtain ⟨b, b1, b2⟩ := Rs Finset.univ _ _ fun i => Rm (t i) i
    obtain ⟨ϖ', hp⟩ := u_dvd_p hϖ
    have e1 : ∑ i, t i • x i = algebraMap _ (IntegersTensorAinf E) ϖ • w := funext hw
    obtain ⟨c, hc⟩ : ∃ c, (p : IntegersTensorAinf E) • w = ColumnCombination z c := by
      obtain ⟨c, c1, -⟩ := Rs Finset.univ _ _ fun i => Rm (algebraMap _ _ ϖ' * t i) i
      refine ⟨c, c1.symm.trans ?_ |>.symm⟩
      simp only [← smul_smul (algebraMap _ (IntegersTensorAinf E) ϖ'), ← Finset.smul_sum]
      rw [e1, smul_smul, ← map_mul, mul_comm, ← hp, map_natCast]
    obtain ⟨c', rfl⟩ := sat w c hc
    obtain ⟨d, d1, d2⟩ := Rs Finset.univ _ _ fun k => Rz (algebraMap _ _ ϖ * iT E (c' k)) k
    have e2 : b = d := inj (by
      rw [← b1, ← d1, e1, Lz_eq_sum_iT_smul, Finset.smul_sum]; simp only [smul_smul])
    refine ⟨fun i => lT (t i), fun k => lT (algebraMap _ _ ϖ * iT E (c' k)), fun i => a4 _,
      ⟨i, fun h => h (hj lA lT a1 a3)⟩, fun k => ⟨a4 _, ?_⟩, b2.trans (e2 ▸ d2.symm)⟩
    beta_reduce
    rw [a5 _ ((SO E S₀).algebraMap_mem ϖ)]
    refine mul_mem_right _ _ ?_
    change red ψ (algebraMap _ _ ϖ) ∈ IsLocalRing.maximalIdeal (Fl p)
    rw [red_aT, J_small ψ hϖ.2.2.1]; exact zero_mem _
end
end BreuilKisin.E
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.O Ideal

namespace BreuilKisin.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K E : PadicCoeffField p} {u : Fl p} {N h n : ℕ}
theorem a_i (z : ℤ_[p]) : aB ℤ_[p] z = iB (p := p) _ (algebraMap _ _ z) :=
  congrArg (rB p _) (aR_alg (A := ℤ_[p]) z)
theorem mu_ne : iB ℤ_[p] (mu p) ≠ 0 := fun h => mu_c0 (p := p) (by
  rw [FreenessAndGeneration.iB_injective (h.trans (map_zero _).symm), map_zero])
theorem Bs.left_cancel_map {P} (b : Bs h P) {c c' : Matrix (Fin N) (Fin N) (B0 p)}
    (e : b.Z.map (iB _) * c = b.Z.map (iB _) * c') : c = c' := by
  have nz := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h (mu_ne (p := p)))
  have ZY : b.Z.map (iB ℤ_[p]) * b.Y.map (iB _) = iB ℤ_[p] (mu p) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [← Matrix.map_mul, b.ZY, map_smul', map_pow]
  have e3 := congrArg (b.Y.map (iB ℤ_[p]) * ·) e
  simp only [← Matrix.mul_assoc, mul_comm_of_smul nz ZY, Matrix.smul_mul, Matrix.one_mul] at e3
  exact smul_cancel nz e3
theorem Bs.mul_inv_eq_basis_map {P : Matrix (Fin N) (Fin N) (B0 p)} (b : Bs h P) : P * b.X⁻¹.val = b.Z.map (iB _) :=
  (congrArg (· * b.X⁻¹.val) b.ZX.symm).trans (Units.mul_inv_cancel_right _ _)
theorem Bs.conj {P} (b : Bs h P) (α : Matrix (Fin N) (Fin N) ℤ_[p]) (g : Γ p) (β)
    (e : α.map (aB _) * P.map (gB _ g) = P * β) : ∃ c, α.map (algebraMap _ _) * b.Z.map (σA g) = b.Z * c ∧
      c.map (iB _) = b.X.val * β * b.X⁻¹.val.map (gB _ g) := by
  have e1 : (α.map (algebraMap _ _) * b.Z.map (σA g)).map (iB ℤ_[p]) = P * (β * b.X⁻¹.val.map (gB _ g)) := by
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.map_mul, BreuilKisin.E.Bs.mul_inv_eq_basis_map b, Matrix.map_mul]
    congr 1 <;> ext1 i j
    exacts [(a_i _).symm, (g_i _ _).symm]
  generalize α.map (algebraMap _ _) * b.Z.map (σA g) = M at e1 ⊢
  choose c hc using fun j => b.gen (fun i => M i j)
    ⟨fun i => (β * b.X⁻¹.val.map (gB _ g)) i j, funext fun i => congrFun (congrFun e1 i) j⟩
  have e2 : M = b.Z * (Matrix.of c)ᵀ := Matrix.ext fun i j => by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hc j) i
  refine ⟨_, e2, Bs.left_cancel_map b ?_⟩
  rw [← Matrix.map_mul, ← e2, e1, ← Matrix.mul_assoc _ (b.X.val * β), ← Matrix.mul_assoc _ b.X.val, b.ZX,
    Matrix.mul_assoc]
theorem dvd_int (hR : T.PeriodRingPropertiesAll p) {v : Fl p} (hv : v ≠ 0) {a : Ainf p}
    (e : iB ℤ_[p] (mu p * tm v) ∣ iB _ a) : mu p * tm v ∣ a := by
  have R := hR _ (G.coef_padicInt₂ (p := p))
  have k : ∀ {x y}, iR p ℤ_[p] x ∣ iR p _ y → x ∣ y := fun {x y} ⟨c, hc⟩ => by
    obtain ⟨c, rfl⟩ := FreenessAndGeneration.iR_padicInt_surjective₂ c
    exact ⟨c, FreenessAndGeneration.iB_injective (congrArg (rB p _) (hc.trans (map_mul _ _ _).symm))⟩
  rw [map_mul] at e
  obtain ⟨c, rfl⟩ := k (R.dvdOfTeichmullerDvd v _ hv ((dvd_mul_left _ _).trans e))
  have h0 : iB ℤ_[p] (tm v) ≠ 0 := fun h => hv (by
    rw [← coeffZero_teichmuller v, FreenessAndGeneration.iB_injective (h.trans (map_zero _).symm), map_zero])
  rw [map_mul, mul_comm, mul_dvd_mul_iff_left h0] at e
  rw [mul_comm]
  exact mul_dvd_mul_left _ (k (by simpa using R.mu_int 1 (iR p _ c) (by simpa using e)))
theorem iB_mem_rigidDiscClosure {v : Fl p} {s} (h : s ∈ Sfr K v) : iB _ s ∈ RigidDiscClosure K v :=
  fun _ => ⟨0, iB _ s, s, h, by simp, 0, by simp⟩
theorem gal_S (hR : T.PeriodRingPropertiesAll p) (hS : T.BreuilKisinRingAll p) (hu : Un K u) {g} (hg : g ∈ K.fixingSubgroup) {s : IntegersTensorAinf E}
    (hs : s ∈ BreuilKisinCoeffSubmodule K E (u ^ p)) : ∃ V, coeffTensorMap _ (σA g) s = s + iT E (mu p * tm (u ^ p)) * V ∧
      (σF g u = u → V = 0) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨k1, k2⟩ := (hS K u hu).gal _ (iB_mem_rigidDiscClosure ha) g hg
    rw [g_i] at k1 k2
    by_cases e : σF g u = u
    · exact ⟨0, by simp [coeffTensorMap, FreenessAndGeneration.iB_injective (k2 e)], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := dvd_int hR (pow_ne_zero _ (nF_lt_one_and_ne_zero_of_Un hu).2) (a := σA g a - a)
        (by rw [map_sub]; exact k1)
      refine ⟨iT E c, ?_, fun x => (e x).elim⟩
      rw [← map_mul, ← hc]; simp [coeffTensorMap, ainfInclusion_eq_one_tmul, TensorProduct.tmul_sub]
  | zero => exact ⟨0, by simp, fun _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨V, a1, a2⟩ := ha
    obtain ⟨V', b1, b2⟩ := hb
    exact ⟨V + V', by rw [map_add, a1, b1]; ring, fun e => by simp [a2 e, b2 e]⟩
  | smul o a _ ha =>
    obtain ⟨V, a1, a2⟩ := ha
    exact ⟨o • V, by rw [map_smul, a1, smul_add, mul_smul_comm], fun e => by simp [a2 e]⟩

structure GeneratingColumnData (K E : PadicCoeffField p) (u : Fl p) (n N h : ℕ) (ρ : Γ p → GL (Fin n) (OE E))
    (Z : Matrix (Fin n) (Fin N) (IntegersTensorAinf E)) : Prop where
  inj : Function.Injective (ColumnCombination Zᵀ)
  st : ∀ (o : OE E) k, ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ algebraMap _ (IntegersTensorAinf E) o • Zᵀ k = ColumnCombination Zᵀ s
  sat : ∀ w a, (p : IntegersTensorAinf E) • w = ColumnCombination Zᵀ a → ∃ a', w = ColumnCombination Zᵀ a'
  Y : ∃ Y : Matrix (Fin N) (Fin n) (IntegersTensorAinf E), Z * Y = iT E (mu p) ^ h • (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
  phi : ∃ 𝒜 ℬ : Matrix (Fin N) (Fin N) (Ainf p), (∀ i j, 𝒜 i j ∈ Sfr K (u ^ p)) ∧
    Z.map (coeffTensorMap _ φA) = Z * 𝒜.map (iT E) ∧ 𝒜 * ℬ = φA (xi p) ^ h • (1 : Matrix (Fin N) (Fin N) _)
  gal : ∀ g ∈ K.fixingSubgroup, ∃ U : Matrix (Fin N) (Fin N) (IntegersTensorAinf E),
    ((ρ g).val.map (algebraMap _ _) : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) *
      (Z.map (coeffTensorMap _ (σA g)) : Matrix (Fin n) (Fin N) (IntegersTensorAinf E)) =
      Z * (1 + iT E (mu p * tm (u ^ p)) • U) ∧ (σF g u = u → U = 0)

set_option maxHeartbeats 800000 in
theorem ex_zd [FiniteDimensional ℚ_[p] E] (hR : T.PeriodRingPropertiesAll p) (hI : T.PeriodRingInvariantsAll p) (hS : T.BreuilKisinRingAll p) (hW : T.WkR p)
    (hO : T.Ops p) (hD : T.Desc p) (hu : Un K u) {ρ : Γ p → GL (Fin n) (OE E)}
    (ad : IsCrystallineWithBasis K.fixingSubgroup ρ h) : ∃ N Z, GeneratingColumnData K E u n N h ρ Z := by
  obtain ⟨P, Q, i1, i2⟩ := ad
  let e := Module.finBasis ℤ_[p] (OE E)
  obtain ⟨r, r₀, c, c1, c2, c3, c4, -, c6⟩ := hO.res _ n _ e
  obtain ⟨π, hπ⟩ := ex_per hI hu.1 (h := h) (ρ := fun g => Units.map r₀.toMonoidHom (ρ g)) (P := r P)
    (Q := r Q) (fun g hg => by
      rw [← c4]; erw [← c3]; rw [← map_mul, i1 g hg]) (by
      rw [← map_mul, i2, ← c6, map_pow, coeffMap_period_t])
  obtain ⟨b, b1, b2⟩ := hD K u _ h _ π hu
  have S := hS K u hu
  let cT : (Fin (n * _) → Ainf p) →+ Fin n → IntegersTensorAinf E :=
    ⟨⟨fun y i => ∑ k, e k ⊗ₜ y (finProdFinEquiv (i, k)), by ext; simp⟩, fun a b => by
      ext; simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  have cT_ : ∀ y i, cT y i = ∑ k, e k ⊗ₜ y (finProdFinEquiv (i, k)) := fun _ _ => rfl
  let jT : IntegersTensorAinf E →+* BmaxPlusWithCoefficients p (OE E) := (rB p _).comp (algebraMap _ _)
  have jinj : Function.Injective jT := (completedAinf_to_bmaxPlus_injective (integers_isCoefficientRing E)).comp (integersTensorAinf_to_completedAinf_bijective E).1
  have j1 : ∀ o a, jT (o ⊗ₜ a) = aB _ o * iB _ a := fun o a =>
    (congrArg (rB p _) (alg_tmul o a)).trans (map_mul _ _ _)
  have cj : ∀ y, c (iB _ ∘ y) = jT ∘ cT y := fun y => funext fun i => by
    simp only [c1, Function.comp_apply, cT_, map_sum, j1, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
  have cinj : Function.Injective cT := fun a b h =>
    funext fun i => FreenessAndGeneration.iB_injective (congrFun (c.injective ((cj a).trans ((congrArg _ h).trans (cj b).symm))) i)
  have csur : Function.Surjective cT := fun w => by
    have : ∀ t : IntegersTensorAinf E, ∃ s : Fin _ → Ainf p, t = ∑ k, e k ⊗ₜ s k := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul o a =>
        refine ⟨fun k => e.repr o k • a, ?_⟩
        simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, e.sum_repr]
      | add a b ha hb =>
        obtain ⟨s, rfl⟩ := ha
        obtain ⟨s', rfl⟩ := hb
        exact ⟨s + s', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
    choose s hs using this
    exact ⟨fun x => s (w (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2,
      funext fun i => by simp only [cT_, Equiv.symm_apply_apply, ← hs]⟩
  have csm : ∀ a y, cT (a • y) = iT E a • cT y := fun a y => funext fun i => by
    simp [cT_, Finset.mul_sum, ainfInclusion_eq_one_tmul]
  have cf : ∀ (f : Ainf p →ₐ[ℤ_[p]] Ainf p) y, cT (f ∘ y) = coeffTensorMap _ f ∘ cT y := fun f y =>
    funext fun i => by simp [cT_, coeffTensorMap]
  have cα : ∀ (α : Matrix (Fin n) (Fin n) (OE E)) y, cT ((r₀ α).map (algebraMap _ _) *ᵥ y) =
      α.map (algebraMap _ _) *ᵥ cT y := fun α y => funext fun i => jinj (by
    have := c2 (α.map (aB _)) (iB _ ∘ y)
    rw [c3, cj, show (r₀ α).map (aB ℤ_[p]) = ((r₀ α).map (algebraMap _ _)).map (iB _) from
      Matrix.ext fun _ _ => a_i _, ← FreenessAndGeneration.i_mv, cj] at this
    rw [RingHom.map_mulVec]
    refine (congrFun this i).trans (congrFun (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ?_)) i)
    simp [aT_eq, j1])
  let Z : Matrix (Fin n) (Fin (n * _)) (IntegersTensorAinf E) := (Matrix.of fun k => cT fun i => b.Z i k)ᵀ
  have LZ : ∀ a, ColumnCombination Zᵀ a = cT (b.Z *ᵥ a) := fun a => by
    erw [Lz_eq_sum_iT_smul]; rw [Matrix.mulVec_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [op_smul_eq_smul, csm]; rfl
  have LZ' : ∀ a, Z *ᵥ (iT E ∘ a) = cT (b.Z *ᵥ a) := fun a => by
    rw [← LZ, Matrix.mulVec_eq_sum]; erw [Lz_eq_sum_iT_smul]
    exact Finset.sum_congr rfl fun k _ => op_smul_eq_smul _ _
  have LM : ∀ (c : Matrix (Fin (n * _)) (Fin (n * _)) (Ainf p)) i k, (Z * (c.map (iT E) : Matrix _ _ (IntegersTensorAinf E)) : Matrix _ _ (IntegersTensorAinf E)) i k =
      cT (fun i => (b.Z * c : Matrix _ _ (Ainf p)) i k) i :=
    fun c i k => congrFun (LZ' fun j => c j k) i
  have mu0 : mu p ^ h ∈ nonZeroDivisors (Ainf p) := mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero _ fun h => mu_c0 (p := p) (by rw [h, map_zero]))
  refine ⟨_, Z, fun a a' h => ?_, fun o k => ?_, fun w a h => ?_, ?_, ⟨b.𝒜, b.ℬ, b2, ?_, b.ht⟩,
    fun g hg => ?_⟩
  · have := congrArg (b.Y *ᵥ ·) (cinj ((LZ a).symm.trans (h.trans (LZ a'))))
    simp only [Matrix.mulVec_mulVec, mul_comm_of_smul mu0 b.ZY, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact funext fun i => (mul_cancel_left_mem_nonZeroDivisors mu0).1 (congrFun this i)
  · obtain ⟨s, s1, s2⟩ := Bs.conj b (r₀ (o • 1)) 1 ((r₀ (o • 1)).map (aB _)) (by
      rw [hπ, ← c3, ← map_mul, show (r P).map (gB _ 1) = r P from Matrix.ext fun _ _ => σB_one _,
        ← map_mul, map_smul']; simp)
    obtain ⟨O, o1, o2⟩ := S.closure_subring p (Fact.out : p.Prime).pos
    obtain ⟨W, w1, -⟩ := hW K hu.1
    refine ⟨fun i => s i k, fun i => S.mem_Sfr_of_mem_rigidDiscClosure _ ?_, ?_⟩
    · rw [← o1, ← Matrix.map_apply (f := iB ℤ_[p]), s2]
      simp only [Matrix.mul_apply, Matrix.map_apply, σB_one]
      refine sum_mem fun l _ => mul_mem (sum_mem fun m _ => mul_mem (o1.ge (b1 _ _).1)
        (o2 ⟨0, AddSubgroup.subset_closure ⟨r₀ (o • 1) _ _, 1, w1.le W.one_mem, by
          rw [map_one, pow_zero, one_mul, mul_one]⟩⟩)) (o1.ge (b1 _ _).2)
    · rw [LZ, show b.Z *ᵥ (fun i => s i k) = (r₀ (o • 1)).map (algebraMap _ _) *ᵥ fun i => b.Z i k from
        funext fun i => (congrFun (congrFun s1 i) k).symm.trans (by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, σA_one]), cα, map_smul']
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  · obtain ⟨x, rfl⟩ := csur w
    rw [LZ, ← map_natCast (iT E), ← csm] at h
    obtain ⟨q, hq⟩ := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])
    obtain ⟨a', ha⟩ := b.gen x ⟨q⁻¹.val • b.X⁻¹.val *ᵥ (iB _ ∘ a), by
      rw [FreenessAndGeneration.mv_smul, Matrix.mulVec_mulVec, BreuilKisin.E.Bs.mul_inv_eq_basis_map b, ← FreenessAndGeneration.i_mv, ← cinj h,
        FreenessAndGeneration.i_smul, map_natCast, ← hq, smul_smul, Units.inv_mul, one_smul]⟩
    exact ⟨a', by rw [LZ, ha]⟩
  · choose w hw using fun j => csur (Pi.single j 1)
    refine ⟨(Matrix.of fun j => iT E ∘ (b.Y *ᵥ w j))ᵀ, Matrix.ext fun i j => ?_⟩
    have := congrFun (LZ' (b.Y *ᵥ w j)) i
    rw [Matrix.mulVec_mulVec, b.ZY, Matrix.smul_mulVec, Matrix.one_mulVec, csm, hw] at this
    exact this.trans (by simp [Matrix.one_apply, Pi.single_apply])
  · ext1 i k
    rw [LM, ← b.phi]; exact (congrFun (cf φA fun i => b.Z i k) i).symm
  · obtain ⟨s, s1, s2⟩ := Bs.conj b (r₀ (ρ g).val) g 1 (by rw [Matrix.mul_one]; exact π.inv g hg)
    have k := fun i j => S.gal _ (b1 i j).2 g hg
    have e1 : (s - 1).map (iB ℤ_[p]) = b.X.val * (b.X⁻¹.val.map (gB _ g) - b.X⁻¹.val) := by
      rw [Matrix.map_sub _ (map_sub _), s2, Matrix.map_one _ (map_zero _) (map_one _)]
      simp [Matrix.mul_sub]
    obtain ⟨U, u1, u2⟩ : ∃ U : Matrix _ _ (Ainf p), s = 1 + (mu p * tm (u ^ p)) • U ∧
        (σF g u = u → U = 0) := by
      by_cases e : σF g u = u
      · refine ⟨0, ?_, fun _ => rfl⟩
        rw [show b.X⁻¹.val.map (gB _ g) = b.X⁻¹.val from Matrix.ext fun i j => (k i j).2 e, sub_self,
          Matrix.mul_zero] at e1
        rw [smul_zero, add_zero, ← sub_eq_zero]
        exact Matrix.ext fun i j => FreenessAndGeneration.iB_injective ((congrFun (congrFun e1 i) j).trans (map_zero _).symm)
      · choose U hU using fun i j => dvd_int hR (pow_ne_zero p (nF_lt_one_and_ne_zero_of_Un hu).2) (a := (s - 1) i j) (by
          rw [← Matrix.map_apply (f := iB ℤ_[p]), e1, Matrix.mul_apply]
          exact Finset.dvd_sum fun l _ => (k l j).1.mul_left _)
        exact ⟨Matrix.of U, eq_add_of_sub_eq' (Matrix.ext hU), fun x => (e x).elim⟩
    refine ⟨U.map (iT E), ?_, fun e => by rw [u2 e]; simp⟩
    rw [← map_smul_one, ← Matrix.map_one _ (map_zero (iT E)) (map_one _), ← Matrix.map_add _ (map_add _),
      ← u1]
    ext1 i k
    rw [LM, ← s1]
    exact (congrFun ((cα (ρ g).val (σA g ∘ fun i => b.Z i k)).trans (by rw [cf])) i).symm
end
end BreuilKisin.E
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.O Ideal

namespace BreuilKisin
open E
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def E.ψA : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨Ψ 1, wittVector_map_padicInt _⟩
theorem E.ψφ (a : Ainf p) : ψA (φA a) = a := WittVector.ext fun i => by
  have := tiltRoot_apply_pow 1 (a.coeff i)
  rwa [pow_one] at this
theorem E.φψ (a : Ainf p) : φA (ψA a) = a := WittVector.ext fun i => by
  have := tiltRoot_pow₂ 1 (a.coeff i)
  rwa [pow_one] at this
section
variable {T W : Type} [CommRing T] [CommRing W] {n N : ℕ} {Z B : Matrix (Fin n) (Fin N) T}
  {A Y : Matrix (Fin N) (Fin n) T}
theorem E.L1 (w : T →+* W) {P Q : Matrix (Fin n) (Fin n) T} {x : T} (e : P * Q = x • (1 : Matrix _ _ T))
    (h : IsUnit (w x)) : ∃ u : GL (Fin n) W, u.val = P.map w := by
  obtain ⟨m, hm⟩ := h
  exact IsUnit.of_mul_eq_one (m⁻¹.val • Q.map w) (by
    rw [Matrix.mul_smul, ← Matrix.map_mul, e, map_smul', smul_smul, ← hm]; simp)
theorem E.L2 (φ : T →+* T) {𝒜 ℬ : Matrix (Fin N) (Fin N) T} {μ ξ : T} (nz : μ ∈ nonZeroDivisors T)
    (zz : Z * A * B = Z) (hY : Z * Y = μ • (1 : Matrix (Fin n) (Fin n) T)) (c2 : Z.map φ = Z * 𝒜)
    (c3 : 𝒜 * ℬ = ξ • (1 : Matrix (Fin N) (Fin N) T)) :
    Z * A * (B * Y) = μ • (1 : Matrix (Fin n) (Fin n) T) ∧
    (Z * A).map φ = Z * A * (B * 𝒜 * A.map φ) ∧
    B * 𝒜 * A.map φ * (B.map φ * ℬ * A) = ξ • (1 : Matrix (Fin n) (Fin n) T) := by
  have k1 : Z * A * (B * Y) = μ • (1 : Matrix (Fin n) (Fin n) T) := by rw [← Matrix.mul_assoc, zz, hY]
  have k3 : (Z * A).map φ = Z * A * (B * 𝒜 * A.map φ) := by
    simp only [← Matrix.mul_assoc, zz, Matrix.map_mul, c2]
  refine ⟨k1, k3, ?_⟩
  have : Z * A * (B * 𝒜 * A.map φ * (B.map φ * ℬ * A)) = Z * A * (ξ • (1 : Matrix (Fin n) (Fin n) T)) := by
    rw [← Matrix.mul_assoc, ← k3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, zz, c2,
      Matrix.mul_assoc Z, c3]
    simp
  have e3 := congrArg ((B * Y) * ·) this
  simp only [← Matrix.mul_assoc _ (Z * A), mul_comm_of_smul nz k1, Matrix.smul_mul,
    Matrix.one_mul] at e3
  exact smul_cancel nz e3
theorem E.L3 (γ : T →+* T) {r : Matrix (Fin n) (Fin n) T} {U : Matrix (Fin N) (Fin N) T} {x : T}
    {V : Matrix (Fin N) (Fin n) T} (zz : Z * A * B = Z) (u : r * Z.map γ = Z * (1 + x • U))
    (v : A.map γ = A + x • V) :
    r * (Z * A).map γ = Z * A * (1 + x • (B * (U * A + V + x • (U * V)))) := by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, u, v]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, zz, smul_add]
  abel
end
theorem E.cmap_cmap_eq_self_of_leftInverse {E : PadicCoeffField p} (f g : Ainf p →ₐ[ℤ_[p]] Ainf p) (h : ∀ a, f (g a) = a) (t : IntegersTensorAinf E) :
    coeffTensorMap _ f (coeffTensorMap _ g t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, h]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem E.cmap_mem_breuilKisinCoeffSubmodule {K E : PadicCoeffField p} {v w : Fl p} (f : Ainf p →ₐ[ℤ_[p]] Ainf p)
    (h : ∀ a ∈ Sfr K v, f a ∈ Sfr K w) {s : IntegersTensorAinf E} (hs : s ∈ BreuilKisinCoeffSubmodule K E v) : coeffTensorMap _ f s ∈ BreuilKisinCoeffSubmodule K E w := by
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact Submodule.subset_span ⟨_, h a ha, by simp [coeffTensorMap]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul o a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

set_option maxHeartbeats 800000 in
theorem mainStatement_of_hypotheses₂ (hR : T.PeriodRingPropertiesAll p) (hI : T.PeriodRingInvariantsAll p) (hS : T.BreuilKisinRingAll p) (hW : T.WkR p) (hP : T.Proj p)
    (hO : T.Ops p) (hD : T.Desc p) (hN : T.Int p) : EmertonGeeBreuilKisinModules p := by
  intro n h K E ρ π u e hK hE _ cr ht hπ hu' e1 e2
  have hu : Un K u := ⟨hK, π, hπ, hu'⟩
  obtain ⟨N, Z, z⟩ := ex_zd hR hI hS hW hO hD hu ((hN E n h _ ρ hE cr.1).2 ⟨cr, ht⟩)
  obtain ⟨y, y1, y2⟩ := free hu hS hP Zᵀ z.inj z.st z.sat
  choose σ s1 s2 using y1
  choose τ t1 t2 using y2
  have S := hS K u hu
  obtain ⟨S₀, h0⟩ := S.ring p (Fact.out : p.Prime).pos
  have mem : ∀ s, s ∈ BreuilKisinCoeffSubmodule K E (u ^ p) ↔ s ∈ SO E S₀ := fun s => by rw [← SO_eq S₀ h0]; rfl
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin N) (Fin n) (IntegersTensorAinf E), A = (Matrix.of σ)ᵀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin N) (IntegersTensorAinf E), B = (Matrix.of τ)ᵀ := ⟨_, rfl⟩
  have zz : Z * A * B = Z := by
    have : Z * A = (Matrix.of y)ᵀ := Matrix.ext fun i j => by
      simp [hA, Matrix.mul_apply, s2 j, mul_comm]
    rw [this]; ext1 i k
    have := congrFun (t2 k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply] at this
    simp [hB, Matrix.mul_apply, this, mul_comm]
  have a1 : ∀ i j, A i j ∈ BreuilKisinCoeffSubmodule K E (u ^ p) := fun i j => hA ▸ s1 j i
  have b1 : ∀ i j, B i j ∈ BreuilKisinCoeffSubmodule K E (u ^ p) := fun i j => hB ▸ t1 j i
  obtain ⟨Y, hY⟩ := z.Y
  obtain ⟨𝒜, ℬ, c1, c2, c3⟩ := z.phi
  let φ : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) φA).toRingHom
  let ψ : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) ψA).toRingHom
  let w : IntegersTensorAinf E →+* OE E ⊗[ℤ_[p]] WittVectorsOfTilt p := (coeffTensorMap (OE E) ainfToWittTilt).toRingHom
  have c2' : Z.map φ = Z * 𝒜.map (iT E) := c2
  have ψi : ∀ a, ψ (iT E a) = iT E (ψA a) := fun a => by simp [ψ, coeffTensorMap, ainfInclusion_eq_one_tmul]
  have ψφ' : ∀ t, ψ (φ t) = t := cmap_cmap_eq_self_of_leftInverse _ _ ψφ
  have ψt : ∀ x : Fl p, ψA (tm (x ^ p)) = tm x := fun x => by rw [← frobenius_teichmuller_ainf₂, ψφ]
  have ψμ : ψA (mu p) = mu1 p := by rw [mu, map_sub, ψt, map_one, mu1]
  have nz : iT E (mu p) ^ h ∈ nonZeroDivisors (IntegersTensorAinf E) :=
    mem_nonZeroDivisors_iff_left.2 fun x hx => ainfToWittTilt_inj (by
      have := congrArg (coeffTensorMap _ ainfToWittTilt) hx
      rw [map_mul, map_zero, ← map_pow] at this
      rw [map_zero]
      obtain ⟨m, hm⟩ := unit_ainfToWittTilt (E := E) (x := mu p) mu_c0 h
      erw [← hm] at this
      exact (Units.mul_right_eq_zero m).1 this)
  obtain ⟨k1, k3, k4⟩ := L2 φ (ℬ := ℬ.map (iT E)) (ξ := iT E (φA (xi p)) ^ h) nz zz hY c2' (by
    rw [← Matrix.map_mul, c3, map_smul', map_pow])
  obtain ⟨Y₀, k2⟩ := L1 w (P := (Z * A).map ψ) (Q := (B * Y).map ψ) (x := iT E (mu1 p ^ h)) (by
    rw [← Matrix.map_mul, k1, map_smul', map_pow, ψi, ψμ, map_pow])
    (unit_ainfToWittTilt (E := E) (mu_coeff_zero_ne_zero (fl1 (p := p))) h)
  obtain ⟨𝒜', h𝒜⟩ : ∃ M : Matrix (Fin n) (Fin n) (IntegersTensorAinf E), M = B * 𝒜.map (iT E) * A.map φ := ⟨_, rfl⟩
  rw [← h𝒜] at k3 k4
  have φS : ∀ a ∈ Sfr K (u ^ p), φA a ∈ Sfr K (u ^ p) := fun a ha => S.phi.1.1 (S.phi.2.1 ha)
  refine ⟨Y₀, 𝒜'.map ψ, (B.map φ * ℬ.map (iT E) * A).map ψ,
    fun i j => cmap_mem_breuilKisinCoeffSubmodule ψA (fun a ha => ?_) (v := u ^ p) ?_, ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨b, b1, rfl⟩ := S.phi.1.2.2 ha
    rwa [ψφ]
  · simp only [h𝒜, Matrix.mul_apply, mem]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem ((mem _).1 (b1 _ _))
      (SO_i (h0.ge (c1 _ _)))) ((mem _).1 (cmap_mem_breuilKisinCoeffSubmodule φA φS (a1 _ _)))
  · rw [k2]
    change _ = ((Z * A).map ψ).map w * (𝒜'.map ψ).map w
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← k3]
    ext1 i j
    exact (cmap_cmap_eq_of_comm_sq _ _ _ _ φW_ainfToWittTilt _).trans (congrArg w ((cmap_cmap_eq_self_of_leftInverse _ _ φψ _).trans (ψφ' _).symm))
  · rw [← Matrix.map_mul, k4, map_smul', map_pow, ψi, ψφ, ← map_pow]; rfl
  · obtain ⟨U, u1, u2⟩ := z.gal g hg
    choose V v1 v2 using fun i j => gal_S hR hS hu hg (a1 i j)
    obtain ⟨x, hx⟩ : ∃ x, x = iT E (mu p * tm (u ^ p)) := ⟨_, rfl⟩
    rw [← hx] at u1 v1
    let γ : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) (σA g)).toRingHom
    have k5 := L3 γ (V := Matrix.of V) zz u1 (Matrix.ext v1)
    obtain ⟨c, hc⟩ := associated_teichmuller_sub_one_mu e e1 e2
    refine ⟨iT E c • (B * (U * A + Matrix.of V + x • (U * Matrix.of V))).map ψ, ?_, fun e => ?_⟩
    · have k6 := congrArg (fun M => (M.map ψ).map w) k5
      simp only [Matrix.map_mul (L := (ρ g).val.map _), Matrix.map_mul (L := Z * A),
        Matrix.map_mul (L := Matrix.map _ ψ)] at k6
      rw [k2]
      refine Eq.trans ?_ (k6.trans ?_)
      · congr 1 <;> ext1 i j
        · exact ((congrArg w ((coeffTensorMap (OE E) ψA).commutes _)).trans ((coeffTensorMap (OE E) ainfToWittTilt).commutes _)).symm
        · exact (cmap_cmap_eq_of_comm_sq _ _ _ _ (σW_ainfToWittTilt g) _).trans (congrArg w (cmap_cmap_eq_of_comm_sq _ _ _ _
            (fun a => WittVector.ext fun _ => (rt_galois_comm g 1 _).symm) _))
      · congr 2
        rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), map_smul_one,
          smul_smul, hx, ψi, map_mul, ψμ, ψt, ← hc, ← ainfInclusion_eq_one_tmul, ← map_mul, mul_right_comm]
    · rw [u2 e, show Matrix.of V = 0 from Matrix.ext fun i j => v2 i j e]; simp
end
end BreuilKisin
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Ideal

namespace BreuilKisin
open E
variable {p : ℕ} [Fact p.Prime]
theorem ub (hI : T.PeriodRingInvariantsAll p) (hS : T.BreuilKisinRingAll p) (hD : T.Desc p) : T.CrystallineUniformBound p := by
  intro K h hK
  obtain ⟨u, hu⟩ := exists_uniformizer_of_finiteDimensional₂ hK
  have hv := v_lt hu
  have hM := PadicHodge.max ℤ_[p] (G.coef_padicInt₂ (p := p))
  obtain ⟨m₀, hm₀⟩ := small hv h
  obtain ⟨τ, hτ⟩ := hM.t_mu.symm
  obtain ⟨c', hc'⟩ := in_bd (τ.val ^ h)
  let x : B0 p := iB _ (tm (u ^ p))
  have it : ∀ m b, In (mB p ℤ_[p]) p 0 b → In (mB p ℤ_[p]) p 0 ((fB ℤ_[p] ^ m) b) := fun m => by
    induction m with
    | zero => exact fun _ h => h
    | succ m ih => exact fun b h => by rw [pow_succ']; exact in_φ _ (ih b h)
  have h1 : ∀ m, In (mB p ℤ_[p]) p (h * (m + 1)) ((p : B0 p) ^ (h * m₀) * (fB ℤ_[p] ^ m) x) := fun m => by
    by_cases e : m₀ ≤ m
    · exact In.mono in_p ((in_p.pow _).mul (hm₀ m e)) (by omega)
    · exact In.mono in_p (In.mul (k := h * m₀) ⟨1, by simp⟩ (it m _ (in_i _)))
        (Nat.mul_le_mul_left _ (by omega))
  have h2 : ∀ C, ∃ m, In (mB p ℤ_[p]) p (h * m + C) ((fB ℤ_[p] ^ m) x) := fun C => by
    obtain ⟨m, hm⟩ := small hv (h + C)
    exact ⟨m, In.mono in_p (hm m le_rfl) (by nlinarith)⟩
  refine ⟨h * m₀ + (h * m₀ + c'), fun N ρ ⟨P, Q, i1, i2⟩ => ?_⟩
  obtain ⟨π, rfl⟩ := ex_per hI hK i1 i2
  obtain ⟨b, b1, b2⟩ := hD K u N h ρ π hu
  have S := hS K u hu
  have iv := hI _ K isFiniteFlatAlgebra_padicInt hK
  have fx : ∀ b ∈ K0 ℤ_[p] K, πB b = b := fun b hb => by
    have := (iv.fix b hb).1
    rwa [E.mπ_eq] at this
  let G : GL (Fin N) (B0 p) →* GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map πB
  let F : GL (Fin N) (B0 p) →* GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map (fB _)
  have GF : ∀ y, G (F y) = F (G y) := fun y => Units.ext (Matrix.ext fun _ _ => π_f _)
  have GG : ∀ y, G (G y) = G y := fun y => Units.ext (Matrix.ext fun _ _ => πB_π _)
  have GA : G π.A0 = π.A0 := Units.ext (Matrix.ext fun i j => fx _ (π.k0 i j).1)
  have ZY : b.Z.map (iB ℤ_[p]) * b.Y.map (iB _) = iB ℤ_[p] (mu p) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [← Matrix.map_mul, b.ZY, map_smul', map_pow]
  have nz : iB ℤ_[p] (mu p) ^ h ∈ nonZeroDivisors (B0 p) :=
    pow_mem (mul_mem_nonZeroDivisors.1 (by
      have := hM.t_nzd
      rwa [← hτ] at this)).1 _
  let A := b.𝒜.map (iB ℤ_[p])
  have eA : A = (b.X * π.A0 * (F b.X)⁻¹).val := by
    have e1 : (b.Z.map (iB ℤ_[p])).map (fB _) = b.Z.map (iB _) * A := by
      rw [← Matrix.map_mul, ← b.phi]; ext1 i j; exact f_i _
    have e2 := π.phi
    rw [← b.ZX, Matrix.map_mul, e1, Matrix.mul_assoc, Matrix.mul_assoc] at e2
    have e3 := congrArg (b.Y.map (iB ℤ_[p]) * ·) e2
    simp only [← Matrix.mul_assoc, mul_comm_of_smul nz ZY, Matrix.smul_mul, Matrix.one_mul] at e3
    rw [Units.val_mul, Units.val_mul, ← smul_cancel nz e3]
    exact (Units.mul_inv_cancel_right _ (F b.X)).symm
  let X := b.X * (G b.X)⁻¹
  let a := G b.X * π.A0 * (F (G b.X))⁻¹
  have ea : a.val = A.map πB := by
    rw [eA]; change _ = (G _).val; simp only [a, map_mul, map_inv, GA, GF]
  have eX : X.val * a.val = A * (F X).val := by
    rw [eA, ← Units.val_mul, ← Units.val_mul]; congr 1; simp only [X, a, map_mul, map_inv]; group
  let B := b.ℬ.map (iB ℤ_[p])
  have AB : A * B = iB ℤ_[p] (φA (xi p)) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [← Matrix.map_mul, b.ht, map_smul', map_pow]
  have aB' : a.val * B.map πB = (p : B0 p) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [ea, ← Matrix.map_mul, AB, map_smul', map_pow, π_i, O.ainfProj_frobenius, ainfProj_xi fl1]; simp
  choose E hE using fun i j => teichmuller_dvd_sub_piA hv (b2 i j)
  let E' := (Matrix.of E).map (iB ℤ_[p])
  have eE : A = a.val + x • E' := by
    rw [ea]; ext1 i j
    simp only [A, E', x, Matrix.add_apply, Matrix.map_apply, π_i, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, ← map_mul, ← hE, ← map_add, add_sub_cancel]
  choose W hW using fun i j => (S.pi _ (b1 i j).1).2
  choose W' hW' using fun i j => (S.pi _ (b1 i j).2).2
  have mm : ∀ {Y Y' : Matrix (Fin N) (Fin N) (B0 p)}, (∀ i j, In (mB p ℤ_[p]) p 0 (Y i j)) →
      (∀ i j, In (mB p ℤ_[p]) p 0 (Y' i j)) → ∀ i j, In (mB p ℤ_[p]) p 0 ((Y * Y') i j) :=
    fun k k' i j => by
      rw [Matrix.mul_apply]; exact .sum _ fun l => (k i l).mul (k' l j)
  have iA : ∀ (Y : Matrix (Fin N) (Fin N) (Ainf p)) i j, In (mB p ℤ_[p]) p 0 (Y.map (iB _) i j) :=
    fun _ _ _ => in_i _
  have iπ : ∀ (Y : Matrix (Fin N) (Fin N) (Ainf p)) i j,
      In (mB p ℤ_[p]) p 0 ((Y.map (iB _)).map πB i j) := fun _ _ _ => by
    simp only [Matrix.map_apply, π_i]; exact in_i _
  have k1 := bound isUnit_p_bmaxPlusWithCoefficients in_p (fB _) (map_natCast _ _) in_φ in_bd (s := p)
    (fun m => ⟨1, ⟨1, by simp⟩, by simp⟩) h1 h2 (X.val - 1) A (B.map πB) (E' * B.map πB)
    (Matrix.of W * (G b.X)⁻¹.val) (iA _) (iπ _) (mm (iA _) (iπ _)) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
        Matrix.sub_mul, show A * X.val.map (fB _) = _ from eX.symm, Matrix.mul_assoc, aB',
        Matrix.mul_one, eE, Matrix.add_mul, aB', Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [Matrix.mul_one]; abel) (by
      rw [← Matrix.smul_mul, show x • Matrix.of W = b.X.val - (G b.X).val from
        Matrix.ext fun i j => (hW i j).symm, Matrix.sub_mul, Units.mul_inv]; rfl)
  have k2 := bound isUnit_p_bmaxPlusWithCoefficients in_p (fB _) (map_natCast _ _) in_φ in_bd (s := iB _ (φA (xi p)))
    (fun m => by
      obtain ⟨w, hw⟩ := hM.frobenius_xi_eq_p_mul_unit
      refine ⟨_, it m (mB p _ w⁻¹.val) ⟨w⁻¹.val, by simp⟩, ?_⟩
      have : iB ℤ_[p] (φA (xi p)) = mB p _ ((p : AmaxWithCoefficients p ℤ_[p]) * w.val) := congrArg (mB p _) hw
      rw [← map_mul, this, ← map_mul, Units.mul_inv_cancel_right]; simp)
    h1 h2 (X⁻¹.val - 1) a.val B (-(E' * B))
    ((G b.X).val * Matrix.of W') (ea ▸ iπ _) (iA _) (fun i j => by
      have := In.mul (k := 0) (a := -1) ⟨-1, by simp⟩ (mm (Y := E') (Y' := B) (iA _) (iA _) i j)
      rwa [neg_one_mul] at this) (by
      have e1 : a.val * (F X)⁻¹.val = X⁻¹.val * A := by
        rw [Units.mul_inv_eq_iff_eq_mul, Matrix.mul_assoc, ← eX, Units.inv_mul_cancel_left]
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
        Matrix.sub_mul, show a.val * X⁻¹.val.map (fB _) = _ from e1, Matrix.mul_assoc, AB,
        Matrix.mul_one, Matrix.mul_smul, smul_sub, ← AB, Matrix.mul_one]
      conv_lhs => rw [eE, Matrix.add_mul, Matrix.smul_mul]
      rw [smul_neg]; abel) (by
      rw [← Matrix.mul_smul, show x • Matrix.of W' = b.X⁻¹.val - (G b.X)⁻¹.val from
        Matrix.ext fun i j => (hW' i j).symm, Matrix.mul_sub, Units.mul_inv]
      simp [X])
  have one : ∀ (Y : Matrix (Fin N) (Fin N) (B0 p)), (∀ i j, In (mB p ℤ_[p]) p 0
      ((p : B0 p) ^ (h * m₀) * (Y - 1) i j)) → ∀ i j, In (mB p ℤ_[p]) p 0 (((p : B0 p) ^ (h * m₀) • Y) i j) :=
    fun Y k i j => by
      have := (k i j).add ((in_p.pow (h * m₀)).mul (iA 1 i j))
      rwa [Matrix.map_one _ (map_zero _) (map_one _), ← mul_add, Matrix.sub_apply, sub_add_cancel] at this
  refine ⟨b.Z.map (iB _) * ((p : B0 p) ^ (h * m₀) • X.val), ((p : B0 p) ^ c' * τ.val ^ h) •
    (((p : B0 p) ^ (h * m₀) • X⁻¹.val) * b.Y.map (iB ℤ_[p])), fun g hg => ?_, ?_, fun i j =>
      ⟨mm (iA _) (one _ k1) i j, hc'.mul (mm (one _ k2) (iA b.Y) i j)⟩⟩
  · have e1 : (G b.X)⁻¹.val.map (gB _ g) = (G b.X)⁻¹.val := Matrix.ext fun i j =>
      (iv.fix _ (S.pi _ (b1 i j).2).1).2.2 g hg
    rw [Matrix.mul_smul, Units.val_mul, ← Matrix.mul_assoc, b.ZX, map_smul_one, Matrix.map_mul, e1,
      map_pow, map_natCast, Matrix.mul_smul, ← Matrix.mul_assoc, i1 g hg]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, ZY,
      smul_smul, ← hτ]
    congr 1; simp only [RingHom.comp_apply]; ring
end BreuilKisin
end
section

open PadicHodge Ideal

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem J0_of {β : Ainf p} (h : Associated (c0 β) (pb p)) :
    J0 p = span {(p : Ainf p)} ⊔ span {β} := by
  refine le_antisymm (fun a ha => ?_) (sup_le ?_ ?_)
  · obtain ⟨b, a', rfl⟩ := step_div (h.dvd.trans ((mem_J a).1 ha))
    exact add_mem (mem_sup_right (mem_span_singleton.2 (dvd_mul_right _ _)))
      (mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _)))
  · exact (span_singleton_le_iff_mem _).2 p_mem_J
  · exact (span_singleton_le_iff_mem _).2 ((mem_J _).2 h.symm.dvd)
theorem JR_eq_span_sup_span_of_associated {β : Ainf p} (h : Associated (c0 β) (pb p)) :
    CompletedAinfIdeal p A = span {(p : AinfWithCoefficients p A)} ⊔ span {iR p A β} := by
  simp [CompletedAinfIdeal, J0_of h, Ideal.map_sup, map_span]
theorem M0_ind {β : AinfWithCoefficients p A} (hβ : CompletedAinfIdeal p A = span {(p : AinfWithCoefficients p A)} ⊔ span {β}) {X : AmaxWithCoefficients p A}
    (hX : p * X = aM p A β) (P : AmaxWithCoefficients p A → Prop) (h0 : ∀ r, P (aM p A r))
    (h1 : ∀ r z, P z → P (aM p A r + X * z)) (y : M0 p A) : P (m0 p A y) := by
  have key : ∀ m, ∀ j ∈ CompletedAinfIdeal p A ^ m, ∀ z : AmaxWithCoefficients p A, p ^ m * z = aM p A j → P z := by
    intro m
    induction m with
    | zero => intro j _ z e; rw [pow_zero, one_mul] at e; exact e ▸ h0 j
    | succ m ih =>
      intro j hj z e
      rw [hβ] at hj
      obtain ⟨r, s, hs, rfl⟩ := sup_pow_dec hj
      rw [← hβ] at hs
      obtain ⟨w, hw⟩ := ex_div hs
      have hw' : (p : AmaxWithCoefficients p A) ^ m * m0 p A w = aM p A s := by
        simpa [m0_a0] using congrArg (m0 p A) hw
      have : z = aM p A r + X * m0 p A w := amax_p_pow_mul_cancel (n := m + 1) (by
        simp only [e, map_add, map_mul, map_pow, map_natCast, ← hw', ← hX]; ring)
      exact this ▸ h1 r _ (ih s hs _ hw')
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, hj, e⟩ := hn n le_rfl
  exact key n j hj _ (by simpa [m0_a0] using congrArg (m0 p A) e)
theorem ex_X {β : Ainf p} (h : β ∈ J0 p) : ∃ X : AmaxWithCoefficients p A, p * X = aM p A (iR p A β) :=
  let ⟨X, e⟩ := iM_dvd (A := A) h; ⟨X, e.symm⟩
theorem associated_c0_tm_pb : Associated (c0 (tm (pb p))) (pb p) := by rw [coeffZero_teichmuller]
theorem xi_as : Associated (c0 (xi p)) (pb p) := by rw [c0_xi]; exact (Associated.refl _).neg_left
theorem associated_c0_xt_ep : Associated (c0 (xt (ep p))) (pb p) :=
  ((associated_xt_xi untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).map c0).trans xi_as
theorem exists_eq_add_dividedTeichmuller_mul {X : AmaxWithCoefficients p A} (hX : p * X = aM p A (iR p A (tm (pb p)))) (z : AmaxWithCoefficients p A) :
    ∃ r w, z = aM p A r + X * w :=
  M_dec' (AddMonoidHom.id _) _ (fun _ => rfl) (M0_ind (JR_eq_span_sup_span_of_associated associated_c0_tm_pb) hX
    (fun z => ∃ r w, z = aM p A r + X * w) (fun r => ⟨r, 0, by simp⟩) fun r z _ => ⟨r, z, rfl⟩) z
theorem dec_iter {c : ℕ} {β : AmaxWithCoefficients p A} (h : ∀ z : AmaxWithCoefficients p A, ∃ r w, p ^ c * z = aM p A r + β * w)
    (hβ : ∃ b, β = aM p A b) (N : ℕ) (z : AmaxWithCoefficients p A) :
    ∃ r w, p ^ (c * N) * z = aM p A r + β ^ N * w := by
  obtain ⟨b, hb⟩ := hβ
  induction N with
  | zero => exact ⟨0, z, by simp⟩
  | succ N ih =>
    obtain ⟨r, w, e⟩ := ih
    obtain ⟨r', w', e'⟩ := h w
    refine ⟨p ^ c * r + b ^ N * r', w', ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, ← hb]
    linear_combination p ^ c * e + β ^ N * e'
theorem decP (N : ℕ) (z : AmaxWithCoefficients p A) :
    ∃ r w, p ^ N * z = aM p A r + aM p A (iR p A (tm (pb p))) ^ N * w := by
  obtain ⟨X, hX⟩ := ex_X (A := A) (tm_pb_mem_J0 (p := p))
  simpa using dec_iter (c := 1) (fun z => by
    obtain ⟨r, w, e⟩ := exists_eq_add_dividedTeichmuller_mul hX z
    exact ⟨p * r, w, by rw [← hX, map_mul, map_natCast, e]; ring⟩) ⟨_, rfl⟩ N z
theorem tm_sub_one_dvd_xt_sub_p (e : Fl p) : tm e - 1 ∣ xt e - p := by
  have : (p : Ainf p) = ∑ i ∈ Finset.range p, 1 ^ i := by simp
  rw [this, xt, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => sub_dvd_pow_sub_pow _ _ _
theorem exists_sq_mul_eq_add_mu_mul (z : AmaxWithCoefficients p A) : ∃ r w, p ^ 2 * z = aM p A r + aM p A (iR p A (mu p)) * w := by
  obtain ⟨X, hX⟩ := ex_X (A := A) ((mem_J _).2 (associated_c0_xt_ep (p := p)).symm.dvd)
  obtain ⟨a, ha⟩ := tm_sub_one_dvd_xt_sub_p (ep p)
  have e1 : xt (ep p) ^ 2 - p * xt (ep p) = mu p * a := by
    rw [mu_eq, PadicHodge.mu1]; linear_combination xt (ep p) * ha
  have e2 := congrArg (fun y => aM p A (iR p A y)) e1
  simp only [map_sub, map_mul, map_pow, map_natCast, ← hX] at e2
  obtain ⟨r, w, e⟩ := M_dec' (AddMonoidHom.mulLeft (p : AmaxWithCoefficients p A)) (p * (X ^ 2 - X)) (fun _ => rfl)
    (fun y => by
      obtain ⟨r, s, w, e⟩ := M0_ind (JR_eq_span_sup_span_of_associated associated_c0_xt_ep) hX
        (fun z => ∃ r s w, z = aM p A r + aM p A s * X + (X ^ 2 - X) * w)
        (fun r => ⟨r, 0, 0, by simp⟩) (by
          rintro r _ ⟨a, b, w, rfl⟩
          exact ⟨r, a + b, aM p A b + X * w, by rw [map_add]; ring⟩) y
      refine ⟨p * r + s * iR p A (xt (ep p)), w, ?_⟩
      simp only [AddMonoidHom.coe_mulLeft, e, map_add, map_mul, map_natCast, ← hX]; ring) z
  simp only [AddMonoidHom.coe_mulLeft] at e
  refine ⟨p * r, aM p A (iR p A a) * w, ?_⟩
  rw [map_mul, map_natCast]
  linear_combination p * e + w * e2
theorem eq_of_prime_pow_mul_eq {n : ℕ} {x y : BmaxPlusWithCoefficients p A} (h : (p : BmaxPlusWithCoefficients p A) ^ n * x = p ^ n * y) : x = y :=
  (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_left_cancel h
theorem dec (h k : ℕ) (b : BmaxPlusWithCoefficients p A) : ∃ (c : ℕ) (r : AinfWithCoefficients p A) (z : BmaxPlusWithCoefficients p A), IsPowMultipleOfAmax p A k z ∧
    (p : BmaxPlusWithCoefficients p A) ^ c * (b - iB A (mu p) ^ h * z) = rB p A r := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB b
  obtain ⟨y, z', e1⟩ := M_dense z (k + n + 2 * h)
  obtain ⟨m, hm⟩ := M0_rep y
  obtain ⟨j, -, e2⟩ := hm m le_rfl
  obtain ⟨r, w, e3⟩ := dec_iter exists_sq_mul_eq_add_mu_mul ⟨_, rfl⟩ h z'
  refine ⟨m + n, j + p ^ (m + k + n) * r, p ^ k * mB p A w, ⟨w, rfl⟩, ?_⟩
  have e4 := congrArg (fun y => mB p A (m0 p A y)) e2
  have e5 := congrArg (mB p A) e3
  have e6 := congrArg (mB p A) e1
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, m0_a0] at e4 e5 e6
  change _ * (b - mB p A (aM p A (iR p A (mu p))) ^ h * _) = mB p A (aM p A _)
  simp only [map_add, map_mul, map_pow, map_natCast]
  linear_combination p ^ m * e + e4 + p ^ m * e6 + p ^ (m + k + n) * e5

def MulLosesAtMost (β : AinfWithCoefficients p A) (c : ℕ) : Prop := ∀ k x, β * x ∈ CompletedAinfIdeal p A ^ (k + c) → x ∈ CompletedAinfIdeal p A ^ k
theorem MulLosesAtMost.dvd {β γ : AinfWithCoefficients p A} {c} (h : MulLosesAtMost γ c) (e : β ∣ γ) : MulLosesAtMost β c := by
  obtain ⟨a, rfl⟩ := e
  exact fun k x hx => h k x (by rw [mul_right_comm]; exact mul_mem_right _ _ hx)
theorem MulLosesAtMost.mul {β γ : AinfWithCoefficients p A} {c d} (h : MulLosesAtMost β c) (h' : MulLosesAtMost γ d) : MulLosesAtMost (β * γ) (d + c) :=
  fun k x hx => h' k x (h _ _ (by rwa [← mul_assoc, add_assoc]))
theorem MulLosesAtMost.pow {β : AinfWithCoefficients p A} {c} (h : MulLosesAtMost β c) (n : ℕ) : MulLosesAtMost (β ^ n) (c * n) := by
  induction n with
  | zero => intro k x hx; simpa using hx
  | succ n ih => rw [pow_succ', Nat.mul_succ]; exact h.mul ih
theorem mulLosesAtMost_one_of_associated (hA : Coef p A) {β : Ainf p} (h : Associated (c0 β) (pb p)) : MulLosesAtMost (iR p A β) 1 := by
  intro k x hx
  rw [JR_eq_span_sup_span_of_associated h, sup_comm] at hx ⊢
  exact (R_Reg' hA (h.ne_zero_iff.2 pFlat_ne_zero₇)).mem k x hx
theorem MulLosesAtMost.M (hA : Coef p A) {β : AinfWithCoefficients p A} {c} (h : MulLosesAtMost β c) (k : ℕ) (w : AmaxWithCoefficients p A)
    (e : (p : AmaxWithCoefficients p A) ^ (k + c) ∣ aM p A β * w) : (p : AmaxWithCoefficients p A) ^ k ∣ w := by
  obtain ⟨y, hy⟩ := M_dense w (k + c)
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, e2⟩ := hn n le_rfl
  have h1 : (p : M0 p A) ^ (k + c) ∣ a0 p A β * y := M_mem (by
    rw [map_mul, m0_a0]
    convert dvd_sub e (hy.mul_left (aM p A β)) using 1; ring)
  have h2 := M0_dvd hA (n := n) (j := β * j) (by rw [map_mul, ← e2]; ring) h1
  have h3 := map_dvd (m0 p A) (M0_dvd' e2 (h _ _ (by rwa [add_assoc])))
  rw [map_pow, map_natCast] at h3
  simpa using dvd_add ((pow_dvd_pow _ (Nat.le_add_right k c)).trans hy) h3
theorem MulLosesAtMost.B (hA : Coef p A) {β : AinfWithCoefficients p A} {c} (h : MulLosesAtMost β c) (k : ℕ) (w : BmaxPlusWithCoefficients p A)
    (e : IsPowMultipleOfAmax p A (k + c) (rB p A β * w)) : IsPowMultipleOfAmax p A k w := by
  obtain ⟨z, hz⟩ := e
  obtain ⟨n, y, e⟩ := exists_p_pow_mul_eq_mB w
  obtain ⟨u, hu⟩ := h.M hA (n + k) y ⟨z, amax_to_bmaxPlus_injective (by
    simp only [map_mul, map_pow, map_natCast, ← e]
    change rB p A β * _ = _
    linear_combination p ^ n * hz)⟩
  refine ⟨u, eq_of_prime_pow_mul_eq (n := n) ?_⟩
  rw [e, hu]; simp only [map_mul, map_pow, map_natCast]; ring
theorem associated_mu_one_pow_pFlat : Associated (c0 (PadicHodge.mu1 p ^ (p - 1))) (pb p) := by
  rw [tilt_associated_iff_nF_eq, map_pow, PadicHodge.mu1, coeffZero_teichmuller_sub_one, tiltNorm_pow₃, tiltNorm_sub_one_pow_eq_norm_p _ untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2, tiltNorm_pFlat₄]
theorem mulLosesAtMost_mu_two (hA : Coef p A) : MulLosesAtMost (iR p A (mu p)) 2 := by
  rw [mu_eq, map_mul]
  exact ((mulLosesAtMost_one_of_associated hA associated_mu_one_pow_pFlat).dvd (map_dvd _ (dvd_pow_self _
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)))).mul (mulLosesAtMost_one_of_associated hA associated_c0_xt_ep)
theorem SmB.mul {k : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) (z : AmaxWithCoefficients p A) : IsPowMultipleOfAmax p A k (mB p A z * y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨z * w, by rw [map_mul]; ring⟩
theorem tdiv (hA : Coef p A) (h : ℕ) : ∃ c, ∀ m y, IsPowMultipleOfAmax p A (m + c) (tB p A ^ h * y) → IsPowMultipleOfAmax p A m y := by
  refine ⟨2 * h, fun m y e => ((mulLosesAtMost_mu_two hA).pow h).B hA m y ?_⟩
  obtain ⟨u, hu, e1⟩ := log_unit (A := A) (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).1
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have e2 : rB p A (iR p A (mu p)) = mB p A v * tB p A := by
    rw [tB, tC, e1, ← map_mul, mul_left_comm, mul_comm v, hv, mul_one]; rfl
  rw [map_pow, e2, mul_pow, mul_assoc, ← map_pow]
  exact SmB.mul e _
theorem small_prime_mul_of_mulLosesAtMost {β : AinfWithCoefficients p A} (hA : Coef p A) (h : MulLosesAtMost β 1) {w : BmaxPlusWithCoefficients p A} (e : IsPowMultipleOfAmax p A 0 (rB p A β * w)) :
    IsPowMultipleOfAmax p A 0 (p * w) := h.B hA 0 _ (by
  obtain ⟨z, hz⟩ := e
  exact ⟨z, by linear_combination p * hz⟩)
theorem loss' (hA : Coef p A) (w) (e : IsPowMultipleOfAmax p A 0 (iB A (tm (pb p)) * w)) : IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) * w) :=
  small_prime_mul_of_mulLosesAtMost hA (mulLosesAtMost_one_of_associated hA associated_c0_tm_pb) e
theorem c0_Ψ (m : ℕ) (a : Ainf p) : c0 (Ψ m a) = rt m (c0 a) := rfl
theorem c0_Φ (m : ℕ) (a : Ainf p) : c0 (Φ m a) = c0 a ^ p ^ m := rfl
theorem loss (hA : Coef p A) (m w) (e : IsPowMultipleOfAmax p A 0 (iB A (Ψ m (xi p)) * w)) :
    IsPowMultipleOfAmax p A 0 (iB A (tm (rt m (pb p))) * w) := by
  have h1 : Associated (c0 (Ψ m (xi p) ^ p ^ m)) (pb p) := by
    rw [map_pow, c0_Ψ, tiltRoot_pow₂]; exact xi_as
  obtain ⟨z, hz⟩ := small_prime_mul_of_mulLosesAtMost hA ((mulLosesAtMost_one_of_associated hA h1).dvd (map_dvd _ (dvd_pow_self _
    (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))) e
  obtain ⟨z', hz'⟩ := e
  rw [xi, map_sub, iterFrobeniusInv_teichmuller, map_natCast, map_sub, map_natCast] at hz'
  exact ⟨z - z', by rw [map_sub]; linear_combination hz - hz'⟩
end
end BreuilKisin.CoefficientPeriodRings
end
section

open PadicHodge Ideal

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem co_φ {I : Type} {e : I → A} {G : AinfWithCoefficients p A →+ I → Ainf p} (hG : T.IsCoord p A e G) (m r i) :
    G (((mφ p A).R ^ m) r) i = Φ m (G r i) := by
  rw [RingHom.coe_pow, ← Φ_eq]
  exact Function.Semiconj.iterate_right (f := fun r => G r i) (ga := (mφ p A).R) (gb := φA)
    (fun r => hG.mor (mφ p A) rfl r i) m r
theorem tiltRoot_ne_zero₂ {m : ℕ} {x : Fl p} (h : x ≠ 0) : rt m x ≠ 0 := fun e => h (by
  rw [← tiltRoot_pow₂ m x, e, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
theorem φ_dvd (hA : Coef p A) {β : Ainf p} (hβ : c0 β ≠ 0) (m : ℕ) {r : AinfWithCoefficients p A}
    (h : iR p A β ∣ ((mφ p A).R ^ m) r) : iR p A (Ψ m β) ∣ r := by
  obtain ⟨I, e, G, hG, -⟩ := coord_ex hA
  refine (hG.dvd (mul_J (tiltRoot_ne_zero₂ hβ)) r).2 fun i => ?_
  have := map_dvd (Ψ m) ((hG.dvd (mul_J hβ) _).1 h i)
  rwa [co_φ hG, ΨΦ] at this
theorem φB_r (m : ℕ) (r : AinfWithCoefficients p A) : (fB A ^ m) (rB p A r) = rB p A (((mφ p A).R ^ m) r) := by
  rw [RingHom.coe_pow]; exact (φB_m m _).trans (congrArg _ (φM_a m r))
theorem φB_i (m : ℕ) (a : Ainf p) : (fB A ^ m) (iB A a) = iB A (Φ m a) :=
  (φB_r m _).trans (congrArg _ (φR_i m a))
theorem mu_Φ (m : ℕ) : mu p ∣ Φ m (mu p) := by
  rw [show Φ m (mu p) = tm ((ep p ^ p) ^ p ^ m) - 1 by rw [mu, map_sub, iterFrobenius_teichmuller, map_one]]
  exact mu_dvd (by rw [map_pow, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, one_pow])
theorem xi_mu : xi p ∣ mu p := (dvd_mul_left _ _).trans mu_assoc.symm.dvd
theorem B_int (hA : Coef p A) {k : ℕ} {r : AinfWithCoefficients p A} (h : iB A (xi p) ^ k ∣ rB p A r) :
    xR p A ^ k ∣ r := D_int hA (by
  have := map_dvd (io hA) h
  rwa [map_pow, RingHom.comp_apply, io_rB_eq_rD, io_rB_eq_rD] at this)
theorem eq_zero_of_mu_mul_eq_zero (hA : Coef p A) (y : BmaxPlusWithCoefficients p A) (h : iB A (mu p) * y = 0) : y = 0 := by
  obtain ⟨u, hu⟩ := (t_mu (p := p) (A := A)).symm
  exact eq_zero_of_t_mul_eq_zero₂ hA y (by rw [← hu, mul_right_comm]; exact mul_eq_zero_of_left h _)
theorem mu_int (hA : Coef p A) (h : ℕ) (r : AinfWithCoefficients p A) (e : iB A (mu p) ^ h ∣ rB p A r) :
    iR p A (mu p) ^ h ∣ r := by
  induction h generalizing r with
  | zero => simp
  | succ h ih =>
    obtain ⟨s, rfl⟩ := step1R hA r fun m => by
      have := map_dvd (fB A ^ m) ((dvd_pow_self _ h.succ_ne_zero).trans e)
      rw [φB_i, φB_r] at this
      simpa using B_int hA (k := 1) (by
        rw [pow_one]; exact (map_dvd _ (xi_mu.trans (mu_Φ m))).trans this)
    obtain ⟨b, hb⟩ := e
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih s ⟨b, sub_eq_zero.1 (eq_zero_of_mu_mul_eq_zero hA _ ?_)⟩)
    rw [map_mul] at hb
    change iB A (mu p) * _ = _ at hb
    linear_combination hb
theorem red_dec {β : Ainf p} (hβ : β ∣ mu p) {h c : ℕ} {b z : BmaxPlusWithCoefficients p A} {r : AinfWithCoefficients p A}
    (e : (p : BmaxPlusWithCoefficients p A) ^ c * (b - iB A (mu p) ^ h * z) = rB p A r) (h1 : iR p A β ^ h ∣ r) :
    iB A β ^ h ∣ b := by
  have h2 := map_dvd (rB p A) h1
  rw [← e, (isUnit_p_bmaxPlusWithCoefficients.pow c).dvd_mul_left, map_pow] at h2
  simpa using dvd_add h2 ((pow_dvd_pow_of_dvd (map_dvd (iB A) hβ) h).mul_right z)
theorem dec_φ {S : Type} [CommRing S] (f : BmaxPlusWithCoefficients p A →+* S) (m : ℕ) {x : S} {h c : ℕ} {b z : BmaxPlusWithCoefficients p A}
    {r : AinfWithCoefficients p A} (e : (p : BmaxPlusWithCoefficients p A) ^ c * (b - iB A (mu p) ^ h * z) = rB p A r)
    (h1 : x ∣ f (iB A (mu p))) (h2 : x ^ h ∣ f ((fB A ^ m) b)) :
    x ^ h ∣ f (rB p A (((mφ p A).R ^ m) r)) := by
  rw [← φB_r, ← e]
  simp only [map_mul, map_sub, map_pow (fB A ^ m), map_pow f, φB_i]
  exact (dvd_sub h2 ((pow_dvd_pow_of_dvd (h1.trans (map_dvd _ (map_dvd _ (mu_Φ m)))) h).mul_right
    _)).mul_left _
theorem t_pow_dvd_of_xi_pow_dvd_frobenius (hA : Coef p A) (h : ℕ) (b : BmaxPlusWithCoefficients p A)
    (e : ∀ m, xiD p A ^ h ∣ io hA ((fB A ^ m) b)) : tB p A ^ h ∣ b := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    obtain ⟨c, r, z, -, e1⟩ := dec 1 0 b
    have h1 := step1R hA r fun m => by
      have := dec_φ (io hA) m e1 (x := xiD p A)
        (by rw [RingHom.comp_apply, io_rB_eq_rD]; exact map_dvd _ (map_dvd _ xi_mu))
        ((pow_dvd_pow _ (Nat.le_add_left 1 h)).trans (e m))
      rw [io_rB_eq_rD] at this
      simpa using D_int hA this
    have h2 := red_dec dvd_rfl e1 (by rwa [pow_one])
    rw [pow_one] at h2
    obtain ⟨b', rfl⟩ := t_mu.dvd.trans h2
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih b' fun m => ?_)
    have h3 : (fB A ^ m) (tB p A) = p ^ m * tB p A := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_mul, t_phi,
          map_pow, map_natCast]; ring
    have h4 := e m
    obtain ⟨u, hu⟩ := (associated_io_tB_xiD hA).symm
    rw [map_mul, h3, map_mul, map_mul, map_pow, map_natCast, mul_assoc, (isUnit_p_bdRPlusWithCoefficients.pow m).dvd_mul_left,
      ← hu, mul_assoc] at h4
    exact u.isUnit.dvd_mul_left.1 (xiD_pow_dvd_of_pow_succ_dvd_mul hA h h4)
theorem Ψ_mu : Ψ 1 (mu p) = PadicHodge.mu1 p := by
  rw [mu, map_sub, iterFrobeniusInv_teichmuller, map_one, PadicHodge.mu1]
  exact congrArg (fun x => tm x - 1) (by simpa using tiltRoot_apply_pow 1 (ep p))
theorem mu1 (hA : Coef p A) (h : ℕ) (b : BmaxPlusWithCoefficients p A) (e : tB p A ^ h ∣ fB A b) :
    iB A (PadicHodge.mu1 p) ^ h ∣ b := by
  obtain ⟨c, r, z, -, e1⟩ := dec h 0 b
  refine red_dec ((mu_eq (p := p)) ▸ dvd_mul_right _ _) e1 ?_
  have h1 := mu_int hA h _ (dec_φ (RingHom.id _) 1 e1 dvd_rfl
    ((pow_dvd_pow_of_dvd t_mu.symm.dvd h).trans (by simpa using e)))
  rw [← map_pow] at h1 ⊢
  simpa [Ψ_mu] using φ_dvd hA (by rw [map_pow]; exact pow_ne_zero _ mu_c0) 1 h1
theorem Ψ_xi_mu (m : ℕ) : Ψ m (xi p) ∣ mu p := by
  refine (map_dvd (Ψ m) xi_mu).trans ?_
  rw [mu, map_sub, iterFrobeniusInv_teichmuller, map_one]
  nth_rw 2 [← tiltRoot_pow₂ m (ep p ^ p)]
  rw [tiltTeichmuller_pow]
  simpa using sub_dvd_pow_sub_pow (tm (rt m (ep p ^ p))) 1 (p ^ m)
theorem Φ_succ (m : ℕ) (a : Ainf p) : Φ (m + 1) a = Φ m (φA a) := by
  rw [← Φ_eq, ← Φ_eq]; rfl
theorem xi_div (hA : Coef p A) (m h : ℕ) (b : BmaxPlusWithCoefficients p A) (e : iB A (Ψ m (xi p)) ^ h ∣ fB A b) :
    iB A (Ψ (m + 1) (xi p)) ^ h ∣ b := by
  obtain ⟨c, r, z, -, e1⟩ := dec h 0 b
  refine red_dec (Ψ_xi_mu _) e1 ?_
  have h0 := map_dvd (fB A ^ m) e
  rw [map_pow, φB_i, ΦΨ] at h0
  have h1 := B_int hA (dec_φ (RingHom.id _) (m + 1) e1 (map_dvd _ xi_mu) (by rwa [pow_succ]))
  rw [← map_pow] at h1 ⊢
  simpa using φ_dvd hA (by rw [map_pow]; exact pow_ne_zero _ c0_xi_ne) (m + 1) h1
theorem c0_J {k : ℕ} {a : Ainf p} (h : a ∈ J0 p ^ k) : pb p ^ k ∣ c0 a :=
  mem_span_singleton_pow_iff_pow_dvd.1 (map_mem_pow c0 (fun x hx => mem_span_singleton.2 ((mem_J x).1 hx)) h)
theorem ex_floor {y : Fl p} (hy : y ≠ 0) : ∃ N, pb p ^ N ∣ y ∧ y ∣ pb p ^ (N + 1) := by
  classical
  have h : ∃ N, ¬ pb p ^ (N + 1) ∣ y := by
    by_contra h
    push Not at h
    have := tilt_isAdicComplete_span_pb (p := p)
    exact hy (haus_dvd (pb p) fun n => (pow_dvd_pow _ n.le_succ).trans (h n))
  refine ⟨Nat.find h, ?_, ?_⟩
  · rcases e : Nat.find h with _ | N
    · simp
    · exact not_not.1 (Nat.find_min h (m := N) (by omega))
  · have := Nat.find_spec h
    rw [tilt_dvd_iff_nF_le] at this ⊢
    exact (not_le.1 this).le
theorem tm_dvd_of_forall_mem_J0_pow {x : Fl p} (hx : x ≠ 0) (a : Ainf p)
    (h : ∃ c : ℕ, ∀ m N, pb p ^ N ∣ x ^ p ^ m → p ^ c * Φ m a ∈ J0 p ^ N) : tm x ∣ a := by
  refine dvd_of_iter (p : Ainf p) _
    (fun a => ∃ c : ℕ, ∀ m N, pb p ^ N ∣ x ^ p ^ m → p ^ c * Φ m a ∈ J0 p ^ N) ?_ a h
  rintro a ⟨c, hc⟩
  have h1 : ∀ m, x ∣ c0 a * rt m (pb p ^ (c + 1)) := fun m => by
    obtain ⟨N, h1, h2⟩ := ex_floor (pow_ne_zero (p ^ m) hx)
    have h3 : pb p ^ N ∣ c0 a ^ p ^ m * pb p ^ c := by
      rcases le_total N c with l | l
      · exact (pow_dvd_pow _ l).mul_left _
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
        rw [pow_add]
        exact mul_dvd_mul_right (c0_J (p_pow_mul_J (hc m _ h1))) _
    rw [pow_succ] at h2
    have := map_dvd (rt m) (h2.trans (mul_dvd_mul_right h3 (pb p)))
    rwa [tiltRoot_apply_pow, mul_assoc, ← pow_succ, map_mul, tiltRoot_apply_pow] at this
  have h2 : x ∣ c0 a := by
    have hy : pb p ^ (c + 1) ≠ 0 := pow_ne_zero _ pFlat_ne_zero₇
    obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ hx
    rw [tilt_dvd_iff_nF_le]
    by_contra h3
    rw [not_le] at h3
    have h4 : nF x / nF (c0 a) < 1 := (div_lt_one ((tiltNorm_pos hx).trans h3)).2 h3
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos hy) h4
    have h5 := (tilt_dvd_iff_nF_le _ _).1 (h1 m)
    rw [tiltNorm_mul₂, ← le_div_iff₀' ((tiltNorm_pos hx).trans h3)] at h5
    have h6 := pow_le_pow_left₀ (tiltNorm_nonneg₄ _) h5 (p ^ m)
    rw [tiltNorm_tiltRoot_pow] at h6
    have := pow_le_pow_of_le_one (div_nonneg (tiltNorm_nonneg₄ x) (tiltNorm_nonneg₄ (c0 a))) h4.le (self_le_prime_pow (p := p) m)
    linarith
  obtain ⟨b, a', e⟩ := step_div (x := tm x) (a := a) (by rwa [coeffZero_teichmuller])
  refine ⟨b, a', ⟨c + 1, fun m N hN => ?_⟩, e⟩
  obtain ⟨y, hy⟩ := hN
  have h3 : Φ m (tm x) ∈ J0 p ^ N := by
    rw [iterFrobenius_teichmuller, hy, tiltTeichmuller_mul, tiltTeichmuller_pow]; exact mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 N)
  convert sub_mem (hc m N ⟨y, hy⟩) (mul_mem_right (p ^ c * Φ m b) _ h3) using 1
  rw [e]; simp only [map_add, map_mul, map_natCast]; ring
theorem teichmuller_dvd_of_dvd_image (hA : Coef p A) (x r) (hx : x ≠ 0) (e : iB A (tm x) ∣ rB p A r) : iR p A (tm x) ∣ r := by
  obtain ⟨I, _, G, hG, -⟩ := coord_ex hA
  obtain ⟨b, hb⟩ := e
  obtain ⟨c, z, hz⟩ := exists_p_pow_mul_eq_mB b
  have e1 : aM p A (p ^ c * r) = aM p A (iR p A (tm x)) * z := amax_to_bmaxPlus_injective (by
    simp only [map_mul, map_pow, map_natCast, ← hz]
    change _ * rB p A r = iB A (tm x) * _
    rw [hb]; ring)
  refine (hG.dvd (mul_J (by rwa [coeffZero_teichmuller])) r).2 fun i => tm_dvd_of_forall_mem_J0_pow hx _ ⟨c, fun m N ⟨y, hy⟩ => ?_⟩
  have e2 := congrArg ((mφ p A).M ^ m) e1
  rw [φM_a, map_mul ((mφ p A).M ^ m), φM_a, φR_i, iterFrobenius_teichmuller, hy, tiltTeichmuller_mul, tiltTeichmuller_pow] at e2
  have h1 := (hG.mem _ N).1 (aM_dvd hA (e2 ▸ (aM_dvd' (iR_mem_JR_pow
    (mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 N)))).mul_right _)) i
  rw [co_φ hG, ← map_natCast (iR p A), ← map_pow, hG.lin] at h1
  simpa using h1
theorem bdd (hA : Coef p A) (c : ℕ) (b : BmaxPlusWithCoefficients p A)
    (h : ∀ m, ∃ z, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ c * z) ∧ b = (fB A)^[m] z) :
    ∃ r, (p : BmaxPlusWithCoefficients p A) ^ c * b = rB p A r := by
  obtain ⟨X, hX⟩ := ex_X (A := A) (tm_pb_mem_J0 (p := p))
  have h1 : ∀ m, ∃ z, p ^ c * b = mB p A (((mφ p A).M ^ m) z) := fun m => by
    obtain ⟨z, ⟨w, hw⟩, e⟩ := h m
    refine ⟨w, ?_⟩
    rw [← φB_m, ← RingHom.coe_pow, ← one_mul (mB p A w), ← pow_zero (p : BmaxPlusWithCoefficients p A), ← hw, e, map_mul,
      map_pow, map_natCast, RingHom.coe_pow]
  obtain ⟨y, hy⟩ := h1 0
  rw [pow_zero, RingHom.one_def, RingHom.id_apply] at hy
  have h2 : ∀ k, ∃ r, (p : AmaxWithCoefficients p A) ^ k ∣ y - aM p A r := fun k => by
    obtain ⟨z, hz⟩ := h1 (k + 1)
    obtain ⟨r, w, rfl⟩ := exists_eq_add_dividedTeichmuller_mul hX z
    refine ⟨((mφ p A).R ^ (k + 1)) r, ?_⟩
    rw [amax_to_bmaxPlus_injective (hy.symm.trans hz), map_add, φM_a, add_sub_cancel_left, map_mul]
    refine Dvd.dvd.mul_right ?_ _
    have e := congrArg ((mφ p A).M ^ (k + 1)) hX
    rw [φM_a, φR_i, iterFrobenius_teichmuller, tiltTeichmuller_pow, map_pow, map_pow, ← hX, map_mul, map_natCast] at e
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (self_le_prime_pow (p := p) (k + 1))
    exact ⟨p ^ d * X ^ p ^ (k + 1), amax_p_pow_mul_cancel (n := 1) (by rw [pow_one, e, mul_pow]; nth_rw 1 [hd]; ring)⟩
  choose r hr using h2
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
  obtain ⟨L, hL⟩ := prec_seq (CompletedAinfIdeal p A) r fun n => aM_dvd hA (by
    rw [map_sub]
    simpa using dvd_sub (hr n) ((pow_dvd_pow _ n.le_succ).trans (hr (n + 1))))
  refine ⟨L, hy.trans (congrArg (mB p A) (sub_eq_zero.1 (M_haus fun n => ?_)))⟩
  have := aM_dvd' (hL n)
  rw [map_sub] at this
  simpa using dvd_sub (hr n) this
end
end BreuilKisin.CoefficientPeriodRings
end

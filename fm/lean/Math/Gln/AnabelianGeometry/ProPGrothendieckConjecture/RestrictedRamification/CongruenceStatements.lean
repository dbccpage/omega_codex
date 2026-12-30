import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Statement

noncomputable section
namespace ProPGrothendieck.RestrictedRamification₂
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter
open scoped Pointwise nonZeroDivisors
section
variable {Ω : Type} [Field Ω] (w : Ideal (𝓞 Ω)) (x y : Ω)
def CongruentAt : Prop := ∃ s ∉ w, ∃ z ∈ w, (s : Ω) * (x - y) = z
def AssociatedAt : Prop := ∃ s ∉ w, ∃ s' ∉ w, (s : Ω) * x = s' * y
end
def ForallAlgClosuresOfRat₂ (T : ∀ (Ω : Type) [Field Ω], Prop) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω], T Ω
def ST : Prop := ForallAlgClosuresOfRat₂ fun Ω _ => ∀ (r f a : ℕ) (k : Type) [Field k] [Fintype k] (w : Ideal (𝓞 Ω)) (j : k →+* 𝓞 Ω ⧸ w) (T : MulChar k (𝓞 Ω)) (ψ : AddChar k (𝓞 Ω)), r.Prime → Fintype.card k = r ^ f →
  w.IsMaximal → (∀ x, Ideal.Quotient.mk w (T x) = j x) → ψ ≠ 1 → AssociatedAt w ((gaussSum (T⁻¹ ^ a) ψ : 𝓞 Ω) ^ (r ^ f - 1)) (r ^ ∑ i ∈ Finset.range f, a * r ^ i % (r ^ f - 1))
def GaussSumQuotients : Prop := ForallAlgClosuresOfRat₂ fun Ω _ => ∀ (r f m : ℕ) (w : Ideal (𝓞 Ω)), r.Prime → f ≠ 0 → m ∣ r ^ f - 1 → IsPlaceOver₃ r w → ∃ U : ZMod m → Ω, ∀ a, (∀ (s : Ω ≃+* Ω) t, RaisesRootsOfUnityTo m s t → s (U a) = U (t * a)) ∧ U a * U (-a) = 1 ∧
  (∃ i, IsIntegral ℤ (r ^ i * U a)) ∧ AssociatedAt w (U a * r ^ ∑ i ∈ Finset.range f, (-a * r ^ i).val) (r ^ ∑ i ∈ Finset.range f, (a * r ^ i).val) ∧ ∀ (q : ℕ) a' w', q.Prime → q ∣ m → q * a = q * a' → IsPlaceOver₃ q w' → CongruentAt w' (U a) (U a')
def UnitsOfAbsoluteValueOne : Prop := ForallAlgClosuresOfRat₂ fun Ω _ => ∀ (m : ℕ) (x : Ω), m ≠ 0 → (∀ s : Ω ≃+* Ω, RaisesRootsOfUnityTo m s 1 → s x = x) → (∀ s : Ω ≃+* Ω, RaisesRootsOfUnityTo m s (m - 1) → s x * x = 1) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal → AssociatedAt w x 1) → x ^ (2 * m) = 1
section
variable (l k M r : ℕ) (F : Type) {Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def IsAuxiliaryPrime₃ (q : ℕ) : Prop := q.Prime ∧ q ≡ 1 [MOD M * l ^ k] ∧ ¬ l ∣ orderOf (r : ZMod q)
def IsSquarefreeAuxiliaryProduct (n : ℕ) : Prop := Squarefree n ∧ ∀ q ∈ n.primeFactors, IsAuxiliaryPrime₃ l k M r q
def IsFixedByCyclotomicKernel₃ (n : ℕ) (x : Ω) : Prop := ∀ g : Ω ≃ₐ[F] Ω, RaisesRootsOfUnityTo n g 1 → g x = x
def IsEulerSystemOfNorms (u : ℕ → Ω) : Prop := ∀ n, IsSquarefreeAuxiliaryProduct l k M r n → IsFixedByCyclotomicKernel₃ F n (u n) ∧ (∃ i, IsIntegral ℤ (r ^ i * u n)) ∧ (∀ s : Ω ≃+* Ω, RaisesRootsOfUnityTo (M * n) s (M * n - 1) → s (u n) * u n = 1) ∧ ∀ d q, n = d * q → q.Prime → ∃ e e', ¬ l ∣ e * e' ∧
  (∀ w, IsPlaceOver₃ q w → CongruentAt w (u n ^ e) (u d ^ e')) ∧ ∀ (σ τ : Ω ≃ₐ[F] Ω) (γ : ℕ), orderOf (γ : ZMod q) = q - 1 → RaisesRootsOfUnityTo d σ 1 → RaisesRootsOfUnityTo q σ γ → RaisesRootsOfUnityTo d τ q → (∏ i ∈ Finset.range (q - 1), (σ ^ i) (u n)) ^ e * u d ^ e' = τ (u d) ^ e'
variable {F} (σ : ℕ → Ω ≃ₐ[F] Ω)
def IsCyclotomicGeneratorFamily : Prop := ∀ q, q.Prime → ¬ q ∣ M → (∀ d, ¬ q ∣ d → RaisesRootsOfUnityTo d (σ q) 1) ∧ ∃ γ : ℕ, orderOf (γ : ZMod q) = q - 1 ∧ RaisesRootsOfUnityTo q (σ q) γ
def KolyvaginDerivative (n : ℕ) (x : Ω) : Ω := n.primeFactorsList.foldr (fun q y => ∏ i ∈ Finset.range (q - 1), (σ q ^ i) y ^ i) x
def IsDerivedClass (u : ℕ → Ω) (n : ℕ) (κ : 𝓞 F) : Prop := ∃ β, IsFixedByCyclotomicKernel₃ F n β ∧ algebraMap F Ω κ * β ^ l ^ k = KolyvaginDerivative σ n (u n)
def DerivedClassConditions (n : ℕ) (κ : 𝓞 F) : Prop := κ ≠ 0 ∧ (∀ P : Ideal (𝓞 F), P.IsMaximal → ((n * r : ℕ) : 𝓞 F) ∉ P → l ^ k ∣ vl P κ) ∧ ∀ c : F ≃+* F, RaisesRootsOfUnityTo M c (M - 1) → ∃ b : F, c κ * κ = b ^ l ^ k
def Kb (q : ℕ) (κ κ' : 𝓞 F) : Prop := (∀ P, IsPlaceOver₃ q P → κ ∉ P) → ∃ γ e : ℕ, ¬ l ∣ e ∧ ∀ P, IsPlaceOver₃ q P → (γ ^ vl P κ' * κ ^ e) ^ ((q - 1) / l ^ k) - 1 ∈ P
end
def ForallCyclotomicFieldsAndClosures (T : ∀ (_ _ _ _ : ℕ) (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω], Prop) : Prop :=
  ForallCyclotomicFields fun l M F _ _ => ∀ (k r : ℕ) (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], k ≠ 0 → r.Prime → r ≡ 1 [MOD M] → T l k M r F Ω
def GaussSumEulerSystem : Prop := ForallCyclotomicFieldsAndClosures fun l k M r F Ω _ _ _ _ => ∃ (u : ℕ → Ω) (ρ : Ideal (𝓞 F)) (x : 𝓞 F) (i : ℕ), IsEulerSystemOfNorms l k M r F u ∧ IsPlaceOver₃ r ρ ∧ algebraMap F Ω x = r ^ i * u 1 ∧
  ∀ (g : F ≃ₐ[ℚ] F), ∀ t < M, RaisesRootsOfUnityTo M g t → vl (g⁻¹ • ρ) x + M = i + 2 * t
def K0 : Prop := ForallCyclotomicFieldsAndClosures fun _ _ M _ F Ω _ _ _ _ => ∃ σ : ℕ → Ω ≃ₐ[F] Ω, IsCyclotomicGeneratorFamily M σ
def ForAllDerivedClasses (T : ∀ (_ _ _ _ : ℕ) (F : Type) [Field F], (ℕ → 𝓞 F → Prop) → Prop) : Prop :=
  ForallCyclotomicFieldsAndClosures fun l k M r F Ω _ _ _ _ => ∀ (σ : ℕ → Ω ≃ₐ[F] Ω) u, IsCyclotomicGeneratorFamily M σ → IsEulerSystemOfNorms l k M r F u → T l k M r F (IsDerivedClass l k σ u)
def K1 : Prop := ForAllDerivedClasses fun l k M r _ _ D => ∀ n, IsSquarefreeAuxiliaryProduct l k M r n → ∃ κ, D n κ
def K2 : Prop := ForAllDerivedClasses fun l k M r _ _ D => ∀ n κ, IsSquarefreeAuxiliaryProduct l k M r n → D n κ → DerivedClassConditions l k M r n κ
def K3 : Prop := ForAllDerivedClasses fun l k M r _ _ D => ∀ d q κ κ', IsSquarefreeAuxiliaryProduct l k M r (d * q) → q.Prime → D d κ → D (d * q) κ' → Kb l k q κ κ'
def DerivedKolyvaginSystem : Prop := ForallCyclotomicFieldsAndClosures fun l k M r F _ _ _ _ _ => ∃ (κ : ℕ → 𝓞 F) (ρ : Ideal (𝓞 F)), IsPlaceOver₃ r ρ ∧ (∀ (g : F ≃ₐ[ℚ] F), ∀ t < M, RaisesRootsOfUnityTo M g t → vl (g⁻¹ • ρ) (κ 1) + M ≡ 2 * t [MOD l ^ k]) ∧
  ∀ n, IsSquarefreeAuxiliaryProduct l k M r n → DerivedClassConditions l k M r n (κ n) ∧ ∀ d q, n = d * q → q.Prime → Kb l k q (κ d) (κ n)
def CharacterProjectorExists : Prop := ForallPrimesOfNumberFields fun l E _ _ P => ∀ (G : Type) [CommGroup G] [Fintype G] (φ : G →* 𝓞 E) (k : ℕ), ¬ l ∣ Nat.card G → ∃ ε : G → ℕ, ∑ g, ε g * φ g - 1 ∈ P ∧
  ∀ (x : G → ℤ), ∀ t ≤ k, ∑ g, x g * φ g ∈ P ^ t → ∀ h, (l : ℤ) ^ t ∣ ∑ g, ε g * x (g⁻¹ * h)
def DegreeOnePrimesCyclicGroup : Prop := ∀ (l s b : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (V : OpenNormalSubgroup (Ω ≃ₐ[K] Ω)) (g : Ω ≃ₐ[K] Ω), l.Prime → g ^ l ^ s ∈ V →
  ∃ q > b, ∃ (w : Ideal (𝓞 Ω)) (h : Ω ≃ₐ[K] Ω) (i : ℕ), q.Prime ∧ IsPlaceOver₃ q w ∧ ¬ l ∣ i ∧ h⁻¹ * g ^ i ∈ V ∧ ∀ z : 𝓞 Ω, h • z - z ^ q ∈ w
def ExistsAuxiliaryGaloisElement : Prop := ForallCyclotomicFieldsAndClosures fun l k M r F Ω _ _ _ _ => ∀ (A : Type) [CommGroup A] (a : (Ω ≃ₐ[F] Ω) →* A) (y b : F) (c : F ≃+* F) (η θ : Ω) (g₀ : Ω ≃ₐ[F] Ω), (∀ w : Ideal (𝓞 Ω), w.IsMaximal → w.inertia _ ≤ a.ker) →
  (∀ z, y ≠ z ^ l) → RaisesRootsOfUnityTo M c (M - 1) → c y * y = b ^ l → η ^ l = algebraMap F Ω y → θ ^ l ^ k = r → ∃ g, a g = a g₀ ^ 2 ∧ RaisesRootsOfUnityTo (l ^ k) g 1 ∧ ¬ RaisesRootsOfUnityTo (l ^ (k + 1)) g 1 ∧ g θ = θ ∧ g η ≠ η
def AuxiliaryPrimeInIdealClass : Prop := ForallCyclotomicFieldsAndClosures fun l k M r F _ _ _ _ _ => ∀ (y : 𝓞 F) (b : F) (c : F ≃+* F) (C : ClassGroup (𝓞 F)) (n : ℕ), (∀ z : F, (y : F) ≠ z ^ l) → RaisesRootsOfUnityTo M c (M - 1) → c y * y = b ^ l →
  ∃ q > n, ∃ (P : (Ideal (𝓞 F))⁰) (i : ℕ), IsAuxiliaryPrime₃ l k M r q ∧ IsPlaceOver₃ q P.1 ∧ ¬ l ∣ i ∧ ClassGroup.mk0 P = C ^ i ∧ y ^ ((q - 1) / l) - 1 ∉ P.1
def OddClassGroupUpperBound : Prop := ForallCyclotomicFieldsAndEmbeddings fun M F _ _ _ _ _ P ι => ∀ (φ : DirichletCharacter ℂ M) b j, φ.Odd → ι b = DirichletBernoulliSum φ⁻¹ → b ≠ 0 → Nat.card (ClassGroupEigenfunctionals M ℚ F (rd ι P j φ)) ≤ Ideal.absNorm P ^ vl P b
def OfE : Prop := (ST → GaussSumQuotients) ∧ (GaussSumQuotients → UnitsOfAbsoluteValueOne → GaussSumEulerSystem) ∧ (GaussSumEulerSystem → K0 → K1 → K2 → K3 → DerivedKolyvaginSystem) ∧ (ClassFieldExistence → DegreeOnePrimesCyclicGroup → ExistsAuxiliaryGaloisElement → AuxiliaryPrimeInIdealClass) ∧ (DerivedKolyvaginSystem → CharacterProjectorExists → AuxiliaryPrimeInIdealClass → OddClassGroupUpperBound)
end ProPGrothendieck.RestrictedRamification₂

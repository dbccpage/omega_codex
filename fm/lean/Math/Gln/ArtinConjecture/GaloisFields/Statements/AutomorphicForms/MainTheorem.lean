import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.AutZ
structure MainTheoremSetting where
  p : ℕ
  [hp : Fact p.Prime]
  p5 : 5 ≤ p
  j : ℂ ≃+* ℂ_[p]
  E : Type
  [fE : Field E]
  [nE : NumberField E]
  iE : E →+* ℂ
  split : Split j.toRingHom iE
  Ω : ℂ_[p]
  per : IsKatzPeriod j.toRingHom iE Ω
  L : LL
attribute [instance] MainTheoremSetting.hp MainTheoremSetting.fE MainTheoremSetting.nE
namespace MainTheoremSetting
variable (X : MainTheoremSetting) {K K₁ : Type} [Field K] [NumberField K] [Algebra X.E K] [Field K₁] [NumberField K₁] [Algebra X.E K₁]
abbrev J : ℂ →+* ℂ_[X.p] := X.j.toRingHom
abbrev Fn (S : Finset (RamanujanSelberg.Pl K)) := C(Ray S, ℂ_[X.p])
abbrev PadicDistributionSpace (S : Finset (RamanujanSelberg.Pl K)) := X.Fn S →ₗ[ℂ_[X.p]] ℂ_[X.p]
variable (K) in
def typ (st : Bool) : Set (Emb K) := if st then (ovr X.iE)ᶜ else ovr X.iE
def IsThetaMeasure (st : Bool) (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K) (μ : X.PadicDistributionSpace S) : Prop :=
  Odd π.f.n ∧ Modulus X.J (X.typ K st) S T ∧ IsTheta X.J X.L (X.typ K st) X.Ω S T π μ
def IsSetOfPlacesAbove [Algebra K K₁] (S : Finset (RamanujanSelberg.Pl K)) (S₁ : Finset (RamanujanSelberg.Pl K₁)) : Prop := ∀ w, w ∈ S₁ ↔ w.under (𝓞 K) ∈ S
def IsNormRelated [Algebra K K₁] {S : Finset (RamanujanSelberg.Pl K)} {S₁ : Finset (RamanujanSelberg.Pl K₁)} (f : X.Fn S) (f₁ : X.Fn S₁) : Prop :=
  ∀ i, IsFiniteAdeleExtension (algebraMap K K₁) i → ∀ (y : (FiniteAdeles₇ K₁)ˣ) (z : (FiniteAdeles₇ K)ˣ), (z : FiniteAdeles₇ K) = finiteAdeleNorm i y → f₁ (cls S₁ y) = f (cls S z)
end MainTheoremSetting
def AllK (P : ∀ (X : MainTheoremSetting) (K : Type) [Field K] [NumberField K] [Algebra X.E K], Prop) : Prop :=
  ∀ (X : MainTheoremSetting) (K : Type) [Field K] [NumberField K] [Algebra X.E K], P X K

def ThetaMeasureExistsUnique : Prop := AllK fun X K _ _ _ => ∀ st (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K), Odd π.f.n →
  Modulus X.J (X.typ K st) S T → (∃! μ, X.IsThetaMeasure st S T π μ) ∧
  ∀ χ wt (f : X.Fn S), IsPadicAvatarOfHeckeCharacter X.J χ wt f → Crit (X.typ K st) π wt → ∃ B, IsBracket X.L π χ S T B
def MeasureValuesAxSenTate : Prop := AllK fun X K _ _ _ => ∀ st (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K) μ, X.IsThetaMeasure st S T π μ →
  (∀ w ∉ S, π.Unr w) → ∀ s : ℂ_[X.p] ≃+* ℂ_[X.p], Continuous s →
  (∀ (z : ℂ_[X.p]) (n : ℕ), ¬ X.p ∣ n → z ^ n = 1 → s z = z) →
  (∀ w ∉ S, ∀ i, s (X.J ((euler X.L π 1 w).coeff i)) = X.J ((euler X.L π 1 w).coeff i)) →
  ∀ f : X.Fn S, (∀ g, s (f g) = f g) → s (μ f) = μ f
def MeasureChangeOfRamificationSet : Prop := AllK fun X K _ _ _ => ∀ st (S T : Finset (RamanujanSelberg.Pl K)) (w : RamanujanSelberg.Pl K) (π : Form K) μ μ', w ∉ S →
  X.IsThetaMeasure st S T π μ → X.IsThetaMeasure st (insert w S) T π μ' → ∀ (f : X.Fn S) (f' : X.Fn (insert w S)) ϖ, IsChar f → RamanujanSelberg.Unif w ϖ →
  (∀ y, f' (cls _ y) = f (cls _ y)) → μ' f' = ((euler X.L π 1 w).map X.J).eval (f (cls S (finId w ϖ))) * μ f
def MeasureTwistByCharacter : Prop := AllK fun X K _ _ _ => ∀ st (S T : Finset (RamanujanSelberg.Pl K)) (π π' : Form K) μ μ' lam wt (l : X.Fn S),
  IsPadicAvatarOfHeckeCharacter X.J lam wt l → π.IsTw lam π' → X.IsThetaMeasure st S T π μ → X.IsThetaMeasure st S T π' μ' → ∀ f, IsChar f → μ' f = μ (l * f)
def MeasureBaseChangeInduction : Prop := AllK fun X K _ _ _ => ∀ st (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra X.E K₁] [Algebra K K₁]
  [IsScalarTower X.E K K₁] (T : Finset (RamanujanSelberg.Pl K)), ∃ u : ℂ_[X.p], u ^ 4 = 1 ∧
  (IsGalois K K₁ → Odd (Module.finrank K K₁) → u = 1) ∧
  ∀ (S : Finset (RamanujanSelberg.Pl K)) (S₁ T₁ : Finset (RamanujanSelberg.Pl K₁)) (π : Form K) (π₁ : Form K₁) μ μ₁, MainTheoremSetting.IsSetOfPlacesAbove S S₁ → MainTheoremSetting.IsSetOfPlacesAbove T T₁ →
    X.IsThetaMeasure st S T π μ → X.IsThetaMeasure st S₁ T₁ π₁ μ₁ → ∀ (f : X.Fn S) (f₁ : X.Fn S₁), IsChar f → X.IsNormRelated f f₁ →
    (π₁.IsInd π → μ₁ f₁ = u ^ π₁.f.n * μ f) ∧
    (IsAbelianGalois K K₁ → π.IsBC π₁ → ∀ A : Finset (X.Fn S), (∀ α, α ∈ A ↔ IsChar α ∧ X.IsNormRelated α (1 : X.Fn S₁)) →
      A.card = Module.finrank K K₁ → μ₁ f₁ = u ^ π.f.n * ∏ α ∈ A, μ (f * α))
def MeasureTransportOfStructure : Prop := AllK fun X K _ _ _ => ∀ st fl (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra X.E K₁] (a : K ≃+* K₁)
  (S T : Finset (RamanujanSelberg.Pl K)) (S₁ T₁ : Finset (RamanujanSelberg.Pl K₁)) (π : Form K) (π₁ : Form K₁) μ μ₁,
  (∀ σ : Emb K₁, σ ∈ X.typ K₁ fl ↔ σ.comp a.toRingHom ∈ X.typ K false) →
  (∀ w w₁, Carries a.toRingHom w w₁ → (w ∈ S ↔ w₁ ∈ S₁) ∧ (w ∈ T ↔ w₁ ∈ T₁)) → π.IsConj a π₁ →
  X.IsThetaMeasure st S T π μ → X.IsThetaMeasure (xor st fl) S₁ T₁ π₁ μ₁ → ∀ i, IsFiniteAdeleExtension a.toRingHom i → ∀ (f : X.Fn S) (f₁ : X.Fn S₁),
  (∀ y : (FiniteAdeles₇ K)ˣ, f₁ (cls S₁ (Units.map i.toMonoidHom y)) = f (cls S y)) → μ₁ f₁ = μ f
def ySgn {K : Type} [Field K] [NumberField K] (S T : Finset (RamanujanSelberg.Pl K)) : (FiniteAdeles₇ K)ˣ := ∏ w ∈ S \ T, finId w (-1)
def MeasureFunctionalEquation : Prop := AllK fun X K _ _ _ => ∀ st (S T : Finset (RamanujanSelberg.Pl K)) (π π' : Form K) μ μ' ω e (cy : X.Fn S)
  (c : RamanujanSelberg.Pl K → ℂ) (m : RamanujanSelberg.Pl K → ℤ) (ϖ : ∀ w : RamanujanSelberg.Pl K, (w.adicCompletion K)ˣ),
  π.IsDual π' → π.IsCC ω → IsPadicAdelicExtension X.J e → IsPadicAvatarOfHeckeCharacter X.J (nu K) (fun _ => 1) cy → (∀ w, RamanujanSelberg.Unif w (ϖ w)) →
  (∀ w s, eps X.L π 1 w s = c w * (RamanujanSelberg.q w : ℂ) ^ (-(m w * s))) → X.IsThetaMeasure st S T π μ → X.IsThetaMeasure (!st) S (S \ T) π' μ' →
  ∀ f f' : X.Fn S, IsChar f → f * f' = cy →
  μ f = X.J (I ^ (π.f.n * Module.finrank X.E K)) *
    (X.J (ω.χ (ofFin (ySgn S T))) * (∏ σ, e σ (ySgn S T) ^ (∑ i, π.k σ i)) * f (cls S (ySgn S T)) ^ π.f.n) *
    (∏ᶠ w ∈ {w | w ∉ S}, X.J (c w) * f (cls S (finId w (ϖ w))) ^ m w) * μ' f'
def Invol (X : MainTheoremSetting) {K : Type} [Field K] [NumberField K] [Algebra X.E K] (c : K ≃ₐ[ℚ] K) : Prop := c * c = 1 ∧
  (∃ ζ : K, IsPrimitiveRoot ζ X.p ∧ c ζ = ζ⁻¹) ∧ ∀ σ : Emb K, σ ∈ X.typ K false ↔ σ.comp c.toRingEquiv.toRingHom ∈ X.typ K true
def r2 {K : Type} [Field K] [NumberField K] (c : K ≃ₐ[ℚ] K) : ℕ :=
  InfinitePlace.nrComplexPlaces (IntermediateField.fixedField (Subgroup.zpowers c))
def MeasurePolarizedSymmetry : Prop := AllK fun X K _ _ _ => ∀ st (c : K ≃ₐ[ℚ] K) (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K) μ (cy h f : X.Fn S),
  Invol X c → π.Pol c.toRingEquiv → X.IsThetaMeasure st S T π μ → IsPadicAvatarOfHeckeCharacter X.J (nu K) (fun _ => 1) cy → IsChar h → h * h = cy →
  (∀ g, ‖h g - 1‖ < 1) → IsChar f → (∀ g, ‖f g - 1‖ < 1) →
  (∀ i, IsFiniteAdeleExtension c.toRingEquiv.toRingHom i → ∀ y : (FiniteAdeles₇ K)ˣ, f (cls S (Units.map i.toMonoidHom y)) * f (cls S y) = 1) →
  Odd (r2 c + {w | Carries c.toRingEquiv.toRingHom w w ∧
    ∃ u : (w.adicCompletion K)ˣ, Valued.v u.val = 1 ∧ f (cls S (finId w u)) ≠ 1}.ncard) → μ (h * f) = 0

def KZf : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]) (L : LL) (E K : Type) [Field E] [NumberField E] [Field K]
  [NumberField K] [Algebra E K] (iE : E →+* ℂ) (Ω : ℂ_[p]) (S T : Finset (RamanujanSelberg.Pl K)) (π π' : Form K) (ω χ : HeckeCharacter₂ K) wt,
  Split j iE → Ω ≠ 0 → Modulus j (ovr iE) S T → π.IsDual π' → π.IsCC ω → χ.Alg wt → Crit (ovr iE) π wt →
  val j L (ovr iE) (fun _ => Ω) S T π χ wt =
    j (I ^ (π.f.n * Module.finrank E K) * (-1) ^ (∑ σ with σ ∉ ovr (K := K) iE, ∑ i, (π.k σ i + wt σ)) *
      (ω.χ (ofFin (ySgn S T)) * χ.χ (ofFin (ySgn S T)) ^ π.f.n) * ∏ᶠ w ∈ {w | w ∉ S}, eps L π χ w 0) *
    val j L (ovr iE)ᶜ (fun _ => Ω) S (S \ T) π' (nu K * χ⁻¹) fun σ => 1 - wt σ
def KZg : Prop := AllK fun X K _ _ _ => ∀ (c : K ≃ₐ[ℚ] K) (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K) α wt (f : X.Fn S),
  Invol X c → Odd π.f.n → π.Pol c.toRingEquiv → Modulus X.J (X.typ K false) S T →
  IsCriticalCharacter c.toRingEquiv (X.typ K false) π α wt → IsPadicAvatarOfHeckeCharacter X.J α wt f → (∀ g, ‖f g - 1‖ < 1) →
  Odd (r2 c + {w | Carries c.toRingEquiv.toRingHom w w ∧
    ∃ u : (w.adicCompletion K)ˣ, Valued.v u.val = 1 ∧ α.χ (locId w u) ≠ 1}.ncard) → br0 X.L π α S T = 0
def herm {N : ℕ} (d : Fin N → ℝ) (z : {q : Fin N × Fin N // q.1 < q.2} → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if h : a < b then z ⟨(a, b), h⟩ else if h' : b < a then star (z ⟨(b, a), h'⟩) else d a
def minor {N : ℕ} (u : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) : ℂ :=
  (Matrix.of fun a b : Fin N => if a.val < i ∧ b.val < i then u a b else if a = b then 1 else 0).det
def ArchimedeanIntegralFormula : Prop := ∀ (N : ℕ) (k : Fin N → ℤ), StrictAnti k → ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  ∫ x in {x : (Fin N → ℝ) × ({q : Fin N × Fin N // q.1 < q.2} → ℂ) | (herm x.1 x.2).PosDef},
    (∏ i : Fin N, (minor (herm x.1 x.2) (i + 1) / minor (herm x.1 x.2) i) ^ (k i + i.val : ℤ)) *
      (herm x.1 x.2).det ^ (s - N) * cexp (-(herm x.1 x.2).trace) =
    (Real.pi : ℂ) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + k i)
end ArtinGalois.AutZ

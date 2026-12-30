import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.CoefficientFormula
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.Coinduction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.WeakHypothesis
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Convolution
noncomputable section
open scoped Classical TensorProduct
open Matrix Function
namespace ArtinAllFields.EF.Op.ZetaCoefficients
open Ch ArtinAllFields.Cx Side
variable {p N : ℕ} [Fact p.Prime] {K A A' R W : Type} [Field K] [NumberField K] [CommRing A] [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S S₀ T : Set (Pl K)} {Ψ Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W}
  {χ : Kˣ →* A} {U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → A} {c : Ker N N K A} {la : (Af K)ˣ → A} {ℓ : A →+ R}

theorem map_stdTest (φ : A →+* A') : φ ∘ (stdTest : Mat K N N → A) = stdTest := funext fun _ => by simp [stdTest]

variable (p ℓ) in
structure Ext where
  B : Type
  [ring : CommRing B]
  [alg : Algebra R B]
  [padic : Algebra ℤ_[p] B]
  φ : A →+* B
  l : B →ₗ[R] R
  eq : ∀ a, l (φ a) = ℓ a

attribute [instance] Ext.ring Ext.alg Ext.padic

variable (p ℓ) in
def ext : Ext p ℓ where
  B := R ⊗[ℤ] A
  padic := ((Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := A)).toRingHom.comp (algebraMap ℤ_[p] A)).toAlgebra
  φ := Algebra.TensorProduct.includeRight.toRingHom
  l := ℓ.toIntLinearMap.liftBaseChange R
  eq a := one_smul R (ℓ a)

variable [NeZero N]

section
variable (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la)
include h

omit [NeZero N] in
theorem map_wt (φ : A →+* A') (a y x) : Tr.wt X S (φ ∘ Φ) (φ ∘ la) a y x = φ (Tr.wt X S Φ la a y x) := by simp [Tr.wt, Tr.ringHom_map_ori_of_isNilpotent h.nil]

section
variable (E : Ext p ℓ) {Θ₂ Θ₁ : OrdinaryCoefficientSystem N K E.B (CoinducedModule₃ R E.B W)} (k : X.IsPair' S T U₁ U₂ Θ₂ Θ₁) (le : S₀ ⊆ S) (L₂ : IsLift X S₀ U₂ Ψ₂ Θ₂) (L₁ : IsLift X S₀ U₁ Ψ₁ Θ₁)
include k le L₂ L₁

theorem coeffCo_eq_sand_zetaGen (s f) (m : f ∈ Ψ₂.sub s) :
    coeffCo X S U₁ U₂ Φ c la ℓ Ψ₁.of s f = operatorCoefficient E.l Ψ₂ Ψ₁ (X.zetaGen S U₁ U₂ (E.φ ∘ Φ) (E.φ ∘ c ·) (E.φ ∘ la) Θ₂ Θ₁) (Ψ₂.of s f) := by
  have m' := (L₂.isChange E.l).sub s f m
  rw [operatorCoefficient_apply, (L₂.isChange E.l).of m, map_zetaGen (h.map E.φ) k m' _ L₁.down_of]
  obtain ⟨π, m'⟩ := k.mem m'
  refine zetaCo_congr h E.φ (h.map E.φ) (coef_top A ((BorelIwasawa.coef_enlarge le h.lv₂).le (L₂.le s m)) ((1 : A) ⊗ₜ[ℤ] ·) (by simp)) m'
    (fun _ => contract ℓ) (evAt 1) Ψ₁.of s fun a y x b => ?_
  simp [TensorProduct.smul_tmul', map_wt h, ← E.eq]

theorem coeffGen_eq_sand_zetaGen : coeffGen X S U₁ U₂ Φ c la ℓ Ψ₂ Ψ₁ = operatorCoefficient E.l Ψ₂ Ψ₁ (X.zetaGen S U₁ U₂ (E.φ ∘ Φ) (E.φ ∘ c ·) (E.φ ∘ la) Θ₂ Θ₁) :=
  Cx.Cv.desc_eq (coeffCo_eq_sand_zetaGen h E k le L₂ L₁)
end

variable (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁)
include k

theorem coeffGen_of {s f} (m : f ∈ Ψ₂.sub s) : coeffGen X S U₁ U₂ Φ c la ℓ Ψ₂ Ψ₁ (Ψ₂.of s f) = coeffCo X S U₁ U₂ Φ c la ℓ Ψ₁.of s f := by
  have E := ext p ℓ
  obtain ⟨Θ, k, L₂, L₁⟩ := exists_lift E.B k
  rw [coeffGen_eq_sand_zetaGen h E k subset_rfl L₂ L₁, coeffCo_eq_sand_zetaGen h E k subset_rfl L₂ L₁ s f m]

theorem coeffGen_isHom : IsHom 0 (coeffGen X S U₁ U₂ Φ c la ℓ Ψ₂ Ψ₁) := by
  have E := ext p ℓ
  obtain ⟨Θ, k, L₂, L₁⟩ := exists_lift E.B k
  rw [coeffGen_eq_sand_zetaGen h E k subset_rfl L₂ L₁]
  exact L₂.isHom E.l L₁ ((h.map E.φ).isHom k)

theorem coeffGen_finite (x) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (y : ι → Ψ₁.Ch),
    ∀ ℓ : A →+ R, coeffGen X S U₁ U₂ Φ c la ℓ Ψ₂ Ψ₁ x = ∑ i, ℓ (a i) • y i := by
  induction x using Sys.Ch.ind with
  | of s f m => simpa only [coeffGen_of h k m] using coeffCo_finite h k m
  | add _ _ u v =>
    obtain ⟨ι, _, a, y, u⟩ := u
    obtain ⟨κ, _, b, z, v⟩ := v
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim y z, by simp [u, v]⟩

theorem coeffGen_congr (φ : A →+* A') {χ' Φ' la'} (h' : X.IsGeneralZetaKernel S T χ' U₁ U₂ Φ' (φ ∘ c ·) la') {ℓ' : A' →+ R} (eΦ : φ ∘ Φ = Φ')
    (e : ∀ x b, ℓ (la x * b) = ℓ' (la' x * φ b)) : coeffGen X S U₁ U₂ Φ c la ℓ Ψ₂ Ψ₁ = coeffGen X S U₁ U₂ Φ' (φ ∘ c ·) la' ℓ' Ψ₂ Ψ₁ :=
  Cx.Cv.desc_congr fun s _ m => zetaCo_congr h φ h' (tens_mem A k m) (tens_mem A' k m) (fun _ => contract ℓ) (contract ℓ') Ψ₁.of s fun a y x b => by
    rw [mul_comm b, mul_comm (φ b)]
    simp [TensorProduct.smul_tmul', Tr.wt, mul_assoc, e, Tr.ringHom_map_ori_of_isNilpotent h.nil, ← eΦ]
end

variable (E : Ext p ℓ) (Θ : OrdinaryCoefficientSystem N K E.B (CoinducedModule₃ R E.B W))

variable (X T Ψ) in
structure IsOrdLift : Prop where
  ord : X.IsOrd T Ψ
  ord' : X.IsOrd T Θ
  lift : IsLift X T (cong p K N) Ψ Θ

theorem exists_ordLift (k : X.IsOrd T Ψ) : ∃ Θ, IsOrdLift X T Ψ E Θ := by
  obtain ⟨π, B, h, rfl⟩ | ⟨π, B₀, B, h₀, h, rfl⟩ := k.toPair'.cases_eq
  exacts [⟨_, k, .sys _ _ h, isLift_sys ..⟩, ⟨_, k, .rel _ _ _ h₀ h, isLift_rel ..⟩]

theorem ordLift_coef (C : X.Coef N R T) : IsOrdLift X T (C.sys (cong p K N)) E ((coCoef E.B C).sys (cong p K N)) :=
  ⟨.sys _ _ C.supp, .sys _ _ C.supp, isLift_sys ..⟩

theorem isMap_hecke (k : X.IsOrd T Ψ) (lev : IsLev p T) {v} (hv : v ∉ T) (i) : Ψ.IsMap Ψ id id (heckeP v i) := by
  obtain ⟨π, B, h, rfl⟩ | ⟨π, B₀, B, h₀, h, rfl⟩ := k.toPair'.cases_eq
  exacts [HeckeOperators.isMap_sys X lev hv h i, HeckeOperators.isMap_rel X lev hv h₀ h i]

variable {E Θ} (L : IsOrdLift X T Ψ E Θ) (h : IsZeta X S χ c la)
include L h

protected theorem IsOrdLift.coeff (le : T ⊆ S) : coeff X S c la ℓ Ψ = operatorCoefficient E.l Ψ Ψ (X.zeta S (E.φ ∘ c ·) (E.φ ∘ la) Θ) := by
  rw [coeff_eq, coeffGen_eq_sand_zetaGen h.toZ' E (L.ord'.mono le h.lev.finite h.toZ'.lv₁).toPair' le L.lift L.lift, map_stdTest]; rfl

protected theorem IsOrdLift.hecke (le : T ⊆ S) (lev : IsLev p T) {v} (hv : v ∉ T) (i) :
    hecke v i Ψ * coeff X S c la ℓ Ψ = operatorCoefficient E.l Ψ Ψ (hecke v i Θ * X.zeta S (E.φ ∘ c ·) (E.φ ∘ la) Θ) ∧
      coeff X S c la ℓ Ψ * hecke v i Ψ = operatorCoefficient E.l Ψ Ψ (X.zeta S (E.φ ∘ c ·) (E.φ ∘ la) Θ * hecke v i Θ) := by
  have o : Over (hecke v i Ψ) (hecke v i Θ) := L.lift.over_map L.lift (isMap_hecke L.ord lev hv i) (isMap_hecke L.ord' lev hv i) fun _ _ F _ a =>
    funext fun x => by simp only [heckeP, Function.comp_apply, Pi.smul_apply, HeckeOperators.heckeT_out, map_zsmul, map_sum]
  rw [L.coeff h le]
  exact (o.mul E.l _).imp .symm .symm

end ArtinAllFields.EF.Op.ZetaCoefficients

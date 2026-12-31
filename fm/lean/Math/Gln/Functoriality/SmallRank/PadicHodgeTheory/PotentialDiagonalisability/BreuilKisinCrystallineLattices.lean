import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
section

open scoped TensorProduct Matrix

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev PadicCoeffField (p : ℕ) [Fact p.Prime] : Type := IntermediateField ℚ_[p] (Qp p)
def OE (E : PadicCoeffField p) : Subalgebra ℤ_[p] (Qp p) where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [norm_mul]; exact mul_le_one₀ a.2 (norm_nonneg _) b.2⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
  algebraMap_mem' := fun a => ⟨E.algebraMap_mem (a : ℚ_[p]), by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
    exact (PadicAlgCl.norm_extends p _).le.trans a.2⟩
def IsUnif (K : PadicCoeffField p) (π : Qp p) : Prop :=
  π ∈ K ∧ π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖

instance : IsDomain (Fl p) := PreTilt.isDomain _ _ _ (PadicComplexInt.integers p) p
variable (p) in
abbrev Cfl : Type := FractionRing (Fl p)
instance : CharP (Cfl p) p := charP_of_injective_algebraMap (IsFractionRing.injective (Fl p) _) p
variable (p) in
abbrev WittVectorsOfTilt : Type := WittVector p (Cfl p)
instance : Algebra ℤ_[p] (WittVectorsOfTilt p) := (zpW p (Cfl p)).toAlgebra
def ainfToWittTilt : Ainf p →ₐ[ℤ_[p]] WittVectorsOfTilt p := ⟨WittVector.map (algebraMap (Fl p) (Cfl p)), wittVector_map_padicInt _⟩
def σW (g : Γ p) : WittVectorsOfTilt p →ₐ[ℤ_[p]] WittVectorsOfTilt p :=
  ⟨WittVector.map (IsFractionRing.map (σF_injective g)), wittVector_map_padicInt _⟩
def φW : WittVectorsOfTilt p →ₐ[ℤ_[p]] WittVectorsOfTilt p := ⟨WittVector.map (frobenius (Cfl p) p), wittVector_map_padicInt _⟩
def coeffTensorMap (A : Type) [CommRing A] [Algebra ℤ_[p] A] {B B' : Type} [CommRing B] [Algebra ℤ_[p] B]
    [CommRing B'] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') : A ⊗[ℤ_[p]] B →ₐ[A] A ⊗[ℤ_[p]] B' :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f

def WittResidueFieldSet (K : PadicCoeffField p) : Set (Ainf p) := {a | ∀ i, (∃ f, 0 < f ∧ a.coeff i ^ p ^ f = a.coeff i) ∧
  ∀ g ∈ K.fixingSubgroup, σF g (a.coeff i) = a.coeff i}
def Sfr (K : PadicCoeffField p) (u : Fl p) : Set (Ainf p) :=
  {x | ∃ a : ℕ → Ainf p, (∀ i, a i ∈ WittResidueFieldSet K) ∧ ∀ N, tm u ^ N ∣ x - ∑ i ∈ Finset.range N, a i * tm u ^ i}
def BreuilKisinCoeffSubmodule (K E : PadicCoeffField p) (u : Fl p) : Submodule (OE E) (OE E ⊗[ℤ_[p]] Ainf p) :=
  Submodule.span _ ((fun x => (1 : OE E) ⊗ₜ x) '' Sfr K u)
variable (p) in
def xi : Ainf p := p - tm (pb p)

variable (p) in
def EmertonGeeBreuilKisinModules : Prop :=
  ∀ (n h : ℕ) (K E : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (OE E)) (π : Qp p) (u e : Fl p),
    FiniteDimensional ℚ_[p] K → FiniteDimensional ℚ_[p] E → (∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E) →
    Crys K.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) →
    (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
    IsUnif K π → (u.untilt : ℂ_[p]) = π → (e ^ p).untilt = 1 → e.untilt ≠ 1 →
    ∃ (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (𝒜 ℬ : Matrix (Fin n) (Fin n) (OE E ⊗[ℤ_[p]] Ainf p)),
      (∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E u) ∧
      Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt) ∧
      𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ h)) • (1 : Matrix (Fin n) (Fin n) _) ∧
      ∀ g ∈ K.fixingSubgroup, ∃ U : Matrix (Fin n) (Fin n) (OE E ⊗[ℤ_[p]] Ainf p),
        (ρ g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) =
          Y.val * (1 + ((1 : OE E) ⊗ₜ[ℤ_[p]] ((tm e - 1) * tm u)) • U).map (coeffTensorMap _ ainfToWittTilt) ∧
        (σF g u = u → U = 0)

end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A]

def Coef : Prop := (∀ a : A, (p : A) * a = 0 → a = 0) ∧ IsAdicComplete (span {(p : A)}) A
def J0 : Ideal (Ainf p) := span {(p : Ainf p)} ⊔ RingHom.ker (θ p)
def TensorAinfIdeal : Ideal (A ⊗[ℤ_[p]] Ainf p) :=
  (J0 p).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A))
def AinfWithCoefficients : Type := AdicCompletion (TensorAinfIdeal p A) (A ⊗[ℤ_[p]] Ainf p)
instance : CommRing (AinfWithCoefficients p A) := inferInstanceAs (CommRing (AdicCompletion (TensorAinfIdeal p A) _))
instance : Algebra (A ⊗[ℤ_[p]] Ainf p) (AinfWithCoefficients p A) :=
  inferInstanceAs (Algebra _ (AdicCompletion (TensorAinfIdeal p A) _))
def aR : A →+* AinfWithCoefficients p A := (algebraMap (A ⊗[ℤ_[p]] Ainf p) _).comp (algebraMap A _)
def iR : Ainf p →+* AinfWithCoefficients p A := (algebraMap (A ⊗[ℤ_[p]] Ainf p) _).comp
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A)).toRingHom
def RP : Type := Localization.Away (p : AinfWithCoefficients p A)
instance : CommRing (RP p A) := inferInstanceAs (CommRing (Localization.Away (p : AinfWithCoefficients p A)))
instance : Algebra (AinfWithCoefficients p A) (RP p A) := inferInstanceAs (Algebra _ (Localization.Away (p : AinfWithCoefficients p A)))
instance : IsLocalization.Away (p : AinfWithCoefficients p A) (RP p A) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : AinfWithCoefficients p A)))
def M0 : Subalgebra (AinfWithCoefficients p A) (RP p A) :=
  Algebra.adjoin _ {y | ∃ x ∈ J0 p, (p : RP p A) * y = algebraMap _ _ (iR p A x)}
def AmaxWithCoefficients : Type := PadicCompletionRing₂ p (M0 p A)
instance : CommRing (AmaxWithCoefficients p A) := inferInstanceAs (CommRing (PadicCompletionRing₂ p (M0 p A)))
instance : Algebra (M0 p A) (AmaxWithCoefficients p A) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (M0 p A)))
instance : Algebra (AinfWithCoefficients p A) (AmaxWithCoefficients p A) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (M0 p A)))
def BmaxPlusWithCoefficients : Type := Localization.Away (p : AmaxWithCoefficients p A)
instance : CommRing (BmaxPlusWithCoefficients p A) := inferInstanceAs (CommRing (Localization.Away (p : AmaxWithCoefficients p A)))
instance : Algebra (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) := inferInstanceAs (Algebra _ (Localization.Away (p : AmaxWithCoefficients p A)))
instance : IsLocalization.Away (p : AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : AmaxWithCoefficients p A)))
def rB : AinfWithCoefficients p A →+* BmaxPlusWithCoefficients p A := (algebraMap (AmaxWithCoefficients p A) _).comp (algebraMap (AinfWithCoefficients p A) _)
def ThetaKernelIdeal : Ideal (RP p A) := (RingHom.ker (θ p)).map ((algebraMap (AinfWithCoefficients p A) _).comp (iR p A))
def BdRPlusWithCoefficients : Type := AdicCompletion (ThetaKernelIdeal p A) (RP p A)
instance : CommRing (BdRPlusWithCoefficients p A) := inferInstanceAs (CommRing (AdicCompletion (ThetaKernelIdeal p A) _))
instance : Algebra (RP p A) (BdRPlusWithCoefficients p A) := inferInstanceAs (Algebra _ (AdicCompletion (ThetaKernelIdeal p A) _))
def coeffAinfToBdRPlus : AinfWithCoefficients p A →+* BdRPlusWithCoefficients p A := (algebraMap (RP p A) _).comp (algebraMap (AinfWithCoefficients p A) _)

section maps
variable {p A} {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
structure Mor (p : ℕ) [Fact p.Prime] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
    [Algebra ℤ_[p] A'] where
  x : A →ₐ[ℤ_[p]] A'
  f : Ainf p →ₐ[ℤ_[p]] Ainf p
  hf : ∀ a ∈ J0 p, f a ∈ J0 p
namespace Mor
variable (m : Mor p A A')
def R : AinfWithCoefficients p A →+* AinfWithCoefficients p A' :=
  compMap _ _ (Algebra.TensorProduct.map m.x m.f).toRingHom (by
    rw [TensorAinfIdeal, map_le_iff_le_comap]
    intro a ha
    simpa [TensorAinfIdeal] using mem_map_of_mem (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A'))
      (m.hf a ha))
theorem R_tmul (a : A) (b : Ainf p) : m.R (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] b)) =
    algebraMap _ _ (m.x a ⊗ₜ[ℤ_[p]] m.f b) := compMap_of _ _ _ _ _
theorem morphism_map_ainf (b : Ainf p) : m.R (iR p A b) = iR p A' (m.f b) := by
  simpa [iR] using m.R_tmul 1 b
theorem morphism_map_coeff (a : A) : m.R (aR p A a) = aR p A' (m.x a) := by
  simpa [aR] using m.R_tmul a 1
def P : RP p A →+* RP p A' :=
  IsLocalization.map (M := Submonoid.powers (p : AinfWithCoefficients p A)) (T := Submonoid.powers (p : AinfWithCoefficients p A')) _
    m.R (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
theorem P_alg (r : AinfWithCoefficients p A) : m.P (algebraMap _ _ r) = algebraMap _ _ (m.R r) :=
  IsLocalization.map_eq _ _
theorem P_mem : ∀ y ∈ M0 p A, m.P y ∈ M0 p A' := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e⟩ := hy
    exact Algebra.subset_adjoin ⟨m.f x, m.hf x hx, by simpa [P_alg, morphism_map_ainf] using congrArg m.P e⟩
  | algebraMap r => rw [P_alg]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
def M : AmaxWithCoefficients p A →+* AmaxWithCoefficients p A' := padicCompletionMap₂ p (m.P.restrict _ _ m.P_mem)
def B : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A' :=
  IsLocalization.map (M := Submonoid.powers (p : AmaxWithCoefficients p A)) (T := Submonoid.powers (p : AmaxWithCoefficients p A')) _
    m.M (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
def D (h : ∀ a, θ p a = 0 → θ p (m.f a) = 0) : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A' :=
  compMap _ _ m.P (by
    rw [ThetaKernelIdeal, map_le_iff_le_comap]
    intro a ha
    simpa [ThetaKernelIdeal, P_alg, morphism_map_ainf] using
      mem_map_of_mem ((algebraMap (AinfWithCoefficients p A') (RP p A')).comp (iR p A')) (h a ha))
end Mor

theorem J0_map (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (h : ∀ a, θ p a = 0 → f a ∈ J0 p) :
    ∀ a ∈ J0 p, f a ∈ J0 p := by
  intro a ha
  have : J0 p ≤ (J0 p).comap f := sup_le
    (by simpa [span_le, J0] using mem_sup_left (mem_span_singleton_self (p : Ainf p))) h
  exact this ha
variable (A) in
def mσ (g : Γ p) : Mor p A A := ⟨AlgHom.id _ _, σA g, J0_map _ fun a h =>
  mem_sup_right (show θ p _ = 0 by rw [θ_σA, h, map_zero])⟩
variable (p A) in
def mφ : Mor p A A := ⟨AlgHom.id _ _, φA, J0_map _ fun a h => by
  obtain ⟨w, hw⟩ := φA_sub a
  rw [hw]
  exact add_mem (mem_sup_right (pow_mem_of_mem _ h _ (Fact.out : p.Prime).pos))
    (mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _)))⟩
def mx (x : A →ₐ[ℤ_[p]] A') : Mor p A A' := ⟨x, AlgHom.id _ _, fun _ h => h⟩
variable (A) in
def gD (g : Γ p) : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A := (mσ A g).D fun a h => by
  change θ p (σA g a) = 0
  rw [θ_σA, h, map_zero]
def xD (x : A →ₐ[ℤ_[p]] A') : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A' := (mx x).D fun _ h => h
end maps

def xiD : BdRPlusWithCoefficients p A := coeffAinfToBdRPlus p A (iR p A (xi p))
def IsSmallInDeRham (κ m : ℕ) (y : BdRPlusWithCoefficients p A) : Prop := ∃ r d, y = (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r + xiD p A ^ κ * d
def IsPowMultipleOfAmax (m : ℕ) (y : BmaxPlusWithCoefficients p A) : Prop := ∃ z : AmaxWithCoefficients p A, y = (p : BmaxPlusWithCoefficients p A) ^ m * algebraMap _ _ z
def IsIota (ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A) : Prop := (∀ r, ι (rB p A r) = coeffAinfToBdRPlus p A r) ∧
  ∀ κ y, IsPowMultipleOfAmax p A κ y → IsSmallInDeRham p A κ 0 (ι y)
open Classical in
def iota : BmaxPlusWithCoefficients p A → BdRPlusWithCoefficients p A := if h : ∃ ι, IsIota p A ι then h.choose else 0

end
end PadicHodge
end
section

open scoped TensorProduct Matrix Nat Classical
open Ideal

namespace PadicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ep : Fl p := Classical.epsilon fun e => (e ^ p).untilt = 1 ∧ e.untilt ≠ 1
def mu1 : Ainf p := tm (ep p) - 1
def mu : Ainf p := tm (ep p ^ p) - 1
def tC : Acris p := logT (ep p ^ p)
variable {p}
def nF (x : Fl p) : ℝ := ‖(x.untilt : ℂ_[p])‖
def IsResidueProjection (f : Fl p →+* Fl p) : Prop := ∀ x, nF (x - f x) < 1 ∧ ∃ n, 0 < n ∧ f x ^ p ^ n = f x
variable (p)
def pi0 : Fl p →+* Fl p := @Classical.epsilon _ ⟨RingHom.id _⟩ IsResidueProjection
def piA : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨WittVector.map (pi0 p), wittVector_map_padicInt _⟩
def thP : AinfP p →+* ℂ_[p] :=
  (IsLocalization.Away.lift (S := Localization.Away (p : PadicComplexIntegers₃ p)) (p : PadicComplexIntegers₃ p) (g := (𝓞_ℂ_[p]).subtype)
    (by simpa using p_ne_zero)).comp (fontaineThetaInvertP (PadicComplexIntegers₃ p) p)
def thD : BdRPlus p →+* ℂ_[p] :=
  (Ideal.Quotient.lift (kerP p) (thP p) fun a ha => by
    have h : fontaineThetaInvertP (PadicComplexIntegers₃ p) p a = 0 := ha
    unfold thP
    exact (RingHom.comp_apply _ _ _).trans (by erw [h]; exact map_zero _)).comp
    (AdicCompletion.evalOneₐ (kerP p)).toRingHom
def aD : Ainf p →+* BdRPlus p := (algebraMap (AinfP p) _).comp (algebraMap (Ainf p) _)
variable {p} in
def IsAlg (f : Qp p →+* BdRPlus p) : Prop :=
  (∀ a, thD p (f a) = a) ∧ ∀ a : ℤ_[p], f (algebraMap _ _ a) = aD p (algebraMap _ _ a)
def algClosureToBdRPlus : Qp p → BdRPlus p := if h : ∃ f, IsAlg f then h.choose else 0

section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
def mπ : Mor p A A := if h : ∀ a ∈ J0 p, piA p a ∈ J0 p then ⟨AlgHom.id _ _, piA p, h⟩
  else mx (AlgHom.id _ _)
def iP : AinfP p →+* RP p A :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p)) (T := Submonoid.powers (p : AinfWithCoefficients p A)) _
    (iR p A) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
theorem iP_algebraMap (a : Ainf p) : iP p A (algebraMap _ _ a) = algebraMap _ _ (iR p A a) :=
  IsLocalization.map_eq _ _
theorem iP_mem_M0_of_mem_Acris0 : ∀ y ∈ Acris0 p, iP p A y ∈ M0 p A := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, n, hn⟩ := hy
    obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
    obtain ⟨u, hu⟩ : IsUnit (p : AinfP p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
    have e : y = algebraMap (Ainf p) _ (algebraMap ℤ_[p] _ c) * (u⁻¹ * algebraMap _ _ x) ^ n := by
      refine (isUnit_factorial (p := p) n).mul_left_cancel ?_
      have h2 := congrArg (fun z => algebraMap (Ainf p) (AinfP p) (algebraMap ℤ_[p] _ z)) hc
      simp only [map_mul, map_natCast, map_pow] at h2
      rw [hn, ← mul_assoc, h2, ← mul_pow, ← hu, Units.mul_inv_cancel_left]
    rw [e, map_mul, map_pow, iP_algebraMap]
    refine mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (Algebra.subset_adjoin ?_) _)
    refine ⟨x, mem_sup_right hx, ?_⟩
    rw [← iP_algebraMap, ← map_natCast (iP p A), ← map_mul, ← hu, Units.mul_inv_cancel_left]
  | algebraMap r => rw [iP_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
def cM : Acris p →+* AmaxWithCoefficients p A := padicCompletionMap₂ p ((iP p A).restrict _ _ (iP_mem_M0_of_mem_Acris0 p A))
def tB : BmaxPlusWithCoefficients p A := algebraMap (AmaxWithCoefficients p A) _ (cM p A (tC p))
theorem kerP_le : kerP p ≤ (ThetaKernelIdeal p A).comap (iP p A) := by
  intro y hy
  obtain ⟨⟨a, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : Ainf p)) y
  have h1 : fontaineThetaInvertP (PadicComplexIntegers₃ p) p (algebraMap (Ainf p) (AinfP p) a) = 0 :=
    e ▸ (kerP p).mul_mem_right _ hy
  have h2 : algebraMap (PadicComplexIntegers₃ p) (Localization.Away (p : PadicComplexIntegers₃ p)) (θ p a) = 0 :=
    (IsLocalization.lift_eq (S := Localization.Away (p : Ainf p)) _ a).symm.trans h1
  have h3 : θ p a = 0 := IsLocalization.injective (Localization.Away (p : PadicComplexIntegers₃ p))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (p : PadicComplexIntegers₃ p) ≠ 0 from fun h =>
      p_ne_zero (by simpa using congrArg Subtype.val h))) (by rw [h2, map_zero])
  obtain ⟨u, hu⟩ := IsLocalization.map_units (AinfP p) (⟨_, n, rfl⟩ : Submonoid.powers (p : Ainf p))
  have : y = algebraMap _ _ a * u⁻¹ := by rw [← e, ← hu, Units.mul_inv_cancel_right]
  rw [mem_comap, this, map_mul, iP_algebraMap]
  exact mul_mem_right _ _ (mem_map_of_mem ((algebraMap (AinfWithCoefficients p A) _).comp (iR p A)) h3)
def jD : BdRPlus p →+* BdRPlusWithCoefficients p A := compMap _ _ (iP p A) (kerP_le p A)
variable {p A}
def Smooth {T : Type} (σ : Γ p → T → T) (y : T) : Prop :=
  ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∀ g ∈ H, σ g y = y
def IsNiceWithCoefficients (r : AinfWithCoefficients p A) : Prop := (∃ x, nF x < 1 ∧ iR p A (tm x) ∣ r - (mπ p A).R r) ∧
  Smooth (fun g => (mσ A g).R) ((mπ p A).R r)
end

variable {p}
abbrev Sg (E : PadicCoeffField p) : Type := E →ₐ[ℚ_[p]] Qp p
def inc {E E' : PadicCoeffField p} (h : E ≤ E') : OE E →ₐ[ℤ_[p]] OE E' :=
  Subalgebra.inclusion fun _ hx => ⟨h hx.1, hx.2⟩
def toL {n : ℕ} {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) : LRep p n :=
  fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
def IsIdem (e : Sg E → BdRPlusWithCoefficients p (OE E)) : Prop := CompleteOrthogonalIdempotents e ∧
  ∀ σ (a : OE E), coeffAinfToBdRPlus p _ (aR p _ a) * e σ = jD p _ (algClosureToBdRPlus p (σ ⟨a, a.2.1⟩)) * e σ
def eS : Sg E → BdRPlusWithCoefficients p (OE E) := Classical.epsilon (IsIdem E)
variable {E} {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def Del (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) :=
  Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * xiD p A ^ lam σ l

structure Dat (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) where
  P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)
  Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)
  c : ℕ
  PQ : P * Q = tB p A ^ c • (1 : Matrix (Fin n) (Fin n) _)
  A0 : GL (Fin n) (BmaxPlusWithCoefficients p A)
  phi : P.map (mφ p A).B = P * A0.val
  sm : ∀ i j, Smooth (fun g => (mσ A g).B) (A0.val i j)
  γ : GL (Fin n) (BdRPlusWithCoefficients p A)
  M : GL (Fin n) (BdRPlusWithCoefficients p A)
  lat : P.map (iota p A) * γ.val = M.val * Del lam o

variable {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}
structure GalOn (δ : Dat lam o) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) : Prop where
  op : IsOpen (H : Set (Γ p))
  hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
  one : ∀ g ∈ H, ∀ i j, (p : A) ∣ ((ρ g).val - 1) i j
  cont : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, (p : A) ^ k ∣ ((ρ g).val - 1) i j
  inv : ∀ g ∈ H, (ρ g).val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P
  fixγ : ∀ g ∈ H, δ.γ.val.map (gD A g) = δ.γ.val
  fixE : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a
def Over {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'}
    (δ : Dat lam o) (δ' : Dat lam o') : Prop :=
  δ'.P = δ.P.map (mx x).B ∧ δ'.A0.val = δ.A0.val.map (mx x).B ∧ δ'.γ.val = δ.γ.val.map (xD x)

def IsIntegralRepOn (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := ∀ g ∈ H, ∀ i j, ‖(ρ g).val i j‖ ≤ 1
def ConjStep (ρ ρ' : LRep p n) : Prop := ∃ (H : Subgroup (Γ p)) (X : GL (Fin n) (Qp p)),
  Crys H ρ ∧ IsIntegralRepOn H ρ ∧ IsIntegralRepOn H ρ' ∧ ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹
def FamStep (ρ ρ' : LRep p n) : Prop :=
  ∃ (H : Subgroup (Γ p)) (X : Type) (𝒜 : Subalgebra (Qp p) (X → ℂ_[p])) (r : X → LRep p n)
    (M : Γ p → Multiset ℤ) (x y : X), IsDomain 𝒜 ∧
    (∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
    (∀ g ∈ H, ∀ i j, (fun x => (((r x g).val i j : Qp p) : ℂ_[p])) ∈ 𝒜) ∧
    (∀ x, ∀ g ∈ H, ∀ i j, ‖((r x g).val - 1) i j‖ ≤ ‖(p : Qp p)‖) ∧
    (∀ ε > 0, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ x i j, ‖((r x g).val - 1) i j‖ ≤ ε) ∧
    (∀ x, Crys H (r x) ∧ DeR H (r x) ∧ ∀ γ, HasHT H (r x) γ (M γ)) ∧ r x = ρ ∧ r y = ρ'
def Rel : LRep p n → LRep p n → Prop := Relation.ReflTransGen fun a b => ConjStep a b ∨ FamStep a b
def IsAttachedToDatum {E' : PadicCoeffField p} {o : OE E →ₐ[ℤ_[p]] OE E'} (δ : Dat lam o) (ρ : LRep p n) : Prop :=
  ∀ κ m, ∃ (δ' : Dat lam o) (H : Subgroup (Γ p)) (ρ' : Γ p → GL (Fin n) (OE E')), δ'.A0 = δ.A0 ∧
    (∀ i j, IsSmallInDeRham p _ κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalOn δ' H ρ' ∧ Rel ρ (toL ρ')

structure Dom (E : PadicCoeffField p) (A : Type) [CommRing A] [Algebra ℤ_[p] A] where
  coef : Coef p A
  o : OE E →ₐ[ℤ_[p]] A
  s : A
  X : Type
  𝒜 : Subalgebra (Qp p) (X → ℂ_[p])
  dom : IsDomain 𝒜
  closed : ∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜
  fld : X → PadicCoeffField p
  fin : ∀ x, FiniteDimensional ℚ_[p] (fld x)
  le : ∀ x, E ≤ fld x
  pt : ∀ x, A →ₐ[ℤ_[p]] OE (fld x)
  pt_o : ∀ x, (pt x).comp o = inc (le x)
  mem : ∀ a, (fun x => ((pt x a : Qp p) : ℂ_[p])) ∈ 𝒜
  x0 : X
  x1 : X
  s0 : pt x0 s = 0
  s1 : pt x1 s = 1

end
end PadicHodge
end

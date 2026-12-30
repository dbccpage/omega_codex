import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltAndAinf

open scoped TensorProduct Nat
open Ideal

namespace PadicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AinfP : Type := Localization.Away (p : Ainf p)
instance : CommRing (AinfP p) := inferInstanceAs (CommRing (Localization.Away (p : Ainf p)))
instance : Algebra (Ainf p) (AinfP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))
instance : Algebra ℤ_[p] (AinfP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))
instance : IsScalarTower ℤ_[p] (Ainf p) (AinfP p) := .of_algebraMap_eq fun _ => rfl
instance : IsLocalization.Away (p : Ainf p) (AinfP p) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : Ainf p)))
def kerP : Ideal (AinfP p) := RingHom.ker (fontaineThetaInvertP (PadicComplexIntegers₃ p) p)
def dividedPowerGenerators : Set (AinfP p) :=
  {y | ∃ x : Ainf p, θ p x = 0 ∧ ∃ n : ℕ, (n ! : AinfP p) * y = algebraMap _ _ x ^ n}
def Acris0 : Subalgebra (Ainf p) (AinfP p) := Algebra.adjoin _ (dividedPowerGenerators p)
def Acris : Type := PadicCompletionRing₂ p (Acris0 p)
instance : CommRing (Acris p) := inferInstanceAs (CommRing (PadicCompletionRing₂ p (Acris0 p)))
instance : Algebra (Acris0 p) (Acris p) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (Acris0 p)))
instance : Algebra (Ainf p) (Acris p) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (Acris0 p)))
instance : IsScalarTower (Ainf p) (Acris0 p) (Acris p) := .of_algebraMap_eq fun _ => rfl
def muSet : Set (Ainf p) := {y | ∃ e : Fl p, e.untilt = 1 ∧ e ≠ 1 ∧ y = tm e - 1}
def muMon : Submonoid (Acris p) := (Submonoid.closure (muSet p)).map (algebraMap (Ainf p) (Acris p))
def Bcris : Type := Localization (muMon p)
instance : CommRing (Bcris p) := inferInstanceAs (CommRing (Localization (muMon p)))
instance : Algebra (Acris p) (Bcris p) := inferInstanceAs (Algebra _ (Localization (muMon p)))
instance : IsLocalization (muMon p) (Bcris p) :=
  inferInstanceAs (IsLocalization _ (Localization (muMon p)))
instance : Algebra ℤ_[p] (Bcris p) := ((algebraMap (Acris p) (Bcris p)).comp
  ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p)))).toAlgebra
abbrev Bst : Type := Polynomial (Bcris p)
abbrev BdRPlus : Type := BDeRhamPlus (PadicComplexIntegers₃ p) p
instance instAlgebraAinfPBdRp : Algebra (AinfP p) (BdRPlus p) :=
  inferInstanceAs (Algebra (AinfP p) (AdicCompletion (kerP p) (AinfP p)))
abbrev BdR : Type := BDeRham (PadicComplexIntegers₃ p) p
instance instCommRingBdR : CommRing (BdR p) := inferInstanceAs (CommRing (Localization _))
instance instAlgebraBdRpBdR : Algebra (BdRPlus p) (BdR p) := inferInstanceAs (Algebra (BdRPlus p) (Localization _))
instance instAlgebraPadicIntBdR : Algebra ℤ_[p] (BdR p) := ((algebraMap (BdRPlus p) (BdR p)).comp
  ((algebraMap (AinfP p) (BdRPlus p)).comp (algebraMap ℤ_[p] (AinfP p)))).toAlgebra

variable {p}
def extP (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : AinfP p →+* AinfP p :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p)) (T := Submonoid.powers (p : Ainf p)) _
    (f : Ainf p →+* Ainf p) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem ainfExtension_algebraMap (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (x : Ainf p) :
    extP f (algebraMap _ _ x) = algebraMap _ _ (f x) := IsLocalization.map_eq _ _

structure Good (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : Prop where
  pd : ∀ y ∈ dividedPowerGenerators p, extP f y ∈ Acris0 p
  mu : ∀ y ∈ muSet p, f y ∈ muSet p

theorem Good.mem {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : ∀ y ∈ Acris0 p, extP f y ∈ Acris0 p := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact h.pd x hx
  | algebraMap r => rw [ainfExtension_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

def extA {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Acris p →+* Acris p :=
  padicCompletionMap₂ p ((extP f).restrict _ _ h.mem)

theorem ainfExtension_algebraMap_of_good {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) (x : Ainf p) :
    extA h (algebraMap _ _ x) = algebraMap _ _ (f x) := by
  refine (compMap_of _ _ _ _ (algebraMap (Ainf p) (Acris0 p) x)).trans ?_
  exact congrArg (algebraMap (Acris0 p) (Acris p)) (Subtype.ext (ainfExtension_algebraMap f x))

def extB {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Bcris p →ₐ[ℤ_[p]] Bcris p where
  toRingHom := IsLocalization.map (M := muMon p) (T := muMon p) _ (extA h) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨f x, ?_, (ainfExtension_algebraMap_of_good h x).symm⟩
      exact (Submonoid.closure_le (S := (Submonoid.closure (muSet p)).comap f)).2
        (fun y hy => Submonoid.subset_closure (h.mu y hy)) hx)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (Acris p) _ (algebraMap (Ainf p) _
      (algebraMap _ _ a))) = algebraMap (Acris p) _ (algebraMap (Ainf p) _ (algebraMap _ _ a))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    rw [ainfExtension_algebraMap_of_good, AlgHom.commutes]

theorem σF_injective (g : Γ p) : Function.Injective (σF g) :=
  Function.LeftInverse.injective (g := σF g⁻¹) fun x => by rw [← σF_mul, inv_mul_cancel, σF_one]

theorem good_σ (g : Γ p) : Good (σA g) where
  pd := by
    rintro y ⟨x, hx, n, hn⟩
    refine Algebra.subset_adjoin ⟨σA g x, by rw [θ_σA, hx, map_zero], n, ?_⟩
    simpa [ainfExtension_algebraMap] using congrArg (extP (σA g)) hn
  mu := by
    rintro _ ⟨e, h1, h2, rfl⟩
    refine ⟨σF g e, by rw [untilt_σF, h1, map_one], fun h => h2 (σF_injective g (by simpa using h)), ?_⟩
    simp [σA, WittVector.map_teichmuller]

theorem exists_pow_div_factorial (n : ℕ) : ∃ c : ℤ_[p], (n ! : ℤ_[p]) * c = p ^ n := by
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p
    (Fact.out : p.Prime).ne_one
  have hv : v ≤ n := by
    have h1 : v ≤ padicValNat p n ! := (padicValNat_dvd_iff_le n.factorial_ne_zero).1 ⟨m, e⟩
    exact h1.trans (padicValNat_factorial_le p n)
  obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2
    (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm))
  refine ⟨u⁻¹ * p ^ (n - v), ?_⟩
  rw [e]; push_cast
  rw [← hu, mul_assoc, Units.mul_inv_cancel_left, ← pow_add, Nat.add_sub_cancel' hv]

theorem isUnit_factorial (n : ℕ) : IsUnit (n ! : AinfP p) := by
  obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
  have h := congrArg (algebraMap ℤ_[p] (AinfP p)) hc
  have hp : IsUnit (p : AinfP p) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
  simp only [map_mul, map_natCast, map_pow] at h
  exact isUnit_of_mul_isUnit_left (h ▸ hp.pow n)

theorem φA_sub (x : Ainf p) : ∃ w, φA x = x ^ p + p * w := by
  have : φA x - x ^ p ∈ span {(p : Ainf p)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
    rfl
  obtain ⟨w, hw⟩ := mem_span_singleton'.1 this
  exact ⟨w, by linear_combination -hw⟩

theorem good_φ : Good (φA (p := p)) where
  pd := by
    rintro y ⟨x, hx, n, hn⟩
    obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
    obtain ⟨w, hw⟩ := φA_sub x
    obtain ⟨u, hu⟩ := isUnit_factorial (p := p) p
    have hγ : (u⁻¹ * algebraMap _ _ x ^ p : AinfP p) ∈ Acris0 p :=
      Algebra.subset_adjoin ⟨x, hx, p, by rw [← hu, Units.mul_inv_cancel_left]⟩
    have hp : (p ! : AinfP p) = p * (p - 1)! := by
      rw [← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero]; push_cast; rfl
    have e : extP φA y = algebraMap (Ainf p) _ (algebraMap ℤ_[p] _ c) *
        (((p - 1)! : AinfP p) * (u⁻¹ * algebraMap _ _ x ^ p) + algebraMap _ _ w) ^ n := by
      refine (isUnit_factorial (p := p) n).mul_left_cancel ?_
      have h1 := congrArg (extP φA) hn
      have h2 := congrArg (fun z => algebraMap (Ainf p) (AinfP p) (algebraMap ℤ_[p] _ z)) hc
      simp only [map_mul, map_natCast, map_pow, ainfExtension_algebraMap, hw, map_add] at h1 h2
      rw [h1, ← mul_assoc, h2, ← mul_pow, mul_add, ← mul_assoc, ← hp, ← hu,
        Units.mul_inv_cancel_left]
    rw [e]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (add_mem
      (mul_mem (natCast_mem _ _) hγ) (Subalgebra.algebraMap_mem _ _)) _)
  mu := by
    rintro _ ⟨e, h1, h2, rfl⟩
    refine ⟨e ^ p, by rw [map_pow, h1, one_pow], fun h => h2 ((frobeniusEquiv (Fl p) p).injective
      (by simpa [frobenius_def] using h)), ?_⟩
    simp [φA, WittVector.map_teichmuller, frobenius_def]

def σB (g : Γ p) : Bcris p →ₐ[ℤ_[p]] Bcris p := extB (good_σ g)
def φB : Bcris p →ₐ[ℤ_[p]] Bcris p := extB good_φ

def IsLog (e : Fl p) (y : Acris p) : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : Acris0 p,
    (N ! : AinfP p) * s = algebraMap (Ainf p) _
      (∑ n ∈ Finset.range N, (-1) ^ n * ((N ! / (n + 1) : ℕ) : Ainf p) * (tm e - 1) ^ (n + 1)) ∧
    AdicCompletion.evalₐ (span {(p : Acris0 p)}) k y = Ideal.Quotient.mk _ s
def logT (e : Fl p) : Acris p := Classical.epsilon (IsLog e)
variable (p) in
def pb : Fl p := Classical.epsilon fun x => x.untilt = p
def kummerCocycle₃ (g : Γ p) : Fl p := Classical.epsilon fun e => σF g (pb p) = e * pb p
def σS (g : Γ p) : Bst p →ₐ[ℤ_[p]] Bst p :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp (σB g))
    (Polynomial.X + Polynomial.C (algebraMap (Acris p) _ (logT (kummerCocycle₃ g)))) fun _ => Commute.all _ _
def φS : Bst p →ₐ[ℤ_[p]] Bst p :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp φB)
    ((p : Bst p) * Polynomial.X) fun _ => Commute.all _ _
def BstMonodromy : Bst p →ₗ[ℤ_[p]] Bst p := - (Polynomial.derivative).restrictScalars ℤ_[p]

theorem ker_σ (g : Γ p) : kerP p ≤ (kerP p).comap (extP (σA g)) := by
  intro x hx
  let T : AinfP p →+* _ := fontaineThetaInvertP (PadicComplexIntegers₃ p) p
  have hT : ∀ y, T (algebraMap _ _ y) = algebraMap _ _ (θ p y) := fun y =>
    IsLocalization.lift_eq (S := Localization.Away (p : Ainf p)) _ y
  have e : T.comp (extP (σA g)) =
      (IsLocalization.map (M := Submonoid.powers (p : PadicComplexIntegers₃ p)) (T := Submonoid.powers (p : PadicComplexIntegers₃ p)) _
        (σO g) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)).comp T := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p)) (RingHom.ext fun y => ?_)
    simp [ainfExtension_algebraMap, hT, θ_σA]
  change T.comp (extP (σA g)) x = 0
  rw [e, RingHom.comp_apply, show T x = 0 from hx, map_zero]

theorem ainfExtension_galois_apply_inv (g : Γ p) (x) : extP (σA g) (extP (σA g⁻¹) x) = x := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (extP (σA g)).comp (extP (σA g⁻¹))) (k := RingHom.id _) (RingHom.ext fun y => ?_)) x
  simp [ainfExtension_algebraMap, ← σA_mul, σA_one]

def σDp (g : Γ p) : BdRPlus p →+* BdRPlus p := compMap _ _ (extP (σA g)) (ker_σ g)

theorem gen_σ (g : Γ p) (a : AinfP p) (h : kerP p = span {a}) :
    kerP p = span {extP (σA g) a} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨c, hc⟩ := mem_span_singleton'.1 (h ▸ ker_σ g⁻¹ hx)
    exact mem_span_singleton'.2 ⟨extP (σA g) c, by rw [← map_mul, hc, ainfExtension_galois_apply_inv]⟩
  · exact (span_singleton_le_iff_mem _).2 (ker_σ g (h ▸ mem_span_singleton_self a))

variable (p) in
def deRhamSubmonoid : Submonoid (BdRPlus p) := Submonoid.closure (algebraMap (AinfP p) (BdRPlus p) ''
  {a | kerP p = span {a}})
instance instIsLocalizationBdRpDeRhamSubmonoidBdR : IsLocalization (deRhamSubmonoid p) (BdR p) :=
  inferInstanceAs (IsLocalization (deRhamSubmonoid p) (Localization (deRhamSubmonoid p)))

def σD (g : Γ p) : BdR p →ₐ[ℤ_[p]] BdR p where
  toRingHom := IsLocalization.map (M := deRhamSubmonoid p) (T := deRhamSubmonoid p) (BdR p) (σDp g) (by
    refine Submonoid.closure_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Submonoid.subset_closure ⟨_, gen_σ g a ha, (compMap_of _ _ _ (ker_σ g) a).symm⟩)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (BdRPlus p) _ (algebraMap (AinfP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))) = algebraMap (BdRPlus p) _ (algebraMap (AinfP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    refine (compMap_of _ _ _ (ker_σ g) _).trans ?_
    rw [ainfExtension_algebraMap, AlgHom.commutes]
    rfl

end
end PadicHodge

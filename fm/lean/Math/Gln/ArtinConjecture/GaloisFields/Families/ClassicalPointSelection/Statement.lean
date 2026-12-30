import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F12_one
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

def P_et : Prop := ∀ [CanP], Up → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Q : Ideal 𝓕.TT) [Q.IsPrime] (χ : Arith D) (x : 𝓕.TT →+* Ql B.p)
  (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), 𝓕.Appr χ x Fs → Q ≤ RingHom.ker x → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra D c) Q

def FiniteOrderPointIsAnchor : Prop := ∀ [CanP], Up → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (χ : Arith D) (x : 𝓕.TT →+* Ql B.p), IsOfFinOrder χ.μ → χ.δ = 1 →
  EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) → NonAbS D.N (fun w => (𝓕.FamilyHeckePolynomial fun _ => w).map x) →
  ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, Anchor χ φ ∧ 𝓕.Appr χ x (fun _ => φ)

def P_cont : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (χ : Arith D) (x : 𝓕.TT →+* Ql B.p), IsOfFinOrder χ.μ → χ.δ = 1 →
  EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) → ∀ (M : Ideal 𝓕.TT), M.IsMaximal → ∀ (s : ℕ → 𝓕.TT) (e : 𝓕.TT),
  (∀ k : ℕ, ∀ᶠ m in NatHyperfilter₂, s m - e ∈ M ^ k) → Tendsto (fun m => x (s m)) NatHyperfilter₂ (𝓝 (x e))

def P_lim : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ExistsEisensteinPolynomial → L8b → CyclicGeneratorAction →
  ForallCyclicExtensionSetting fun B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 => Y.Spl →
    ∃ (w : ℕ → RamanujanSelberg.Pl D'.K) (e : 𝓕'.TT), NullSeq w ∧ e ∉ a.PP.comap t0 ∧
      ∀ M : Ideal 𝓕'.TT, M.IsMaximal → ∀ k : ℕ, ∀ᶠ m in NatHyperfilter₂, Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w m) - e ∈ M ^ k

def NonvanishingAtFiniteOrderPoint : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → CyclicGeneratorAction →
  ForallCyclicExtensionSetting fun B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 => Y.Spl → ∀ (Q : Ideal 𝓕'.TT) [Q.IsPrime], Y.IsBaseChangedComponent 𝓕' Q →
    Q ≤ a.PP.comap t0 → ∀ e : 𝓕'.TT, e ∉ a.PP.comap t0 →
    ∃ (χ : Arith D') (x : 𝓕'.TT →+* Ql B.p), IsOfFinOrder χ.μ ∧ χ.δ = 1 ∧
      EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)) ∧ Q ≤ RingHom.ker x ∧ x e ≠ 0
def N_join : Prop := P_cont → P_lim → NonvanishingAtFiniteOrderPoint → N_F12_1a
end ArtinGalois.Fam.F12_one

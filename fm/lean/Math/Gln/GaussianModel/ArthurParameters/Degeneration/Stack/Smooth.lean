import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace ArthurParameters.Cut
open Function
variable {k A B B' σ : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing B'] {q : Ideal A} [q.IsPrime] {p : Ideal B} [p.IsPrime]

variable (q) in
structure SmoothAt (φ : B →+* A) : Prop where
  smooth : ((algebraMap A (Localization.AtPrime q)).comp φ).FormallySmooth
  flat : ((algebraMap A (Localization.AtPrime q)).comp φ).Flat

namespace SmoothAt
variable {φ : B →+* A}

theorem of_poly (v : σ → A) (surj : ∀ a, ∃ e p : MvPolynomial σ B, e.eval₂ φ v ∉ q ∧ e.eval₂ φ v * a = p.eval₂ φ v)
    (inj : ∀ p : MvPolynomial σ B, p.eval₂ φ v = 0 → p = 0) : SmoothAt q φ := by
  let ψ := MvPolynomial.eval₂Hom φ v
  let L := Localization.AtPrime q
  let _ := ((algebraMap A L).comp ψ).toAlgebra
  have alg a : algebraMap (MvPolynomial σ B) L a = algebraMap A L (a.eval₂ φ v) := rfl
  have : IsLocalization (q.comap ψ).primeCompl L := (isLocalization_iff ..).2 ⟨fun a => IsLocalization.map_units L (⟨ψ a, a.2⟩ : q.primeCompl),
    fun z => by
      obtain ⟨⟨a, b, n⟩, h⟩ := IsLocalization.surj q.primeCompl z
      obtain ⟨e, a', ne, ha⟩ := surj a
      obtain ⟨e', b', ne', hb⟩ := surj b
      refine ⟨⟨a' * e', b' * e, Ideal.IsPrime.mul_notMem inferInstance (show b'.eval₂ φ v ∉ q from hb ▸ ‹q.IsPrime›.mul_notMem ne' n) ne⟩, ?_⟩
      simp only [map_mul, alg, MvPolynomial.eval₂_mul, ← ha, ← hb, ← h]; ring,
    fun {a b} h => by
      obtain ⟨⟨c, n⟩, h⟩ := IsLocalization.exists_of_eq (M := q.primeCompl) (S := L) (x := a.eval₂ φ v) (y := b.eval₂ φ v) h
      obtain ⟨e, c', ne, hc⟩ := surj c
      refine ⟨⟨c', show c'.eval₂ φ v ∉ q from hc ▸ ‹q.IsPrime›.mul_notMem ne n⟩, sub_eq_zero.1 (inj _ ?_)⟩
      simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, ← hc, mul_assoc, h, sub_self]⟩
  have e : (algebraMap A L).comp φ = (algebraMap (MvPolynomial σ B) L).comp (algebraMap B _) := RingHom.ext fun a => by simp [alg]
  exact ⟨e ▸ (RingHom.formallySmooth_algebraMap.2 inferInstance).comp (RingHom.formallySmooth_algebraMap.2 (.of_isLocalization (q.comap ψ).primeCompl)),
    e ▸ (RingHom.flat_algebraMap_iff.2 inferInstance).comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat L (q.comap ψ).primeCompl))⟩

theorem of_quot {I : Ideal B} {J : Ideal A} (le : I ≤ J.comap φ) {q : Ideal (A ⧸ J)} [q.IsPrime] (v : σ → A)
    (surj : ∀ a, ∃ e p : MvPolynomial σ B, Ideal.Quotient.mk J (e.eval₂ φ v) ∉ q ∧ e.eval₂ φ v * a - p.eval₂ φ v ∈ J)
    (inj : ∀ p : MvPolynomial σ B, p.eval₂ φ v ∈ J → ∀ α, p.coeff α ∈ I) : SmoothAt q (Ideal.quotientMap J φ le) := by
  have e (p : MvPolynomial σ B) : (p.map (Ideal.Quotient.mk I)).eval₂ (Ideal.quotientMap J φ le) (Ideal.Quotient.mk J ∘ v) =
      Ideal.Quotient.mk J (p.eval₂ φ v) := by rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]; rfl
  refine of_poly (Ideal.Quotient.mk J ∘ v) (Ideal.Quotient.mk_surjective.forall.2 fun a => ?_)
    ((MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).forall.2 fun p z => MvPolynomial.ext _ _ fun α => ?_)
  · obtain ⟨b, p, n, h⟩ := surj a
    exact ⟨b.map (Ideal.Quotient.mk I), p.map (Ideal.Quotient.mk I), e b ▸ n, by rwa [e, e, ← map_mul, Ideal.Quotient.eq]⟩
  rw [MvPolynomial.coeff_map]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (inj p (Ideal.Quotient.eq_zero_iff_mem.1 (e p ▸ z)) α)

theorem comp {ψ : B' →+* B} (h : SmoothAt q φ) (h' : SmoothAt p ψ) (e : p = q.comap φ) : SmoothAt q (φ.comp ψ) := by
  let L := Localization.AtPrime q
  let K := Localization.AtPrime p
  let _ := ((algebraMap A L).comp φ).toAlgebra
  let _ : Algebra K L := (Localization.localRingHom p q φ e).toAlgebra
  have : IsScalarTower B K L := .of_algebraMap_eq fun a => (Localization.localRingHom_to_map p q φ e a).symm
  have : Algebra.FormallySmooth B L := h.smooth
  have z : (algebraMap A L).comp (φ.comp ψ) = (algebraMap K L).comp ((algebraMap B K).comp ψ) :=
    RingHom.ext fun a => IsScalarTower.algebraMap_apply B K L (ψ a)
  exact ⟨z ▸ h'.smooth.comp (RingHom.formallySmooth_algebraMap.2 (.localization_base p.primeCompl)),
    z ▸ h'.flat.comp (RingHom.flat_algebraMap_iff.2 ((Module.flat_iff_of_isLocalization K p.primeCompl L).2 h.flat))⟩

theorem isSmoothAt {k : Type} [Field k] [Algebra k A] [Algebra k B] (h : SmoothAt q φ) (lin : ∀ c, φ (algebraMap k B c) = algebraMap k A c)
    (h' : Algebra.IsSmoothAt k p) (e : p = q.comap φ) : Algebra.IsSmoothAt k q := by
  have a : SmoothAt p (algebraMap k B) := by
    constructor <;> rw [← IsScalarTower.algebraMap_eq]
    exacts [RingHom.formallySmooth_algebraMap.2 h', RingHom.flat_algebraMap_iff.2 inferInstance]
  have := (h.comp a e).smooth
  rwa [show φ.comp _ = algebraMap k A from RingHom.ext lin, ← IsScalarTower.algebraMap_eq, RingHom.formallySmooth_algebraMap] at this

end SmoothAt
end ArthurParameters.Cut

import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeComplexParameter
set_option autoImplicit false
open NumberField NumberField.InfinitePlace.Completion Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)

theorem cc_for (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∀ z, φ (c z) = star (φ z) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  have h : ∀ z, φ (AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) Qb z) = star (φ z) :=
    fun z => AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z
  exact ⟨_, ⟨φ, h⟩, h⟩

theorem ext_emb (K : Fld) (τ : K →+* ℂ) : ∃ t : Qb →+* ℂ, t.comp (algebraMap K Qb) = τ := by
  let _ : Algebra K ℂ := τ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift (R := K) (S := Qb) (M := ℂ)).toRingHom,
    RingHom.ext fun x => (IsAlgClosed.lift (R := K) (S := Qb) (M := ℂ)).commutes x⟩

theorem E_cont {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsComplex) :
    Continuous (ringEquivComplexOfIsComplex hw) := by
  have : ⇑(ringEquivComplexOfIsComplex hw) = extensionEmbedding w := funext fun _ => rfl
  rw [this]
  exact (isometry_extensionEmbedding w).continuous

theorem transport {K : Type} [Field K] [NumberField K] {φ : RamanujanSelberg.G K 1 → ℂ} {τ : K →+* ℂ} {v : InfinitePlace K}
    (hv : InfinitePlace.mk τ = v) {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) :
    ∀ e : v.Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K v.Completion x) = τ x) →
      RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding v e) φ l := by
  subst hv
  exact h.2

theorem infAt_of {K : Type} [Field K] [NumberField K] {φ : RamanujanSelberg.G K 1 → ℂ} {w : InfinitePlace K}
    (hw : w.IsComplex) {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter w.embedding φ l) :
    RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) φ l := by
  exact transport (InfinitePlace.mk_embedding w) h _ (E_cont hw) (fun x => by simp)

theorem infAt_conj {K : Type} [Field K] [NumberField K] {φ : RamanujanSelberg.G K 1 → ℂ} {w : InfinitePlace K}
    (hw : w.IsComplex) {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) φ l) :
    RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w ((ringEquivComplexOfIsComplex hw).trans starRingAut)) φ l := by
  refine transport ((InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w)) h _ ?_
    (fun x => by simp)
  show Continuous fun x => starRingAut (ringEquivComplexOfIsComplex hw x)
  exact Complex.continuous_conj.comp (E_cont hw)

section
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] [IsCMField K]

abbrev tau (σ : Qb →+* Ql p) : K →+* ℂ := (ι.toRingHom.comp σ).comp (algebraMap K Qb)

theorem tau_conj (σ : Qb →+* Ql p) {c : AbsGaloisRat} (hc : ∀ z, ι.toRingHom.comp σ (c z) = star (ι.toRingHom.comp σ z)) :
    tau (K := K) ι (σ.comp (c : Qb →+* Qb)) = ComplexEmbedding.conjugate (tau ι σ) := by
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact hc _

theorem infinitePlace_isComplex (w : InfinitePlace K) : w.IsComplex := IsTotallyComplex.isComplex w

variable {φ : RamanujanSelberg.G K 1 → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* ℂ} (k : (Qb →+* Ql p) → ℤ)
  (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g)) (hc1 : ∀ z, ‖c z‖ = 1) (h1 : φ 1 ≠ 0)
  (hk : ∀ (σ : Qb →+* Ql p) (c : AbsGaloisRat), RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, ι (σ (c z)) = star (ι (σ z))) →
    k σ + k (σ.comp (c : Qb →+* Qb)) = 0)
include hφc hc1 h1 hk

theorem complexParameter_at_place (hS : ArtinGalois.Aut.Sph φ) (hcu : RamanujanSelberg.IsCuspForm φ)
    (hInf : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter (tau (K := K) ι σ) φ {(k σ : ℂ)}) (σ : Qb →+* Ql p) (w : InfinitePlace K)
    (hw : w.IsComplex) (he : tau ι σ = w.embedding) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ {(2 * k σ, 0)} := by
  obtain ⟨c', hcc, hc'⟩ := cc_for (ι.toRingHom.comp σ)
  have hks := hk σ c' hcc hc'
  have hl := infAt_of hw (he ▸ hInf σ)
  have hl' := infAt_conj hw (by rw [← he, ← tau_conj ι σ hc']; exact hInf _)
  obtain ⟨-, hA, hB⟩ := place_exps c w _ hφc hc1 h1 hl hl'
  have e0 : (k σ : ℂ) + (k (σ.comp (c' : Qb →+* Qb)) : ℂ) = 0 := by exact_mod_cast hks
  refine complexParameter_of_character hφc hS hcu _ (k σ) (fun t => ?_) (fun t => ?_)
  · rw [hA t, e0]; simp
  · rw [hB t]; congr 1; linear_combination (-Complex.I * t) * e0

theorem e_zero (e : ℤ) (hInf : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter (tau (K := K) ι σ) φ {-(e : ℂ) / 2 + k σ}) : e = 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hw := infinitePlace_isComplex w
  obtain ⟨t, ht⟩ := ext_emb K w.embedding
  have he : tau (K := K) ι (ι.symm.toRingHom.comp t) = w.embedding := by
    rw [← ht]; ext x; simp
  obtain ⟨c', hcc, hc'⟩ := cc_for (ι.toRingHom.comp (ι.symm.toRingHom.comp t))
  have hks := hk _ c' hcc hc'
  have hl := infAt_of hw (he ▸ hInf _)
  have hl' := infAt_conj hw (by rw [← he, ← tau_conj ι _ hc']; exact hInf _)
  obtain ⟨hre, -, -⟩ := place_exps c w _ hφc hc1 h1 hl hl'
  have e0 : (k (ι.symm.toRingHom.comp t) : ℂ) + (k ((ι.symm.toRingHom.comp t).comp (c' : Qb →+* Qb)) : ℂ) = 0 := by
    exact_mod_cast hks
  have : -(e : ℂ) / 2 + k (ι.symm.toRingHom.comp t) + (-(e : ℂ) / 2 + k ((ι.symm.toRingHom.comp t).comp (c' : Qb →+* Qb)))
      = -(e : ℂ) := by linear_combination e0
  rw [this] at hre
  simpa using hre
end

end ArtinGaloisProofs.F8B_hecke

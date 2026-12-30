import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DatumAlongCoefficientMap
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem exists_over {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) (hA : Coef p A) {A' : Type} [CommRing A']
    [Algebra ℤ_[p] A'] (hA' : Coef p A') (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} (e : x.comp o = o') :
    ∃ δ' : Dat lam o', Over x δ δ' := by
  subst e
  exact ⟨δ.map PadicHodge.nat hA hA' x, rfl, rfl, rfl⟩

theorem galOnK_over (𝒦 : PadicCoeffField p) (ϖ : OE E) {o : OE E →ₐ[ℤ_[p]] A} {δ : Dat lam o} {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) A} (h : GalOnK 𝒦 ϖ δ H ρ) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} (eo : x.comp o = o') {δ' : Dat lam o'} (e : Over x δ δ') :
    GalOnK 𝒦 ϖ δ' H fun g => Matrix.GeneralLinearGroup.map x.toRingHom (ρ g) := by
  subst eo
  have k : ∀ g (s : A) i j, s ∣ ((ρ g).val - 1) i j →
      x s ∣ ((Matrix.GeneralLinearGroup.map x.toRingHom (ρ g)).val - 1) i j := fun g s i j hs => by
    convert map_dvd x hs using 1
    by_cases e : i = j <;> simp [e]
  refine ⟨h.op, h.le, fun a ha b hb => by rw [h.hom a ha b hb, map_mul], fun g hg i j => k g _ i j (h.one g hg i j),
    fun m => (h.cont m).imp fun U hU => ⟨hU.1, fun g a b i j => by simpa using k g _ i j (hU.2 g a b i j)⟩,
    fun g hg => ?_, fun g hg => ?_⟩
  · rw [e.1]
    conv_rhs => rw [← h.inv g hg, Matrix.map_mul]
    congr 1
    · ext i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
    · ext i j; exact (coeffMap_galois_comm x g _).symm
  · rw [e.2.2]
    conv_rhs => rw [← h.fixγ g hg]
    ext i j; exact (xD_gD_comm x g _).symm

end ArtinAllFieldsProofs.DatumAlongCoefficientMap

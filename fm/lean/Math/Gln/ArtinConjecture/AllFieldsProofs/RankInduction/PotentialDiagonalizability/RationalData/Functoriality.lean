import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ratMap (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) {lam : Sg E → Fin n → ℕ}
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) :
    (∀ H H' : Subgroup (Γ p), Rational B.𝒦 B.M ϖ δ H → IsFiniteSubextensionGroup B.M H' → H' ≤ H → Rational B.𝒦 B.M ϖ δ H') ∧
    (∀ (H H' : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A), GalOnK B.𝒦 ϖ δ H ρ → IsOpen (H' : Set (Γ p)) → H' ≤ H →
      GalOnK B.𝒦 ϖ δ H' ρ) ∧
    ∀ {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} (δ' : Dat lam o'),
      x.comp o = o' → Over x δ δ' →
      (∀ H, Rational B.𝒦 B.M ϖ δ H → Rational B.𝒦 B.M ϖ δ' H) ∧
      ∀ (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A), GalOnK B.𝒦 ϖ δ H ρ →
        GalOnK B.𝒦 ϖ δ' H fun g => Matrix.GeneralLinearGroup.map x.toRingHom (ρ g) := by
  refine ⟨fun H H' h hM hle => ⟨hM.2, hle.trans h.le, h.fixA0, fun g hg => h.fixγ g (hle hg),
      fun g hg => h.res g (hle hg)⟩,
    fun H H' ρ h ho hle => ⟨ho, hle.trans h.le, fun a ha b hb => h.hom a (hle ha) b (hle hb),
      fun g hg => h.one g (hle hg), fun k => (h.cont k).imp fun _ hU => ⟨hU.1, fun g a b => hU.2 g a (hle b)⟩,
      fun g hg => h.inv g (hle hg), fun g hg => h.fixγ g (hle hg)⟩, ?_⟩
  intro A' _ _ x o' δ' hxo e
  have hϖ : x (o ϖ) = o' ϖ := by rw [← hxo]; rfl
  have k : ∀ (r : GL (Fin n) A) (s : A) i j, s ∣ (r.val - 1) i j →
      x s ∣ ((Matrix.GeneralLinearGroup.map x.toRingHom r).val - 1) i j := fun r s i j hs => by
    convert map_dvd x hs using 1
    by_cases e : i = j <;> simp [e]
  have hP : ∀ (r : GL (Fin n) A) (g : Γ p), r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P →
      (Matrix.GeneralLinearGroup.map x.toRingHom r).val.map ((rB p A').comp (aR p A')) *
        δ'.P.map (mσ A' g).B = δ'.P := by
    intro r g hr
    rw [e.1]
    conv_rhs => rw [← hr, Matrix.map_mul]
    congr 1
    · ext i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
    · ext i j; exact (coeffMap_galois_comm x g _).symm
  have hγ : ∀ g, δ.γ.val.map (gD A g) = δ.γ.val → δ'.γ.val.map (gD A' g) = δ'.γ.val := by
    intro g hg
    rw [e.2.2]
    conv_rhs => rw [← hg]
    ext i j; exact (xD_gD_comm x g _).symm
  refine ⟨fun H h => ⟨h.geM, h.le, fun g hg => ?_, fun g hg => hγ g (h.fixγ g hg), fun g hg => ?_⟩,
    fun H ρ h => ⟨h.op, h.le, fun a ha b hb => by rw [h.hom a ha b hb, map_mul],
      fun g hg i j => hϖ ▸ k _ _ i j (h.one g hg i j),
      fun m => (h.cont m).imp fun U hU => ⟨hU.1, fun g a b i j => by simpa using k _ _ i j (hU.2 g a b i j)⟩,
      fun g hg => hP _ g (h.inv g hg), fun g hg => hγ g (h.fixγ g hg)⟩⟩
  · rw [e.2.1]
    conv_rhs => rw [← h.fixA0 g hg]
    ext i j; exact (coeffMap_galois_comm x g _).symm
  · obtain ⟨r, hr1, hr2⟩ := h.res g hg
    exact ⟨Matrix.GeneralLinearGroup.map x.toRingHom r, fun i j => hϖ ▸ k r _ i j (hr1 i j), hP r g hr2⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability

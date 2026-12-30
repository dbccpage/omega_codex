import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.DeRhamRealisation
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumFamilies.Specialisation
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem famStep (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (S : PadicHodge.Dom E A) (δ : Dat (liftLam lam) S.o) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A)
    (hG : GalOnK B.𝒦 ϖ δ H ρ) (hO : IsFiniteSubextensionGroup B.M H) (x y : S.X) :
    FamStepM B.M (toL fun g => Matrix.GeneralLinearGroup.map (S.pt x).toRingHom (ρ g))
      (toL fun g => Matrix.GeneralLinearGroup.map (S.pt y).toRingHom (ρ g)) := by
  classical
  set r : S.X → LRep p n := fun z => toL fun g => Matrix.GeneralLinearGroup.map (S.pt z).toRingHom (ρ g) with hr
  have fibre : ∀ z : S.X, Crys H (r z) ∧ DeR H (r z) ∧ ∀ (γ : Γ p) (τ : SgK B.𝒦 E),
      (∀ b : B.𝒦, γ (b : Qp p) = (τ b : Qp p)) →
        HasHT H (r z) γ (Finset.univ.val.map fun l => ((lam τ l : ℕ) : ℤ)) := fun z => by
    have := S.fin z
    obtain ⟨δz, hz⟩ := ArtinAllFieldsProofs.DatumAlongCoefficientMap.exists_over δ S.coef (PadicHodge.nat.fin _ (S.fin z)).1 (S.pt z) (S.pt_o z)
    exact hasHodgeTate_of_realisation B ϖ hE (S.le z) lam δz H _ (ArtinAllFieldsProofs.DatumAlongCoefficientMap.galOnK_over B.𝒦 ϖ hG (S.pt z) (S.pt_o z) hz)
  have hτ : ∀ γ : Γ p, ∃ τ : SgK B.𝒦 E, ∀ b : B.𝒦, γ (b : Qp p) = (τ b : Qp p) := fun γ =>
    ⟨(γ.toAlgHom.comp B.𝒦.val).codRestrict E.toSubalgebra (fun b => hE.split _ b), fun _ => rfl⟩
  have kk : ∀ (g : Γ p) (s : A) (z : S.X) (i j : Fin n), s ∣ ((ρ g).val - 1) i j →
      ‖((r z g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j‖ ≤ ‖((S.pt z s : OE (S.fld z)) : Qp p)‖ := by
    intro g s z i j h
    obtain ⟨c, hc⟩ := map_dvd (S.pt z) h
    have e : ((r z g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j =
        ((S.pt z (((ρ g).val - 1) i j) : OE (S.fld z)) : Qp p) := by
      by_cases e : i = j <;> simp [hr, e, toL]
    rw [e, hc]
    push_cast
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) c.2.2
  have hϖ : ∀ z : S.X, ((S.pt z (S.o ϖ) : OE (S.fld z)) : Qp p) = (ϖ : Qp p) := fun z => by
    rw [show S.pt z (S.o ϖ) = inc (S.le z) ϖ from congrArg (fun f => f ϖ) (S.pt_o z)]
    rfl
  have hp : ‖(p : Qp p)‖ < 1 := by
    have := norm_p_lt (p := p)
    rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
  refine ⟨H, S.X, S.𝒜, r, fun γ => Finset.univ.val.map fun l => ((lam (hτ γ).choose l : ℕ) : ℤ), x, y, hO,
    S.dom, S.closed, fun g _ i j => S.mem _, ⟨‖(ϖ : Qp p)‖, hE.unif.2.2.1, fun z g hg i j => ?_⟩,
    fun ε hε => ?_, fun z => ⟨(fibre z).1, (fibre z).2.1, fun γ => (fibre z).2.2 γ _ (hτ γ).choose_spec⟩,
    rfl, rfl⟩
  · have := kk g _ z i j (hG.one g hg i j)
    rwa [hϖ z] at this
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hp
    obtain ⟨U, h1, h2⟩ := hG.cont m
    refine ⟨U, h1, fun g a b z i j => (kk g _ z i j (h2 g a b i j)).trans ?_⟩
    simpa [norm_pow] using hm.le
end ArtinAllFieldsProofs.PotentialDiagonalisability

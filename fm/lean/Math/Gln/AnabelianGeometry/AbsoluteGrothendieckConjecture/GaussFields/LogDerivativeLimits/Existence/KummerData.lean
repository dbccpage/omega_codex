import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem exists_isCompatibleRootsOfUnity {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    [IsAlgClosed CC] : ∃ ε : ℕ → CC, isCompatibleRootsOfUnity p ε := by
  have hdeg : (Polynomial.cyclotomic p CC).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos p CC hp.out.pos).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p CC) hdeg
  have : NeZero (p : CC) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  have hprim : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).1 hζ
  choose g hg using fun b : CC => IsAlgClosed.exists_pow_nat_eq b hp.out.pos
  let e : ℕ → CC := fun m => Nat.rec ζ (fun _ b => g b) m
  refine ⟨fun n => Nat.casesOn n 1 (fun m => e m), rfl, hprim.ne_one hp.out.one_lt, ?_⟩
  intro n
  rcases n with _ | m
  · exact hprim.pow_eq_one
  · exact hg (e m)

theorem gaussVariable_ne_zero {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) (i : Fin S.g) : S.y i ≠ 0 := by
  classical
  intro h0
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X, h0, norm_zero] at h
  unfold mvPolynomialGaussNorm at h
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at h
  simp at h

theorem kummerDataExists_thm : kummerDataExists := by
  intro p _ CC _ _ _ _ _ S
  obtain ⟨ε, hε⟩ := exists_isCompatibleRootsOfUnity (p := p) (CC := CC)
  have hK : ∀ ε : ℕ → CC, isCompatibleRootsOfUnity p ε → ∀ a ∈ S.FF, a ≠ 0 → ∀ r : ℕ → CC,
      isCompatiblePowRoots p a r → ∃ κ : isometricAutFixing S.FF → ℤ_[p], isKummerMap S.FF ε r κ :=
    fun ε hε a ha ha0 r hr => exists_isKummerMap_of_isCompatiblePowRoots S hε ha ha0 hr
  refine ⟨⟨ε, hε⟩, fun a => exists_isCompatiblePowRoots a, hK, ?_⟩
  have hyFF : ∀ i, S.y i ∈ S.FF := fun i =>
    coe_FF0_subset_FF S (gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  choose r hr using fun i : Fin S.g => exists_isCompatiblePowRoots (p := p) (S.y i)
  choose κ hκ using fun i : Fin S.g => hK ε hε (S.y i) (hyFF i) (gaussVariable_ne_zero S i) (r i) (hr i)
  exact ⟨ε, r, κ, hε, fun i => ⟨hr i, hκ i⟩⟩

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end

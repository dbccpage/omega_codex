import Gln.AnabelianGeometry.CoveringTowers.Profinite.Frattini
import Gln.AnabelianGeometry.CoveringTowers.Surface.Approximation
import Gln.AnabelianGeometry.CoveringTowers.Surface.Quadratic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

variable {p g : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

namespace Surface

theorem exists_eq_sum_wedge (M : ι → ι → ℤ_[p]) (hM : ∀ a b, M a b = -M b a) (s : Finset ι)
    (hs : s.card = 2 * g) (hzero : ∀ a ∉ s, ∀ b, M a b = 0) :
    ∃ x y : Fin g → ι → ℤ_[p], ∀ a b, M a b = ∑ k, (x k a * y k b - y k a * x k b) := by
  induction g generalizing M s with
  | zero => exact ⟨0, 0, fun a b => hzero a (by simp [Finset.card_eq_zero.1 hs]) b⟩
  | succ g ih =>
    have hdiag (a : ι) : M a a = 0 := CharZero.eq_neg_self_iff.1 (hM a a)
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hcard := Finset.card_erase_of_mem hi
    obtain ⟨j, hj, hmin⟩ := (s.erase i).exists_min_image
      (fun a => IsDiscreteValuationRing.addVal ℤ_[p] (M a i)) (Finset.card_pos.1 (by omega))
    have hquot (a : ι) : ∃ u, M a i = M j i * u ∧ (a = j → u = 1) ∧ (a ∉ s.erase i → u = 0) := by
      by_cases haj : a = j
      · exact ⟨1, by rw [haj, mul_one], fun _ => rfl, fun h => absurd (haj ▸ hj) h⟩
      by_cases ha : a ∈ s.erase i
      · exact (IsDiscreteValuationRing.addVal_le_iff_dvd.1 (hmin a ha)).elim fun u hu =>
          ⟨u, hu, fun h => absurd h haj, absurd ha⟩
      refine ⟨0, ?_, fun h => absurd h haj, fun _ => rfl⟩
      rcases eq_or_ne a i with rfl | hai
      · rw [hdiag, mul_zero]
      · rw [hzero a (by simpa [hai] using ha), mul_zero]
    choose u hu hone hout using hquot
    obtain ⟨x, y, h⟩ := ih (fun a b => M a b - (M a j * u b - u a * M b j))
      (fun a b => by rw [hM a b]; ring) ((s.erase i).erase j)
      (by rw [Finset.card_erase_of_mem hj]; omega) fun a ha b => by
        rcases eq_or_ne a j with rfl | haj
        · rw [hone a rfl, hdiag, hM a b]; ring
        rw [hout a fun h => ha (Finset.mem_erase.2 ⟨haj, h⟩)]
        rcases eq_or_ne a i with rfl | hai
        · rw [hM a b, hM a j, hu b]; ring
        · simp [hzero a (by simpa [hai, haj] using ha)]
    refine ⟨Fin.cons (M · j) x, Fin.cons u y, fun a b => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← h, add_sub_cancel]

variable [Fintype ι]

theorem exists_eq_neg_mul_J_mul_transpose (hι : Fintype.card ι = 2 * g) {M : Matrix ι ι ℤ_[p]}
    (hM : Mᵀ = -M) : ∃ A : Matrix ι (Fin g ⊕ Fin g) ℤ_[p], M = -(A * J (Fin g) ℤ_[p] * Aᵀ) := by
  obtain ⟨x, y, h⟩ := exists_eq_sum_wedge M (fun a b => congrFun₂ hM b a) .univ hι (by simp)
  refine ⟨.of fun a k => Sum.elim x y k a, Matrix.ext fun a b => ?_⟩
  simp [h, mul_apply, J, one_apply, sub_eq_add_neg, Finset.sum_add_distrib]

theorem lift_surjective_of_exponents {κ : Type} [Fintype κ] [DecidableEq κ] {y : κ → FreeProP p ι}
    {A : Matrix ι κ ℤ_[p]} (hA : Function.Surjective A.mulVec)
    (hy : exponentMatrix (FreeProP.lift p y) = A) : Function.Surjective (FreeProP.lift p y) := by
  refine IsProP.surjective_of_surjective_mod_proPFrattini p _ fun x => ?_
  obtain ⟨v, hv⟩ := hA (exponents x)
  obtain ⟨u, hu⟩ := FreeProP.abelianize_surjective p κ (.ofAdd v)
  refine ⟨u, derived_one_le_proPFrattini _ ((FreeProP.ker_abelianize p ι).le ?_)⟩
  have : exponents (FreeProP.lift p y u) = exponents x := by
    rw [exponents_apply, hy, ← hv, exponents, hu, toAdd_ofAdd]
  exact (MonoidHom.eq_iff _).1 this.symm

theorem exists_surjective_relator {w : FreeProP p ι} (hw : exponents w = 0)
    {A : Matrix ι (Fin g ⊕ Fin g) ℤ_[p]} (hA : Function.Surjective A.mulVec)
    (hq : quadraticPart w = -(A * J (Fin g) ℤ_[p] * Aᵀ)) :
    ∃ φ : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p ι, Function.Surjective φ ∧ φ (relator p g) = w ∧
      exponentMatrix φ = A := by
  choose y hy using fun j => FreeProP.abelianize_surjective p ι (.ofAdd (A · j))
  have hyA : exponentMatrix (FreeProP.lift p y) = A := by ext; simp [exponentMatrix, exponents, hy]
  have hrel (y : Fin g ⊕ Fin g → FreeProP p ι) : FreeProP.lift p y (relator p g) = surfaceRelator y := by
    simp [map_surfaceRelator]
  have hgen : TopologicallyGenerates (Set.range y) := by
    simpa using (FreeProP.topologicallyGenerates p _).range_comp _ (lift_surjective_of_exponents hA hyA)
  have hlin : exponents ((surfaceRelator y)⁻¹ * w) = 0 := by
    rw [← hw, exponents, map_mul, map_inv, map_surfaceRelator, surfaceRelator_eq_one, inv_one, one_mul]
  have hsame : quadraticPart (surfaceRelator y) = quadraticPart w := by
    rw [← hrel, quadraticPart_apply _ (exponents_relator g), hyA, quadraticPart_relator, hq,
      Matrix.mul_neg, Matrix.neg_mul]
  have hquad := isQuadraticPart.map_mul (surfaceRelator y) ((surfaceRelator y)⁻¹ * w)
  rw [mul_inv_cancel_left, hsame, hlin, vecMulVec_zero, add_zero, left_eq_add] at hquad
  obtain ⟨t, ht, h⟩ := exists_surfaceRelator_mul_eq p hgen (mem_of_quadraticPart_eq_zero hlin hquad)
  have hone (j) : FreeProP.abelianize p ι (t j) = 1 := (FreeProP.ker_abelianize p ι).ge (ht j)
  have htA : exponentMatrix (FreeProP.lift p (y * t)) = A := by
    ext; simp [exponentMatrix, exponents, hy, hone]
  exact ⟨_, lift_surjective_of_exponents hA htA, (hrel _).trans h, htA⟩

end Surface

variable [Fintype ι]

theorem exists_equiv_relator_of_matrix {w : FreeProP p (Fin g ⊕ Fin g)} (hw : exponents w = 0)
    {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]} (hA : IsUnit A)
    (hq : quadraticPart w = -(A * J (Fin g) ℤ_[p] * Aᵀ)) :
    ∃ φ : FreeProP p (Fin g ⊕ Fin g) ≃ₜ* FreeProP p (Fin g ⊕ Fin g), φ (relator p g) = w ∧
      ∀ u, exponents (φ u) = A *ᵥ exponents u := by
  obtain ⟨φ, hφ, h, rfl⟩ := Surface.exists_surjective_relator hw (mulVec_surjective_iff_isUnit.2 hA) hq
  exact ⟨Profinite.equivOfBijective φ ⟨IsTopologicallyFG.injective_of_surjective φ hφ, hφ⟩, h,
    exponents_apply φ⟩

theorem exists_equiv_relator (hι : Fintype.card ι = 2 * g) {w : FreeProP p ι} (hw : exponents w = 0)
    (hq : IsUnit (quadraticPart w)) :
    ∃ φ : FreeProP p (Fin g ⊕ Fin g) ≃ₜ* FreeProP p ι, φ (relator p g) = w := by
  obtain ⟨A, hA⟩ := Surface.exists_eq_neg_mul_J_mul_transpose hι (quadraticPart_alternating hw).1
  have hsurj : Function.Surjective A.mulVec := (mulVec_surjective_iff_isUnit.2 hq).forall.2 fun v =>
    ⟨-(J (Fin g) ℤ_[p] * Aᵀ) *ᵥ v, by rw [hA, mulVec_mulVec, Matrix.mul_neg, Matrix.mul_assoc]⟩
  obtain ⟨φ, hφ, h, -⟩ := Surface.exists_surjective_relator hw hsurj hA
  have e : ι ≃ Fin g ⊕ Fin g := Fintype.equivOfCardEq (by simp [hι, two_mul])
  have hback := FreeProP.lift_surjective p
    ((FreeProP.topologicallyGenerates p _).mono (e.surjective.range_comp _).ge)
  exact ⟨Profinite.equivOfBijective φ
    ⟨IsTopologicallyFG.injective_of_surjective_of_surjective φ hφ _ hback, hφ⟩, h⟩

theorem exists_presentation_of_isUnit (hι : Fintype.card ι = 2 * g) {w : FreeProP p ι}
    (hw : exponents w = 0) (hq : IsUnit (quadraticPart w)) :
    ∃ θ : FreeProP p ι →ₜ* SurfaceGroup p g, Function.Surjective θ ∧
      θ.toMonoidHom.ker = consequences w := by
  obtain ⟨φ, rfl⟩ := exists_equiv_relator hι hw hq
  refine ⟨(SurfaceGroup.presentation p g).comp φ.symm,
    (SurfaceGroup.presentation_surjective p g).comp φ.symm.surjective, le_antisymm (fun u hu => ?_)
      (consequences_le (Profinite.isClosed_ker _) (by simp [map_surfaceRelator]))⟩
  have hle : consequences (relator p g) ≤ (consequences (φ (relator p g))).comap φ.toMonoidHom :=
    consequences_le ((isClosed_consequences _).preimage φ.continuous) (mem_consequences _)
  rw [← φ.apply_symm_apply u]
  exact hle ((SurfaceGroup.ker_presentation p g).le hu)

end MainClauses.AnabelianReciprocity.Tower

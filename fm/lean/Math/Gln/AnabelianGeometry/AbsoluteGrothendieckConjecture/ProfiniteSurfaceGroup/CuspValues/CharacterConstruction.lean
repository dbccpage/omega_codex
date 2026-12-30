import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.CosetOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {U : Subgroup F}
  [Finite (F ⧸ U)] {g n n1 : ℕ} {α β : Fin g → F} {x : Fin n → F} {cb : Fin n1 → Fin n}
  {tb : Fin n1 → F} {A : Type} [AddCommGroup A]

def cuspOrbitSum (U : Subgroup F) (x : Fin n → F) (cb : Fin n1 → Fin n) (tb : Fin n1 → F)
    (z : surfaceGeneratorIndex₂ g n → F ⧸ U → A) (b : Fin n1) : A :=
  ∑ j ∈ Finset.range (U.relIndex (Subgroup.zpowers (tb b * x (cb b) * (tb b)⁻¹))),
    z (Sum.inr (Sum.inr (cb b))) (((MulAction.toPermHom F (F ⧸ U) (x (cb b))) ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U))

theorem cuspOrbitSum_add (z z' : surfaceGeneratorIndex₂ g n → F ⧸ U → A) (b : Fin n1) :
    cuspOrbitSum U x cb tb (z + z') b = cuspOrbitSum U x cb tb z b + cuspOrbitSum U x cb tb z' b := by
  simp [cuspOrbitSum, Finset.sum_add_distrib]

def zeroOrbitSumLifts (U : Subgroup F) (x : Fin n → F) (cb : Fin n1 → Fin n) (tb : Fin n1 → F) :
    AddSubgroup (surfaceGeneratorIndex₂ g n → F ⧸ U → A) where
  carrier := {z | ∀ b, cuspOrbitSum U x cb tb z b = 0}
  add_mem' := by
    intro z z' hz hz' b
    have h1 := hz b
    have h2 := hz' b
    simp only [cuspOrbitSum, Pi.add_apply, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  zero_mem' := by intro b; simp [cuspOrbitSum]
  neg_mem' := by
    intro z hz b
    have := hz b
    simp only [cuspOrbitSum, Pi.neg_apply, Finset.sum_neg_distrib] at this ⊢
    rw [this, neg_zero]

theorem CS_x (c : Fin n) (v : F ⧸ U) (c0 : A) (b : Fin n1) :
    cuspOrbitSum U x cb tb (Pi.single (Sum.inr (Sum.inr c))
      (Pi.single v c0 - Pi.single (MulAction.toPermHom F (F ⧸ U) (x c) v) c0) : surfaceGeneratorIndex₂ g n → F ⧸ U → A) b = 0 := by
  unfold cuspOrbitSum
  by_cases hc : cb b = c
  · subst hc
    simp only [Pi.single_eq_same, Pi.sub_apply]
    set ξ := MulAction.toPermHom F (F ⧸ U) (x (cb b))
    set G : ℕ → A := fun j => (Pi.single v c0 : F ⧸ U → A) ((ξ ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U)) with hG
    have e : ∀ j, (Pi.single v c0 : F ⧸ U → A) ((ξ ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U)) -
        (Pi.single (ξ v) c0 : F ⧸ U → A) ((ξ ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U)) = G j - G (j + 1) := by
      intro j
      rw [← single_apply_perm_inv ξ]
      simp only [hG]
      rw [pow_succ, perm_mul_inv_apply]
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_range_sub']
    simp only [hG]
    rw [toPermHom_pow_relIndex_inv_fixes]
    have h0 : (ξ ^ 0)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U) = (((tb b)⁻¹ : F) : F ⧸ U) := by
      rw [pow_zero, inv_one]; rfl
    erw [h0, sub_self]
  · rw [Finset.sum_eq_zero]
    intro j _
    rw [Pi.single_eq_of_ne (by simpa using hc)]
    rfl

def orbitBasepointLift (U : Subgroup F) (cb : Fin n1 → Fin n) (tb : Fin n1 → F) (a : Fin n1 → A) :
    surfaceGeneratorIndex₂ g n → F ⧸ U → A :=
  ∑ b, Pi.single (Sum.inr (Sum.inr (cb b))) (Pi.single (((tb b)⁻¹ : F) : F ⧸ U) (a b))

theorem CS_z0 (hL : ListsCuspDoubleCosets x U cb tb) (hU : IsOpen (U : Set F)) (a : Fin n1 → A) (b : Fin n1) :
    cuspOrbitSum U x cb tb (orbitBasepointLift (g := g) U cb tb a) b = a b := by
  unfold cuspOrbitSum orbitBasepointLift
  have e : ∀ j ∈ Finset.range (U.relIndex (Subgroup.zpowers (tb b * x (cb b) * (tb b)⁻¹))),
      (∑ b', (Pi.single (Sum.inr (Sum.inr (cb b'))) (Pi.single (((tb b')⁻¹ : F) : F ⧸ U) (a b')) :
        surfaceGeneratorIndex₂ g n → F ⧸ U → A)) (Sum.inr (Sum.inr (cb b)))
        (((MulAction.toPermHom F (F ⧸ U) (x (cb b))) ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U)) =
        if j = 0 then a b else 0 := by
    intro j hj
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same]
      rw [Pi.single_apply]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [if_neg hj0, if_neg]
        intro h; exact hj0 ((cusp_pow_inv_coset_eq_iff hL rfl (Finset.mem_range.1 hj)).1 h).1
    · intro b' _ hb'
      rw [Pi.single_apply]
      split_ifs with hc
      · have hc' : cb b = cb b' := by simpa using hc
        rw [Pi.single_apply, if_neg]
        intro h; exact hb' ((cusp_pow_inv_coset_eq_iff hL hc' (Finset.mem_range.1 hj)).1 h).2.symm
      · rfl
    · simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [relIndex_zpowers_pos_of_isOpen hU]

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues

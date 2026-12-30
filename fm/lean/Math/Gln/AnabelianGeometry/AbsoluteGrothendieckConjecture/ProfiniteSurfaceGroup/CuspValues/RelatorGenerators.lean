import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.RelatorOnLifts

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

theorem mem_and_mem_of_conj_mem_of_commutator_mul_inv_mem {G : Type} [Group G] (K : Subgroup G) {a b : G} (h1 : a * b * a⁻¹ ∈ K)
    (h2 : a * b * a⁻¹ * b⁻¹ * a⁻¹ ∈ K) : a ∈ K ∧ b ∈ K := by
  have h3 : (a * b)⁻¹ ∈ K := by
    have := K.mul_mem (K.inv_mem h1) h2
    convert this using 1; group
  have h4 : a⁻¹ ∈ K := by
    have := K.mul_mem h3 h1
    convert this using 1; group
  have ha : a ∈ K := by simpa using K.inv_mem h4
  refine ⟨ha, ?_⟩
  have := K.mul_mem h4 (K.inv_mem h3)
  convert this using 1; group

theorem mem_of_conj_mem_of_mem {G : Type} [Group G] (K : Subgroup G) {Q u : G} (hQ : Q ∈ K) (h : Q * u * Q⁻¹ ∈ K) :
    u ∈ K := by
  have := K.mul_mem (K.mul_mem (K.inv_mem hQ) h) hQ
  convert this using 1; group

theorem mem_of_partialProd_commutator_conj_mem {G : Type} [Group G] (K : Subgroup G) {k : ℕ} (a b : Fin k → G)
    (h1 : ∀ i : Fin k, Fin.partialProd (fun j : Fin k => a j * b j * (a j)⁻¹ * (b j)⁻¹) i.castSucc * (a i * b i * (a i)⁻¹) *
      (Fin.partialProd (fun j : Fin k => a j * b j * (a j)⁻¹ * (b j)⁻¹) i.castSucc)⁻¹ ∈ K)
    (h2 : ∀ i : Fin k, Fin.partialProd (fun j : Fin k => a j * b j * (a j)⁻¹ * (b j)⁻¹) i.castSucc *
      (a i * b i * (a i)⁻¹ * (b i)⁻¹ * (a i)⁻¹) *
      (Fin.partialProd (fun j : Fin k => a j * b j * (a j)⁻¹ * (b j)⁻¹) i.castSucc)⁻¹ ∈ K) :
    ∀ i : Fin k, a i ∈ K ∧ b i ∈ K := by
  have hQ : ∀ j : Fin (k + 1), Fin.partialProd (fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹) j ∈ K := by
    intro j
    induction j using Fin.induction with
    | zero => rw [Fin.partialProd_zero]; exact K.one_mem
    | succ i ih =>
      rw [Fin.partialProd_succ]
      obtain ⟨ha, hb⟩ := mem_and_mem_of_conj_mem_of_commutator_mul_inv_mem K (mem_of_conj_mem_of_mem K ih (h1 i)) (mem_of_conj_mem_of_mem K ih (h2 i))
      exact K.mul_mem ih (K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb))
  intro i
  exact mem_and_mem_of_conj_mem_of_commutator_mul_inv_mem K (mem_of_conj_mem_of_mem K (hQ _) (h1 i)) (mem_of_conj_mem_of_mem K (hQ _) (h2 i))

theorem mem_of_conj_partialProd_mem {G : Type} [Group G] (K : Subgroup G) {k : ℕ} (Q : G) (hQ : Q ∈ K) (ξ : Fin k → G)
    (h : ∀ c : Fin k, Q * Fin.partialProd ξ c.castSucc * ξ c * (Q * Fin.partialProd ξ c.castSucc)⁻¹ ∈ K) :
    ∀ c : Fin k, ξ c ∈ K := by
  have hP : ∀ j : Fin (k + 1), Fin.partialProd ξ j ∈ K := by
    intro j
    induction j using Fin.induction with
    | zero => rw [Fin.partialProd_zero]; exact K.one_mem
    | succ i ih =>
      rw [Fin.partialProd_succ]
      exact K.mul_mem ih (mem_of_conj_mem_of_mem K (K.mul_mem hQ ih) (h i))
  intro c
  exact mem_of_conj_mem_of_mem K (K.mul_mem hQ (hP _)) (h c)

section
variable {X A : Type} [AddCommGroup A]

theorem single_perm_apply_perm [DecidableEq X] (π : Equiv.Perm X) (v u : X) (c0 : A) :
    (Pi.single (π v) c0 : X → A) (π u) = (Pi.single v c0 : X → A) u := by
  simp [Pi.single_apply]

theorem eq_single_sub_single_conj [DecidableEq X] (Q τ : Equiv.Perm X) (y : X) (c0 : A) (R : X → A)
    (hR : ∀ w : X, R w = (Pi.single (Q⁻¹ y) c0 : X → A) (Q⁻¹ w) - (Pi.single (τ (Q⁻¹ y)) c0 : X → A) (Q⁻¹ w)) :
    R = Pi.single y c0 - Pi.single ((Q * τ * Q⁻¹) y) c0 := by
  funext w
  have e : τ (Q⁻¹ y) = Q⁻¹ ((Q * τ * Q⁻¹) y) := by simp [Equiv.Perm.mul_apply]
  rw [hR, Pi.sub_apply, e, single_perm_apply_perm, single_perm_apply_perm]

theorem single_apply_perm_inv [DecidableEq X] (τ : Equiv.Perm X) (v u : X) (c0 : A) :
    (Pi.single v c0 : X → A) (τ⁻¹ u) = (Pi.single (τ v) c0 : X → A) u := by
  conv_rhs => rw [show u = τ (τ⁻¹ u) by simp]
  rw [single_perm_apply_perm]

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues

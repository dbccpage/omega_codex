import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.EndomorphismModules
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.GeneralisedEigenspaces
set_option autoImplicit false
open Polynomial ArtinGaloisProofs.GenEigenspaceTensorSums
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign

section one
variable {L V Y : Type*} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] [AddCommGroup Y] [Module L Y]
  (ρ : Module.End L V →ₐ[L] Module.End L Y) {ι κ : Type*} (Lk : ι → Module.End L V) (T : κ → Module.End L V) (P : κ → Set L)

def selectedPart {ι κ : Type*} {L Y : Type*} [Field L] [AddCommGroup Y] [Module L Y] (Lk : ι → Module.End L Y) (T : κ → Module.End L Y)
    (P : κ → Set L) : Submodule L Y := (⨅ k, LinearMap.ker (Lk k)) ⊓ ⨅ l, gp (T l) (P l)

theorem mem_selectedPart₂ {ι κ : Type*} {L Y : Type*} [Field L] [AddCommGroup Y] [Module L Y] {Lk : ι → Module.End L Y}
    {T : κ → Module.End L Y} {P : κ → Set L} {y : Y} :
    y ∈ selectedPart Lk T P ↔ (∀ k, Lk k y = 0) ∧ ∀ l, y ∈ gp (T l) (P l) := by simp [selectedPart]

theorem apply_eq_self_of_mem_selectedPart (R : Module.End L V) (hR : ∀ v ∈ selectedPart Lk T P, R v = v) {y : Y}
    (hy : y ∈ selectedPart (fun k => ρ (Lk k)) (fun l => ρ (T l)) P) : ρ R y = y := by
  rw [mem_selectedPart₂] at hy
  choose s m hs hm using fun l => (mem_genEigenspaceSum_iff _ _ _).1 (hy.2 l)
  refine fix_of ρ (Sum.elim Lk fun l => aeval (T l) (eigenvaluePolynomial (s l) (m l))) ?_ R fun v hv => hR v ?_
  · rintro (k | l)
    · exact hy.1 k
    · have := hm l
      rwa [aeval_map] at this
  · rw [mem_selectedPart₂]
    exact ⟨fun k => hv (.inl k), fun l => (mem_genEigenspaceSum_iff _ _ _).2 ⟨s l, m l, hs l, hv (.inr l)⟩⟩

theorem apply_mem_selectedPart (R : Module.End L V) (hR : ∀ v, R v ∈ selectedPart Lk T P) (y : Y) :
    ρ R y ∈ selectedPart (fun k => ρ (Lk k)) (fun l => ρ (T l)) P := by
  classical
  have hR' := fun v => mem_selectedPart₂.1 (hR v)
  rw [mem_selectedPart₂]
  refine ⟨fun k => ?_, fun l => ?_⟩
  · have : Lk k * R = 0 := LinearMap.ext fun v => (hR' v).1 k
    rw [← Module.End.mul_apply, ← map_mul, this, map_zero, LinearMap.zero_apply]
  · obtain ⟨p, ⟨s, m, hs, rfl⟩, h0⟩ := uniform (fun p => ∃ (s : Finset L) (m : ℕ), (↑s : Set L) ⊆ P l ∧ p = eigenvaluePolynomial s m)
      ⟨_, ∅, 0, by simp, rfl⟩ (fun p q ⟨s, k, hs, hp⟩ ⟨t, j, ht, hq⟩ => ⟨_, ⟨s ∪ t, k + j, by simp [hs, ht], rfl⟩,
        hp ▸ (Finset.prod_dvd_prod_of_dvd _ _ fun a _ => pow_dvd_pow _ (Nat.le_add_right k j)).trans
          (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left),
        hq ▸ (Finset.prod_dvd_prod_of_dvd _ _ fun a _ => pow_dvd_pow _ (Nat.le_add_left j k)).trans
          (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)⟩)
      (T l) R (fun v => by
        obtain ⟨s, m, hs, hm⟩ := (mem_genEigenspaceSum_iff _ _ _).1 ((hR' v).2 l)
        exact ⟨_, ⟨s, m, hs, rfl⟩, hm⟩)
    refine (mem_genEigenspaceSum_iff _ _ _).2 ⟨s, m, hs, ?_⟩
    rw [aeval_map, ← Module.End.mul_apply, ← map_mul, h0, map_zero, LinearMap.zero_apply]

theorem selectedPart_stable_of_commute {ι κ : Type*} {L Y : Type*} [Field L] [AddCommGroup Y] [Module L Y] {Lk : ι → Module.End L Y}
    {T : κ → Module.End L Y} {P : κ → Set L} {X : Module.End L Y} (h1 : ∀ k, Commute X (Lk k))
    (h2 : ∀ l, Commute X (T l)) {y : Y} (hy : y ∈ selectedPart Lk T P) : X y ∈ selectedPart Lk T P := by
  rw [mem_selectedPart₂] at hy ⊢
  refine ⟨fun k => ?_, fun l => ?_⟩
  · rw [← Module.End.mul_apply, ← (h1 k).eq, Module.End.mul_apply, hy.1 k, map_zero]
  · obtain ⟨s, m, hs, hm⟩ := (mem_genEigenspaceSum_iff _ _ _).1 (hy.2 l)
    refine (mem_genEigenspaceSum_iff _ _ _).2 ⟨s, m, hs, ?_⟩
    have hc : Commute X (aeval (T l) (eigenvaluePolynomial s m)) := by
      induction eigenvaluePolynomial s m using Polynomial.induction_on with
      | C a => simpa [aeval_C] using Algebra.commute_algebraMap_right a X
      | add p q hp hq => rw [map_add]; exact hp.add_right hq
      | monomial n a _ => simpa [map_mul, aeval_C] using (Algebra.commute_algebraMap_right a X).mul_right ((h2 l).pow_right (n + 1))
    rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, hm, map_zero]

end one

section many
variable {L Y1 Y0 H1 H0 W : Type*} [Field L] [AddCommGroup Y1] [Module L Y1] [AddCommGroup Y0] [Module L Y0]
  [AddCommGroup H1] [Module L H1] [AddCommGroup H0] [Module L H0] [Fintype W] {V : W → Type*}
  [∀ w, AddCommGroup (V w)] [∀ w, Module L (V w)] [∀ w, FiniteDimensional L (V w)]

theorem exists_proj (A : Subalgebra L (Module.End L H1 × Module.End L H0)) (G1 : Y1 →ₗ[L] H1) (G0 : Y0 →ₗ[L] H0)
    (ρ1 : ∀ w, Module.End L (V w) →ₐ[L] Module.End L Y1) (ρ0 : ∀ w, Module.End L (V w) →ₐ[L] Module.End L Y0)
    (hc : ∀ w w' : W, w ≠ w' → ∀ X X', Commute (ρ0 w X) (ρ0 w' X'))
    (hlift : ∀ w (R : Module.End L (V w)), ∃ a ∈ A, (∀ y, a.1 (G1 y) = G1 (ρ1 w R y)) ∧ ∀ y, a.2 (G0 y) = G0 (ρ0 w R y))
    {ι κ : W → Type*} (Lk : ∀ w, ι w → Module.End L (V w)) (T : ∀ w, κ w → Module.End L (V w)) (P : ∀ w, κ w → Set L) :
    ∃ a ∈ A, (∀ y ∈ ⨅ w, selectedPart (fun k => ρ1 w (Lk w k)) (fun l => ρ1 w (T w l)) (P w), a.1 (G1 y) = G1 y) ∧
      ∀ y, ∃ y' ∈ ⨅ w, selectedPart (fun k => ρ0 w (Lk w k)) (fun l => ρ0 w (T w l)) (P w), a.2 (G0 y) = G0 y' := by
  classical
  choose Q hQ using fun w => Submodule.exists_isCompl (selectedPart (Lk w) (T w) (P w))
  let R : ∀ w, Module.End L (V w) := fun w => Submodule.projection _ _ (hQ w)
  choose a ha ha1 ha0 using fun w => hlift w (R w)
  suffices h : ∀ s : Finset W, ∃ b ∈ A,
      (∀ y ∈ ⨅ w, selectedPart (fun k => ρ1 w (Lk w k)) (fun l => ρ1 w (T w l)) (P w), b.1 (G1 y) = G1 y) ∧
      ∀ y, ∃ y', (∀ w ∈ s, y' ∈ selectedPart (fun k => ρ0 w (Lk w k)) (fun l => ρ0 w (T w l)) (P w)) ∧ b.2 (G0 y) = G0 y' by
    obtain ⟨b, hb, h1, h0⟩ := h Finset.univ
    refine ⟨b, hb, h1, fun y => ?_⟩
    obtain ⟨y', hy', e⟩ := h0 y
    exact ⟨y', Submodule.mem_iInf _ |>.2 fun w => hy' w (Finset.mem_univ w), e⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, fun y _ => rfl, fun y => ⟨y, by simp, rfl⟩⟩
  | insert w s hw ih =>
    obtain ⟨b, hb, h1, h0⟩ := ih
    refine ⟨a w * b, A.mul_mem (ha w) hb, fun y hy => ?_, fun y => ?_⟩
    · rw [Prod.fst_mul, Module.End.mul_apply, h1 y hy, ha1, apply_eq_self_of_mem_selectedPart (ρ1 w) (Lk w) (T w) (P w) (R w)
        (fun v hv => Submodule.projection_apply_left (hQ w) ⟨v, hv⟩) ((Submodule.mem_iInf _).1 hy w)]
    · obtain ⟨y', hy', e⟩ := h0 y
      refine ⟨ρ0 w (R w) y', fun w' hw' => ?_, by rw [Prod.snd_mul, Module.End.mul_apply, e, ha0]⟩
      rcases Finset.mem_insert.1 hw' with rfl | hw''
      · exact apply_mem_selectedPart (ρ0 w') (Lk w') (T w') (P w') (R w') (fun v => Submodule.projection_apply_mem (hQ w') v) y'
      · have hne : w ≠ w' := fun h => hw (h ▸ hw'')
        exact selectedPart_stable_of_commute (fun k => hc w w' hne _ _) (fun l => hc w w' hne _ _) (hy' w' hw'')

end many

end ArtinGaloisProofs.GaloisOperatorSign

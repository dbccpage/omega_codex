import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.HomotopyCommutationLift
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section koenig
variable {A : Type} [CommRing A] (I : ℕ → Ideal A) {rankAtPoint rkZ : ℕ → ℕ}

def mOf {r c : ℕ → ℕ} {V : Type} (m0 : ℕ) (w : V) (f : V → (Σ i : Fin (m0 + 1), Fin (r i) × Fin (c i)) → A) :
    ∀ i, Matrix (Fin (r i)) (Fin (c i)) A := fun i =>
  if hi : i < m0 + 1 then Matrix.of fun a b => f w ⟨⟨i, hi⟩, (a, b)⟩ else 0

theorem koenig (hmono : ∀ m, I (m + 1) ≤ I m) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (m0 : ℕ) (hb : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (Good : ∀ m, (∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) (A ⧸ I m)) → (∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) (A ⧸ I m)) → Prop)
    (hdec : ∀ m g gb, Good (m + 1) g gb →
      Good m (fun i => (g i).map (Ideal.Quotient.factor (hmono m))) (fun i => (gb i).map (Ideal.Quotient.factor (hmono m))))
    (hne : ∀ m, ∃ g gb, Good m g gb) :
    ∃ (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) A) (Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) A),
      ∀ m, Good m (fun i => (G i).map (Ideal.Quotient.mk (I m))) (fun i => (Gb i).map (Ideal.Quotient.mk (I m))) := by
  let V := (Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint i)) ⊕ (Σ i : Fin (m0 + 1), Fin (rankAtPoint i) × Fin (rkZ i))
  let fG : (V → A) → (Σ i : Fin (m0 + 1), Fin (rkZ i) × Fin (rankAtPoint i)) → A := fun w s => w (Sum.inl s)
  let fB : (V → A) → (Σ i : Fin (m0 + 1), Fin (rankAtPoint i) × Fin (rkZ i)) → A := fun w s => w (Sum.inr s)
  let S : ℕ → Set (V → A) := fun m =>
    {w | Good m (fun i => (mOf m0 w fG i).map (Ideal.Quotient.mk (I m))) (fun i => (mOf m0 w fB i).map (Ideal.Quotient.mk (I m)))}
  have hcl : ∀ m w w', w ∈ S m → (∀ k, w' k - w k ∈ I m) → w' ∈ S m := by
    intro m w w' hw hk
    have e1 : (fun i => (mOf m0 w' fG i).map (Ideal.Quotient.mk (I m))) =
        (fun i => (mOf m0 w fG i).map (Ideal.Quotient.mk (I m))) := by
      funext i; ext a b
      simp only [mOf, Matrix.map_apply]
      split_ifs
      · exact Ideal.Quotient.eq.mpr (hk _)
      · rfl
    have e2 : (fun i => (mOf m0 w' fB i).map (Ideal.Quotient.mk (I m))) =
        (fun i => (mOf m0 w fB i).map (Ideal.Quotient.mk (I m))) := by
      funext i; ext a b
      simp only [mOf, Matrix.map_apply]
      split_ifs
      · exact Ideal.Quotient.eq.mpr (hk _)
      · rfl
    show Good m _ _
    rw [e1, e2]; exact hw
  have hdec' : ∀ m, S (m + 1) ⊆ S m := by
    intro m w hw
    have := hdec m _ _ hw
    simp only [matrix_map_map_ringHom, Ideal.Quotient.factor_comp_mk] at this
    exact this
  have hne' : ∀ m, (S m).Nonempty := by
    intro m
    obtain ⟨g, gb, hg⟩ := hne m
    let lift : A ⧸ I m → A := fun x => (Ideal.Quotient.mk_surjective x).choose
    have hlift : ∀ x, Ideal.Quotient.mk (I m) (lift x) = x := fun x => (Ideal.Quotient.mk_surjective x).choose_spec
    let w : V → A := fun v => Sum.elim (fun s => lift (g s.1 s.2.1 s.2.2)) (fun s => lift (gb s.1 s.2.1 s.2.2)) v
    refine ⟨w, ?_⟩
    have e1 : (fun i => (mOf m0 w fG i).map (Ideal.Quotient.mk (I m))) = g := by
      funext i; ext a b
      simp only [mOf, Matrix.map_apply]
      split_ifs with hi
      · exact hlift _
      · exact (Fin.cast (hb i (by omega)).1 b).elim0
    have e2 : (fun i => (mOf m0 w fB i).map (Ideal.Quotient.mk (I m))) = gb := by
      funext i; ext a b
      simp only [mOf, Matrix.map_apply]
      split_ifs with hi
      · exact hlift _
      · exact (Fin.cast (hb i (by omega)).1 a).elim0
    show Good m _ _
    rw [e1, e2]; exact hg
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.CompleteRingCompactness.lim_pt I hmono hfin hcomp S hcl hdec' hne'
  exact ⟨mOf m0 w fG, mOf m0 w fB, hw⟩

end koenig
end ArtinGaloisProofs.IdempotentComplexCone

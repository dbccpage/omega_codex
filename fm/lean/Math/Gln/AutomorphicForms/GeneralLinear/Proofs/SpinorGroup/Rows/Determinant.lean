import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Rows.Anticommutation

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRows
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem list_zero (l : List (SpinorMatrix R n)) (hl : ∀ a ∈ l, ∀ b ∈ l, b * a = -(a * b))
    (h2 : ∀ a ∈ l, a * a = 0) (hnd : ¬ l.Nodup) : l.prod = 0 := by
  induction l with
  | nil => simp at hnd
  | cons a t ih =>
    rw [List.nodup_cons, not_and_or, not_not] at hnd
    rw [List.prod_cons]
    rcases hnd with hmem | hnd
    · obtain ⟨s, u, hsu⟩ := List.mem_iff_append.mp hmem
      have hs : ∀ y ∈ s, y * a = -(a * y) := fun y hy =>
        hl a (by simp) y (by simp [hsu, hy])
      rw [hsu, List.prod_append, List.prod_cons, ← mul_assoc s.prod, list_comm a s hs, smul_mul_assoc,
        mul_smul_comm, ← mul_assoc, ← mul_assoc, h2 a (by simp), zero_mul, zero_mul, smul_zero]
    · rw [ih (fun x hx y hy => hl x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) hnd, mul_zero]

def F (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0) :
    (Fin n → R) [⋀^Fin n]→ₗ[R] SpinorMatrix R n :=
  { (MultilinearMap.mkPiAlgebraFin R n (SpinorMatrix R n)).compLinearMap (fun _ => L γ) with
    map_eq_zero_of_eq' := fun v i j hv hij => by
      show (List.ofFn fun k => lc γ (v k)).prod = 0
      apply list_zero
      · intro a ha b hb
        obtain ⟨k, rfl⟩ : ∃ k, lc γ (v k) = a := by simpa using ha
        obtain ⟨l, rfl⟩ : ∃ l, lc γ (v l) = b := by simpa using hb
        rw [eq_neg_iff_add_eq_zero]
        exact lc_anti γ hγ (v l) (v k)
      · intro a ha
        obtain ⟨k, rfl⟩ : ∃ k, lc γ (v k) = a := by simpa using ha
        exact lc_sq γ hγ (v k)
      · rw [List.nodup_ofFn]
        intro hinj
        exact hij (hinj (show lc γ (v i) = lc γ (v j) by rw [hv])) }

def ent (p q : Fin (2 ^ n)) : SpinorMatrix R n →ₗ[R] R where
  toFun M := M p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ent_apply (p q : Fin (2 ^ n)) (M : SpinorMatrix R n) : ent p q M = M p q := rfl

theorem orderedProduct_univ (γ' : Fin n → SpinorMatrix R n) : pr γ' Finset.univ = (List.ofFn γ').prod := by
  rw [pr, Fin.sort_univ, List.ofFn_eq_map]

theorem det_proj (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (h : Matrix (Fin n) (Fin n) R) :
    pr (fun i => lc γ (h i)) Finset.univ = h.det • pr γ Finset.univ := by
  ext p q
  have key := congrArg (fun g => g (fun i j => h i j))
    (((ent p q).compAlternatingMap (F γ hγ)).eq_smul_basis_det (Pi.basisFun R (Fin n)))
  simp only [AlternatingMap.smul_apply, LinearMap.compAlternatingMap_apply, ent_apply,
    Pi.basisFun_det_apply, smul_eq_mul] at key
  have hF : ∀ v : Fin n → Fin n → R, F γ hγ v = pr (fun i => lc γ (v i)) Finset.univ := fun v => by
    rw [orderedProduct_univ]; rfl
  rw [hF, hF] at key
  have he : pr (fun i => lc γ (Pi.basisFun R (Fin n) i)) Finset.univ = pr γ Finset.univ := by
    congr 1
    funext i
    simp [lc, Pi.single_apply]
  rw [he] at key
  rw [key, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

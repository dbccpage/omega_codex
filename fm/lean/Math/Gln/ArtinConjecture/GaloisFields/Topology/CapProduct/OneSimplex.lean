import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PrismCochain
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble ArtinGaloisProofs.CapProductCycle

theorem ofFn_range' {β : Type} (f : ℕ → β) (s m : ℕ) :
    List.ofFn (fun b : Fin m => f (s + b.val)) = (List.range' s m).map f :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getElem_range']

theorem hcast {n m : ℕ} (e : n = m) (x : Fin m) : (e ▸ x : Fin n).val = x.val := by
  subst e
  rfl

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem capOne_sigma (hq : 0 < X.q) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (L : X.Z → GL (Fin N) K)
    (P : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.Z) → X.δ → ℂ) (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ)
    (σ : Fin (Fintype.card X.ι) → X.Z) (hcone : ∀ i, (σ i).1 ∈ X.cone) (htag : ∀ i, (σ i).2 = X.tag σ)
    (hsm : ArtinGalois.SmallTriangulationOrientation.Small X σ) (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1)
    (hD : X.q + X.q' = Fintype.card X.ι - 1) (Dv : X.δ → ℂ)
    (hDv : Dv = ∑ k : Fin (X.q + 1), ((-1 : ℂ) ^ k.val) •
      P (X.tag σ).out (fun i => σ ⟨(k.succAbove i).val, by have := (k.succAbove i).isLt; omega⟩)) :
    F (List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by have := b.isLt; omega⟩)) (X.tag σ).out Dv =
      (-1 : ℂ) ^ X.q * ∑ j ∈ Finset.range (X.q' + 2), (-1 : ℂ) ^ j *
        F ((List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)).eraseIdx j)
          (X.tag σ).out (P (X.tag σ).out fun i => σ ⟨i.val, by have := i.isLt; omega⟩) +
      ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * gW X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) := by
  set a := (X.tag σ).out with ha
  let u : ℕ → X.Z := fun j => if h : j < Fintype.card X.ι then σ ⟨j, h⟩ else σ ⟨0, by omega⟩
  have hu : ∀ j : Fin (Fintype.card X.ι), σ j = u j.val := fun j => by
    simp only [u]
    rw [dif_pos j.isLt]
  obtain ⟨p, hp⟩ : ∃ p, X.q = p + 1 := ⟨X.q - 1, by omega⟩
  let W : List ℕ → ℕ → ℂ := fun s k => F (s.map fun j => L (u j)) a (P a fun i : Fin X.q => u (sk k i.val))
  have hW : ∀ s k, p + 1 ≤ k → W s k = W s (p + 1) := fun s k hk => by
    simp only [W]
    congr 2
    funext i
    have := i.isLt
    simp only [sk]
    rw [if_pos (by omega), if_pos (by omega)]
  have hL := leibniz_alternating_sum_eraseIdx W p X.q' hW
  have e1 : F (List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by have := b.isLt; omega⟩)) a Dv =
      ∑ k ∈ Finset.range (p + 2), (-1 : ℂ) ^ k * W (List.range' (p + 1) (X.q' + 1)) k := by
    have hl : (List.ofFn fun b : Fin (X.q' + 1) => L (σ ⟨X.q + b.val, by have := b.isLt; omega⟩)) =
        (List.range' (p + 1) (X.q' + 1)).map fun j => L (u j) := by
      rw [← ofFn_range']
      congr 1
      funext b
      rw [hu]
      simp [hp]
    rw [hl, hDv, map_sum, show p + 2 = X.q + 1 by omega,
      ← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * W (List.range' (p + 1) (X.q' + 1)) k) (X.q + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [W]
    congr 3
    funext i
    rw [hu, sk_val]
  have e2 : ∀ j, F ((List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)).eraseIdx j)
      a (P a fun i => σ ⟨i.val, by have := i.isLt; omega⟩) = W ((List.range' p (X.q' + 2)).eraseIdx j) (p + 1) := by
    intro j
    have hl : (List.ofFn fun b : Fin (X.q' + 2) => L (σ ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)) =
        (List.range' p (X.q' + 2)).map fun j => L (u j) := by
      rw [← ofFn_range']
      congr 1
      funext b
      rw [hu]
      simp [hp]
    rw [hl, List.eraseIdx_map]
    simp only [W]
    congr 2
    funext i
    have := i.isLt
    rw [hu]
    simp only [sk]
    rw [if_pos (by omega)]
  have e3 : ∀ k : Fin (Fintype.card X.ι - 1 + 1), gW X hD hq L P F (fun a => σ (e ▸ k.succAbove a)) =
      W ((List.range' p (X.q' + 1)).map (sk k.val)) k.val := by
    intro k
    have hcast' : ∀ x : Fin (Fintype.card X.ι - 1 + 1), (e ▸ x : Fin (Fintype.card X.ι)).val = x.val := by
      clear * -
      intro x
      revert x
      generalize Fintype.card X.ι - 1 + 1 = b at e ⊢
      subst e
      exact fun x => rfl
    have hc : ∀ x : Fin (Fintype.card X.ι - 1), σ (e ▸ k.succAbove x) = u (sk k.val x.val) := fun x => by
      rw [hu, hcast', sk_val]
    unfold gW
    rw [if_pos ⟨fun i => hcone _, fun i j => (htag _).trans (htag _).symm, fun i j v => hsm _ _ v⟩]
    have h0 : (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2.out = a := by rw [htag]
    simp only [h0, W]
    congr 1
    · rw [List.map_map, ← ofFn_range']
      congr 2
      funext b
      rw [hc]
      simp only [Function.comp]
      congr 3
      omega
    · congr 1
      funext i
      rw [hc]
  have hsg : (-1 : ℂ) ^ X.q = (-1) ^ (p + 1) := by rw [hp]
  rw [e1, hL, show p + 1 + (X.q' + 1) = Fintype.card X.ι - 1 + 1 by omega,
    ← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * W ((List.range' p (X.q' + 1)).map (sk k)) k)
    (Fintype.card X.ι - 1 + 1), hsg, add_comm]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e2 j]
  · exact Finset.sum_congr rfl fun k _ => by rw [e3 k]
end
end ArtinGaloisProofs.LabelHadamardSplit

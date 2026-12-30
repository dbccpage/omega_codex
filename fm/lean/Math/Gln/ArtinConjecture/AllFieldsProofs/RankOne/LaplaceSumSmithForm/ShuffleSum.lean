import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LaplaceSumSmithForm
open ArtinAllFieldsProofs.RankOneLaplace

section Adj
variable {A V N : Type} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N]

theorem map_swap_adj {n : ℕ} (f : MultilinearMap A (fun _ : Fin n => V) N)
    (hadj : ∀ (v : Fin n → V) (i j : Fin n), (j : ℕ) = i + 1 → v i = v j → f v = 0)
    (v : Fin n → V) (i j : Fin n) (hj : (j : ℕ) = i + 1) : f (v ∘ Equiv.swap i j) = - f v := by
  classical
  have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
  have e0 := hadj (Function.update (Function.update v i (v i + v j)) j (v i + v j)) i j hj
    (by rw [Function.update_self, Function.update_of_ne hij, Function.update_self])
  simp only [f.map_update_add, Function.update_comm hij] at e0
  have t1 : f (Function.update (Function.update v j (v i)) i (v i)) = 0 :=
    hadj _ i j hj (by rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self])
  have t4 : f (Function.update (Function.update v j (v j)) i (v j)) = 0 :=
    hadj _ i j hj (by rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_eq_self])
  have t2 : Function.update (Function.update v j (v i)) i (v j) = v ∘ Equiv.swap i j :=
    (Equiv.comp_swap_eq_update i j v).symm
  have t3 : Function.update (Function.update v j (v j)) i (v i) = v := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have a1 : ∀ y, f (Function.update (Function.update v j (v i + v j)) i y) =
      f (Function.update (Function.update v j (v i)) i y) + f (Function.update (Function.update v j (v j)) i y) := by
    intro y
    simp only [Function.update_comm hij.symm]
    exact f.map_update_add _ _ _ _
  rw [a1, a1, t1, t4, t2, t3] at e0
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_comm] using e0

theorem alt_of_adj {n : ℕ} (f : MultilinearMap A (fun _ : Fin n => V) N)
    (hadj : ∀ (v : Fin n → V) (i j : Fin n), (j : ℕ) = i + 1 → v i = v j → f v = 0)
    (v : Fin n → V) (i j : Fin n) (hv : v i = v j) (hij : i ≠ j) : f v = 0 := by
  classical
  have key : ∀ d : ℕ, ∀ (v : Fin n → V) (i j : Fin n), (j : ℕ) = i + d + 1 → v i = v j → f v = 0 := by
    intro d
    induction d with
    | zero => intro v i j hj hv; exact hadj v i j (by omega) hv
    | succ d ih =>
      intro v i j hj hv
      let k : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      have hkv : (k : ℕ) = (j : ℕ) - 1 := rfl
      have hk : (j : ℕ) = k + 1 := by omega
      have hs := map_swap_adj f hadj v k j hk
      have hki : i ≠ k := Fin.ne_of_val_ne (by omega)
      have hij' : i ≠ j := Fin.ne_of_val_ne (by omega)
      have z : f (v ∘ Equiv.swap k j) = 0 := ih _ i k (by omega) (by
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hki hij']
        exact hv)
      rw [z] at hs
      exact neg_eq_zero.mp hs.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key ((j : ℕ) - i - 1) v i j (by have := Fin.lt_def.mp h; omega) hv
  · exact key ((i : ℕ) - j - 1) v j i (by have := Fin.lt_def.mp h; omega) hv.symm

end Adj

section ProdML
variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] {ι κ₁ κ₂ : Type}

def prodML (D : MultilinearMap A (fun _ : κ₁ => V) A) (X : MultilinearMap A (fun _ : κ₂ => V) A)
    (e₁ : κ₁ → ι) (e₂ : κ₂ → ι) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (disj : ∀ a b, e₁ a ≠ e₂ b) (cov : ∀ i, (∃ a, e₁ a = i) ∨ ∃ b, e₂ b = i) :
    MultilinearMap A (fun _ : ι => V) A where
  toFun v := D (v ∘ e₁) * X (v ∘ e₂)
  map_update_add' := by
    intro _ v i x y
    classical
    rcases cov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [Function.update_comp_eq_of_injective _ h₁,
        Function.update_comp_eq_of_forall_ne _ _ (fun b => (disj a b).symm), D.map_update_add, add_mul]
    · simp only [Function.update_comp_eq_of_injective _ h₂,
        Function.update_comp_eq_of_forall_ne _ _ (fun a => disj a b), X.map_update_add, mul_add]
  map_update_smul' := by
    intro _ v i s x
    classical
    rcases cov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [Function.update_comp_eq_of_injective _ h₁,
        Function.update_comp_eq_of_forall_ne _ _ (fun b => (disj a b).symm), D.map_update_smul, smul_eq_mul, mul_assoc]
    · simp only [Function.update_comp_eq_of_injective _ h₂,
        Function.update_comp_eq_of_forall_ne _ _ (fun a => disj a b), X.map_update_smul, smul_eq_mul]
      ring

theorem prodML_apply (D : MultilinearMap A (fun _ : κ₁ => V) A) (X : MultilinearMap A (fun _ : κ₂ => V) A)
    (e₁ : κ₁ → ι) (e₂ : κ₂ → ι) (h₁ h₂ disj cov) (v : ι → V) :
    prodML D X e₁ e₂ h₁ h₂ disj cov v = D (v ∘ e₁) * X (v ∘ e₂) := rfl

end ProdML

section Lap
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ}

abbrev Sub (h : ℕ) := {I : Finset (Fin (2 * h)) // I.card = h}

abbrev emb (I : Sub h) : Fin h → Fin (2 * h) := I.1.orderEmbOfFin I.2

abbrev complementRowEmbedding (I : Sub h) : Fin h → Fin (2 * h) := I.1ᶜ.orderEmbOfFin (card_compl_half I)

theorem emb_mem (I : Sub h) (r : Fin h) : emb I r ∈ I.1 := Finset.orderEmbOfFin_mem _ _ _

theorem complementEmbedding_not_mem (I : Sub h) (r : Fin h) : complementRowEmbedding I r ∉ I.1 :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)

theorem exists_emb (I : Sub h) {k : Fin (2 * h)} (hk : k ∈ I.1) : ∃ r, emb I r = k := by
  have : k ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hk
  exact this

theorem exists_complementEmbedding_eq (I : Sub h) {k : Fin (2 * h)} (hk : k ∉ I.1) : ∃ r, complementRowEmbedding I r = k := by
  have : k ∈ Set.range (I.1ᶜ.orderEmbOfFin (card_compl_half I)) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hk
  exact this

def laplaceTerm (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → (Fin h → A) × M) (I : Sub h) : A :=
  (lapSign I.1 : A) * (Matrix.of fun r c => (v (emb I r)).1 c).det * X (fun i => (v (complementRowEmbedding I i.1)).2)

def laplaceShuffleSum (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → (Fin h → A) × M) : A :=
  ∑ I : Sub h, laplaceTerm X v I

def termML (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (I : Sub h) :
    MultilinearMap A (fun _ : Fin (2 * h) => (Fin h → A) × M) A :=
  prodML ((Matrix.detRowAlternating : (Fin h → A) [⋀^Fin h]→ₗ[A] A).compLinearMap
      (LinearMap.fst A (Fin h → A) M)).toMultilinearMap
    (X.compLinearMap (LinearMap.snd A (Fin h → A) M)).toMultilinearMap
    (emb I) (fun i : Fin h × Unit => complementRowEmbedding I i.1) (I.1.orderEmbOfFin I.2).injective
    (fun a b hab => Prod.ext ((I.1ᶜ.orderEmbOfFin (card_compl_half I)).injective hab) (Subsingleton.elim _ _))
    (fun a b hab => complementEmbedding_not_mem I b.1 (hab ▸ emb_mem I a))
    (fun k => by
      by_cases hk : k ∈ I.1
      · exact Or.inl (exists_emb I hk)
      · obtain ⟨r, hr⟩ := exists_complementEmbedding_eq I hk
        exact Or.inr ⟨(r, ()), hr⟩)

theorem termML_apply (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (I : Sub h) (v : Fin (2 * h) → (Fin h → A) × M) :
    termML X I v = (Matrix.of fun r c => (v (emb I r)).1 c).det * X (fun i => (v (complementRowEmbedding I i.1)).2) := rfl

def laplaceMultilinear (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) : MultilinearMap A (fun _ : Fin (2 * h) => (Fin h → A) × M) A :=
  ∑ I : Sub h, (lapSign I.1 : A) • termML X I

theorem laplaceMultilinear_apply (X : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → (Fin h → A) × M) :
    laplaceMultilinear X v = laplaceShuffleSum X v := by
  simp only [laplaceMultilinear, laplaceShuffleSum, laplaceTerm, MultilinearMap.sum_apply, MultilinearMap.smul_apply, termML_apply, smul_eq_mul,
    mul_assoc]

end Lap
end ArtinAllFieldsProofs.LaplaceSumSmithForm

import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.HomotopyRetraction
set_option autoImplicit false
open CategoryTheory
open scoped Classical
open HomologicalComplex (homologyMap)
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat.{0} R) ℕ}

def listComposition (l : List (X ⟶ X)) : X ⟶ X := l.foldr (fun a b => a ≫ b) (𝟙 X)

@[simp] theorem listComposition_nil : listComposition ([] : List (X ⟶ X)) = 𝟙 X := rfl
@[simp] theorem listComposition_cons (a : X ⟶ X) (l : List (X ⟶ X)) : listComposition (a :: l) = a ≫ listComposition l := rfl

theorem listComposition_perm (S : Set (X ⟶ X)) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≫ b = b ≫ a) {l l' : List (X ⟶ X)}
    (p : l.Perm l') (hl : ∀ a ∈ l, a ∈ S) : listComposition l = listComposition l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [listComposition_cons, listComposition_cons, ih fun a ha => hl a (List.mem_cons_of_mem _ ha)]
  | swap x y l =>
    rw [listComposition_cons, listComposition_cons, listComposition_cons, listComposition_cons, ← Category.assoc, ← Category.assoc,
      hS y (hl y (by simp)) x (hl x (by simp))]
  | trans p₁ p₂ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun a ha => hl a (p₁.mem_iff.2 ha))

theorem lprod_comm (o : X ⟶ X) : ∀ (l : List (X ⟶ X)), (∀ a ∈ l, a ≫ o = o ≫ a) → listComposition l ≫ o = o ≫ listComposition l
  | [], _ => by simp
  | a :: l, h => by
    rw [listComposition_cons, Category.assoc, lprod_comm o l fun b hb => h b (List.mem_cons_of_mem _ hb), ← Category.assoc,
      h a (by simp), Category.assoc]

theorem listComposition_conj (g : X ⟶ X) : ∀ (l l' : List (X ⟶ X)), List.Forall₂ (fun a a' => g ≫ a' = a ≫ g) l l' →
    g ≫ listComposition l' = listComposition l ≫ g
  | [], [], _ => by simp
  | a :: l, a' :: l', List.Forall₂.cons h hl => by
    rw [listComposition_cons, listComposition_cons, ← Category.assoc, h, Category.assoc, listComposition_conj g l l' hl, Category.assoc]

theorem lprod_mem (S : (X ⟶ X) → Prop) (h1 : S (𝟙 X)) (hc : ∀ a b, S a → S b → S (a ≫ b)) :
    ∀ l : List (X ⟶ X), (∀ a ∈ l, S a) → S (listComposition l)
  | [], _ => h1
  | a :: l, h => hc _ _ (h a (by simp)) (lprod_mem S h1 hc l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem homologyMap_listComposition_fix (i : ℕ) (x : X.homology i) :
    ∀ l : List (X ⟶ X), (∀ a ∈ l, hm a i x = x) → hm (listComposition l) i x = x
  | [], _ => by rw [listComposition_nil, cohomologyEnd_id]; rfl
  | a :: l, h => by
    rw [listComposition_cons, cohomologyEnd_comp₂, Module.End.mul_apply, h a (by simp),
      homologyMap_listComposition_fix i x l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem listComposition_split (S : Set (X ⟶ X)) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≫ b = b ≫ a) (l : List (X ⟶ X))
    (hl : ∀ a ∈ l, a ∈ S) {a : X ⟶ X} (ha : a ∈ l) :
    listComposition l = a ≫ listComposition (l.erase a) ∧ listComposition l = listComposition (l.erase a) ≫ a := by
  have e : listComposition l = a ≫ listComposition (l.erase a) := by
    rw [listComposition_perm S hS (List.perm_cons_erase ha) hl, listComposition_cons]
  refine ⟨e, e.trans ?_⟩
  refine (lprod_comm a _ fun b hb => ?_).symm
  exact hS b (hl b (List.mem_of_mem_erase hb)) a (hl a ha)

theorem compPow_smul (φ : X ⟶ X) (s : R) : ∀ r, pw (s • φ) r = s ^ r • pw φ r
  | 0 => by simp [pw]
  | r + 1 => by
    rw [pw, pw, compPow_smul φ s r, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ]

theorem compPow_comm_of_smul_comm (g a a' : X ⟶ X) (s : R) (h : g ≫ a' = s • (a ≫ g)) :
    ∀ r, g ≫ pw a' r = s ^ r • (pw a r ≫ g)
  | 0 => by simp [pw]
  | r + 1 => by
    rw [pw, pw, ← Category.assoc, compPow_comm_of_smul_comm g a a' s h r, Linear.smul_comp, Category.assoc, h, Linear.comp_smul,
      smul_smul, ← pow_succ, Category.assoc]

theorem one_sub_comm {x y : X ⟶ X} (h : x ≫ y = y ≫ x) : (𝟙 X - x) ≫ y = y ≫ (𝟙 X - x) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, h, Category.id_comp, Category.comp_id]

section proj
variable {α : Type} [Fintype α] (s : α → Bool) (op : α → (X ⟶ X)) (N : ℕ)

noncomputable def fac (u : α) : X ⟶ X := if s u then pw (op u) N else 𝟙 X - pw (op u) N

noncomputable def proj : X ⟶ X := listComposition ((Finset.univ : Finset α).toList.map (fac s op N))

variable {s op N}

theorem fac_comm (hc : ∀ u v, op u ≫ op v = op v ≫ op u) (u v : α) :
    fac s op N u ≫ fac s op N v = fac s op N v ≫ fac s op N u := by
  have h1 : pw (op u) N ≫ op v = op v ≫ pw (op u) N := pw_comp_comm_of_comm₂ (hc u v) N
  have h2 : pw (op v) N ≫ pw (op u) N = pw (op u) N ≫ pw (op v) N := pw_comp_comm_of_comm₂ h1.symm N
  unfold fac
  by_cases hu : s u = true <;> by_cases hv : s v = true <;> simp only [hu, hv, if_true, Bool.false_eq_true, if_false]
  · exact h2.symm
  · exact (one_sub_comm h2).symm
  · exact one_sub_comm h2.symm
  · rw [one_sub_comm (one_sub_comm h2.symm).symm]

theorem proj_comm (o : X ⟶ X) (h : ∀ u, op u ≫ o = o ≫ op u) : proj s op N ≫ o = o ≫ proj s op N := by
  refine lprod_comm o _ fun a ha => ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
  have h1 : pw (op u) N ≫ o = o ≫ pw (op u) N := pw_comp_comm_of_comm₂ (h u) N
  unfold fac
  by_cases hu : s u = true <;> simp only [hu, if_true, Bool.false_eq_true, if_false]
  · exact h1
  · exact one_sub_comm h1

theorem proj_conj (hc : ∀ u v, op u ≫ op v = op v ≫ op u) (g : X ⟶ X) (σ : Equiv.Perm α)
    (hs : ∀ u, s (σ u) = s u) (t : α → R) (ht : ∀ u, t u ^ N = 1) (h : ∀ u, g ≫ op (σ u) = t u • (op u ≫ g)) :
    g ≫ proj s op N = proj s op N ≫ g := by
  have hf : ∀ u, g ≫ fac s op N (σ u) = fac s op N u ≫ g := by
    intro u
    have hp : g ≫ pw (op (σ u)) N = pw (op u) N ≫ g := by rw [compPow_comm_of_smul_comm g _ _ (t u) (h u) N, ht u, one_smul]
    unfold fac
    rw [hs u]
    by_cases hu : s u = true <;> simp only [hu, if_true, Bool.false_eq_true, if_false]
    · exact hp
    · rw [Preadditive.comp_sub, Preadditive.sub_comp, hp, Category.id_comp, Category.comp_id]
  let S : Set (X ⟶ X) := Set.range (fac s op N)
  have hS : ∀ a ∈ S, ∀ b ∈ S, a ≫ b = b ≫ a := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact fac_comm hc u v
  have hperm : (((Finset.univ : Finset α).toList.map σ).map (fac s op N)).Perm
      ((Finset.univ : Finset α).toList.map (fac s op N)) := by
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun a => ?_)
    · exact (Finset.nodup_toList _).map σ.injective
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨σ.symm a, by simp⟩⟩
  have e1 : proj s op N = listComposition ((((Finset.univ : Finset α).toList.map σ).map (fac s op N))) :=
    (listComposition_perm S hS hperm (by simp [S])).symm
  calc g ≫ proj s op N = g ≫ listComposition ((((Finset.univ : Finset α).toList.map σ).map (fac s op N))) := by rw [← e1]
    _ = listComposition ((Finset.univ : Finset α).toList.map (fac s op N)) ≫ g := by
      refine listComposition_conj g _ _ ?_
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun u _ => hf u
    _ = proj s op N ≫ g := rfl

theorem proj_mem (S : (X ⟶ X) → Prop) (h1 : S (𝟙 X)) (hc : ∀ a b, S a → S b → S (a ≫ b))
    (hs : ∀ a b, S a → S b → S (a - b)) (hop : ∀ u, S (op u)) : S (proj s op N) := by
  have hpw : ∀ u r, S (pw (op u) r) := by
    intro u r; induction r with
    | zero => exact h1
    | succ r ih => exact hc _ _ ih (hop u)
  refine lprod_mem S h1 hc _ fun a ha => ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
  unfold fac
  by_cases hu : s u = true <;> simp only [hu, if_true, Bool.false_eq_true, if_false]
  · exact hpw u N
  · exact hs _ _ h1 (hpw u N)

end proj
end ArtinGaloisProofs.ResCorHomologicalComparison

import Gln.ArtinConjecture.AllFields.Chains.Cuts.PiecesAndFaces
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Cut
variable {K : Type} [Field K] {N m i j n : ℕ} {F E : CoordSubspace K N} {γ : GeneralLinearOver K N} {v : FibreVertex₂ K N} {s t : List (FibreVertex₂ K N)}

def pre (γ : GeneralLinearOver K N) : CoordSubspace K N ≃o CoordSubspace K N := (Submodule.orderIsoMapComap (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv).symm
def rk (F : CoordSubspace K N) : ℕ := Module.finrank K F

theorem move_eq : CoordSubspace.move γ F = (pre γ).symm F := rfl

@[simp] theorem rk_pre : rk (pre γ F) = rk F := by
  obtain ⟨F, rfl⟩ := (pre γ).symm.surjective F
  rw [OrderIso.apply_symm_apply]; exact ((Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv.finrank_map_eq F).symm

theorem rk_le (F : CoordSubspace K N) : rk F ≤ N := (Submodule.finrank_le F).trans (by simp)
theorem mem_par : γ ∈ par F ↔ pre γ F = F := (pre γ).symm_apply_eq.trans eq_comm

theorem mem_smul : (F, i) ∈ (γ • v).fl ↔ (pre γ F, i) ∈ v.fl :=
  Set.mem_image_equiv (f := (pre γ).symm.toEquiv.prodCongr (.refl ℕ)) (S := v.fl) (x := (F, i))

theorem mem_smul' {v : SubspaceFlagVertex K N} : F ∈ (γ • v).fl ↔ pre γ F ∈ v.fl := Set.mem_image_equiv (f := (pre γ).symm.toEquiv) (S := v.fl) (x := F)

theorem shares_smul : Shares (s.map (γ • ·)) (F, i) ↔ Shares s (pre γ F, i) := by simp only [Shares, List.forall_mem_map, mem_smul]
theorem shares_smul' {s : List (SubspaceFlagVertex K N)} : Shares (s.map (γ • ·)) F ↔ Shares s (pre γ F) := by simp only [Shares, List.forall_mem_map, mem_smul']

theorem shares_anti {G L : Type} [Preorder L] {s t : List (Vx G L)} (l : t ⊆ s) {x} (h : Shares s x) : Shares t x := fun v m => h v (l m)
theorem shares_append {G L : Type} [Preorder L] {s t : List (Vx G L)} {x} : Shares (s ++ t) x ↔ Shares s x ∧ Shares t x := List.forall_mem_append

theorem valid_fib : (fib K N m).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  admissibleAnti₂ _ _ l h i a b := (h i a b).imp fun _ => shares_anti l
  bd_anti _ _ l := Exists.imp fun _ => Or.imp (.imp_right (shares_anti l)) (.imp_right (shares_anti l))
  admissibleAct γ _ h i a b := ((pre γ).surjective.exists.1 (h i a b)).imp fun _ => shares_smul.2
  bd_act γ _ h := ((pre γ).surjective.exists.1 h).imp fun _ k => by simpa [fib, shares_smul] using k

theorem valid_tits : (tits K N).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  admissibleAnti₂ _ _ _ := id
  bd_anti _ _ l := Exists.imp fun _ => And.imp_right (.imp_right (shares_anti l))
  admissibleAct _ _ := id
  bd_act γ _ h := ((pre γ).surjective.exists.1 h).imp fun _ k => by simpa [tits, shares_smul'] using k

theorem pre_eq (γ : par F) : pre γ.1 E = F ↔ E = F := (pre γ.1).injective.eq_iff' (mem_par.1 γ.2)

theorem valid_cut : (cut m F i).Valid where
  __ := Fn.valid_res (valid_fib (m := m)) (par F)
  admissibleAnti₂ _ _ l := And.imp (valid_fib.admissibleAnti₂ l) (shares_anti l)
  bd_anti _ _ l := Exists.imp fun _ => And.imp_left (shares_anti l)
  admissibleAct γ s h := ⟨valid_fib.admissibleAct γ.1 s h.1, shares_smul.2 (by rw [mem_par.1 γ.2]; exact h.2)⟩
  bd_act γ s := by
    rintro ⟨⟨E, j⟩, h, k⟩; obtain ⟨E, rfl⟩ := (pre γ.1).surjective E
    exact ⟨_, shares_smul.2 h, by simpa [pre_eq] using k⟩

theorem piece_cut : Piece (fib K N m) (cut m F i) := by
  refine ⟨valid_cut, fun _ => rfl, fun γ t o b => mem_par.2 (by_contra fun k => b ?_)⟩
  obtain ⟨E, rfl⟩ := (pre γ).surjective F
  refine ⟨_, shares_smul.2 o.2, by simp, ?_, ?_, ?_⟩ <;> refine fun e => k ?_ <;> have e := (Prod.mk.inj e).1
  · simp [e]
  · exact congrArg _ e.symm
  · simp [e]

theorem per_cut {Δ c} (h : (fib K N m).IsPer Δ n c) (F : CoordSubspace K N) (i) : (cut m F i).IsPer (Δ.subgroupOf (par F)) n ((cut m F i).keep c) :=
  piece_cut.per valid_fib (per_ab h)

theorem cut_admissible_of_not_boundary (lo : 0 < i) (hi : i < m) (t) (o : (fib K N m).ok t) (b : ¬ (cut m F i).bd t) : (cut m F i).ok t := by
  obtain ⟨E, h⟩ := o i lo hi
  obtain rfl : E = F := by_contra fun k => b ⟨_, h, by simp [k, lo.ne', hi.ne]⟩
  exact ⟨o, h⟩

theorem cut_bd (lo : 0 < i) (hi : i < m) (t) : (fib K N m).bd t → (cut m F i).bd t := by
  rintro ⟨E, ⟨a, h⟩ | ⟨a, h⟩⟩ <;> exact ⟨_, h, by grind⟩

end ArtinAllFields.Ch.Cut

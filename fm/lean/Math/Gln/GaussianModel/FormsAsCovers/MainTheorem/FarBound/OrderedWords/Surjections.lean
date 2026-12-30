import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Field Hall CategoryTheory Limits RamanujanBound

attribute [-simp] End.mul_def End.one_def
attribute [local instance] Abelian.hasFiniteBiproducts

variable {B D : Type} [Ring B] [SmallCategory D] [Abelian D] [Length D] {X : D}

theorem size_add_le (x y : End X) : size (x + y) ≤ size x + size y := rank_add_le ..

theorem size_mul_le' (x y : End X) : size (x * y) ≤ size y := rank_comp_le_left ..

theorem sub_le_of_onto (α β : B →+* End X) (ψ : End X) (o u d : B) : size (β u) - size (β (u * (1 - d * o))) ≤ size (α u) - size (α (u * (1 - d * o))) +
    (size (β o) - size (β o * ψ)) + size (β (u * d * o) * ψ - ψ * α (u * d * o)) + size (β (u * (1 - d * o)) * ψ - ψ * α (u * (1 - d * o))) := by
  have piece (γ : B →+* End X) : size (γ u) - size (γ (u * (1 - d * o))) = RamanujanBound.rank (act γ (u * d * o) ≫ cokernel.π (act γ (u * (1 - d * o)))) := by
    have e : act γ (u * d * o) = act γ u - act γ (u * (1 - d * o)) := by rw [← map_sub]; noncomm_ring
    rw [e, Preadditive.sub_comp, cokernel.condition, sub_zero, sub_eq_iff_eq_add']
    refine .trans (le_antisymm (by simpa only [biprod.inr_desc] using! rank_comp_le_right biprod.inr (biprod.desc (act γ (u * (1 - d * o))) (act γ u))) ?_) (rank_desc ..)
    exact le_of_eq_of_le (congrArg _ (by ext <;> simp only [biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, act_comp, Category.id_comp]; rfl)) (rank_comp_le_right (biprod.desc (act γ (1 - d * o)) (𝟙 _)) (act γ u))
  rw [piece, piece]
  generalize u * (1 - d * o) = c
  have a := rank_frobenius ψ.asHom (act β o) (act β (u * d) ≫ cokernel.π (act β c))
  have b := rank_add_le (act α (u * d * o) ≫ ψ.asHom ≫ cokernel.π (act β c)) ((ψ.asHom ≫ act β (u * d * o) - act α (u * d * o) ≫ ψ.asHom) ≫ cokernel.π (act β c))
  grw [rank_comp_le_left (_ - _)] at b
  have e := rank_comp_le_left (ψ.asHom ≫ act β c - act α c ≫ ψ.asHom) (cokernel.π (act β c))
  have f := rank_frobenius biprod.inl (biprod.desc (act α c) (act α (u * d * o))) (ψ.asHom ≫ cokernel.π (act β c))
  have g := rank_comp_le_right biprod.inr (biprod.desc (act α c) (act α (u * d * o)) ≫ ψ.asHom ≫ cokernel.π (act β c))
  simp only [Preadditive.sub_comp, Category.assoc, cokernel.condition, comp_zero, zero_sub, rank_neg, add_sub_cancel, act_comp_assoc, biprod.inl_desc,
    biprod.inl_desc_assoc, biprod.inr_desc_assoc, rank_desc] at a b e f g
  change _ ≤ _ + (RamanujanBound.rank (act β o) - RamanujanBound.rank (ψ.asHom ≫ act β o)) + RamanujanBound.rank (ψ.asHom ≫ act β _ - act α _ ≫ ψ.asHom) + RamanujanBound.rank (ψ.asHom ≫ act β c - act α c ≫ ψ.asHom)
  linarith

theorem exists_onto (α β : B →+* End X) {o : B} (idem : β (o * o) = β o)
    (units : ∀ (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (s : Finset B), ∃ e : μ → μ → B, ∀ γ ∈ ({α, β} : Set _),
      IsUnits (fun i j => γ (e i j)) ∧ ∀ b ∈ s, ∀ i j, Commute (γ b) (γ (e i j)))
    (dom : ∀ u d, size (β u) - size (β (u * (1 - d * o))) ≤ size (α u) - size (α (u * (1 - d * o)))) (idem' : α (o * o) = α o) :
    ∃ (F : Hall.Extension.{1} ℤ D) (φ : End (F.J.obj X)), (∀ b, φ * mapAction α F.J.toFunctor b = mapAction β F.J.toFunctor b * φ) ∧
      size (mapAction β F.J.toFunctor o) ≤ size (mapAction β F.J.toFunctor o * φ) := by
  classical
  obtain ⟨_, _, h⟩ := exists_genericMap_int α β
  obtain ⟨F, φ, h⟩ := h.exists_self
  refine ⟨F, φ, h.comm, (h.le_rank (𝟙 _) (act β o) fun {ι κ} _ _ a b => ((rank_map F.J.toFunctor (act β o)).trans (one_mul _)).trans_le ?_).trans (rank_comp_le_right ..)⟩
  let M : Matrix (Option κ) ι B := .of fun j i => j.elim (o * a i) (b · i)
  obtain ⟨e, he⟩ := units (Option (ι ⊕ κ)) (insert o (Finset.univ.image fun p : _ × _ => M p.1 p.2))
  let s : ι ↪ Option (ι ⊕ κ) := .trans .inl .some
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ i, ∑ j, e (some (.inr j)) (s i) * b j i := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ i, e none (s i) * M none i := ⟨_, rfl⟩
  have key (γ) (m : γ ∈ ({α, β} : Set _)) (idem : γ (o * o) = γ o) : RamanujanBound.rank (act γ o) - RamanujanBound.rank (solved γ a b ≫ act γ o) =
      Fintype.card (Option (ι ⊕ κ)) * (size (γ (e none none * o + r + c)) - size (γ ((e none none * o + r + c) * (1 - e none none * o)))) := by
    obtain ⟨u, comm⟩ := he γ m
    have cM (k l j i) := comm (M j i) (by simp) k l
    have co := comm o (by simp)
    have p := rank_mat_eq (.id (End X)) u.mul u.sum s (.optionMap .inr) (M.map γ) cM
    have q := rank_mat_eq (.id (End X)) u.mul u.sum s (.trans .inr .some) (b.map γ) fun k l j => cM k l (some j)
    have t := rank_mat_eq (.id (End X)) u.mul u.sum (.punit none) (.punit none) (.of fun _ _ : Unit => γ o) fun k l _ _ => co k l
    rw [show mat (.id (End X)) (.of fun _ _ : Unit => γ o) = (biproductUniqueIso fun _ : Unit => X).hom ≫ act γ o ≫ (biproductUniqueIso fun _ : Unit => X).inv from
      biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => by simp [mat]; rfl, rank_epi_comp, rank_comp_mono] at t
    have solve := rank_solved γ (o * a ·) b
    have pull : biproduct.desc (fun i => act γ (o * a i)) = biproduct.desc (fun i => act γ (a i)) ≫ act γ o := by ext; simp
    rw [show solved γ (o * a ·) b = solved γ a b ≫ act γ o by rw [solved, solved, Category.assoc]; exact congrArg _ pull] at solve
    have c₁ : γ c * γ (e none none) = 0 := by simp [hc, Finset.sum_mul, (show Commute (γ (b _ _)) _ from cM none none (some _) _).right_comm, u.mul, s]
    have r₁ : γ r * γ (e none none) = 0 := by simp [hr, Finset.sum_mul, (cM none none none _).right_comm, u.mul, s]
    have c₂ : γ (e none none) * γ c = 0 := by simp [hc, Finset.mul_sum, u.mul']
    have r₂ : γ (e none none) * γ r = γ r := by simp [hr, Finset.mul_sum, u.mul']
    have r₃ : γ o * γ r = γ r := by simp [hr, Finset.mul_sum, (co _ _).left_comm, M, ← mul_assoc (γ o) (γ o), ← γ.map_mul o o, idem]
    have sum : size (γ (e none none * o + r + c)) = size (γ (e none none) * γ o) + size (γ c) := by
      refine le_antisymm ?_ ?_
      · grw [map_add, size_add_le, ← size_mul_le (γ (e none none) * γ o) (1 + γ r)]; simp [mul_add, mul_assoc, r₂, r₃]
      · have := size_frobenius (1 - γ (e none none)) (γ (e none none * o + r + c)) (γ (e none none))
        simpa [mul_add, add_mul, sub_mul, c₁, r₁, c₂, r₂, u.mul', (co _ _).right_comm, u.mul, show size (0 : End X) = 0 from RamanujanBound.rank_zero] using this
    have rest : γ ((e none none * o + r + c) * (1 - e none none * o)) = γ r + γ c := by
      simp only [map_mul, map_add, map_sub, map_one, mul_sub, mul_one, ← mul_assoc, add_mul _ _ (γ (e none none)), c₁, r₁, add_zero, (co _ _).right_comm, u.mul, ite_true]
      rw [mul_assoc, ← γ.map_mul o o, idem]; abel
    rw [sum, rest, solve, t, show RamanujanBound.rank (mat γ b) = _ from q, show RamanujanBound.rank (mat γ _) = _ from p]
    simp only [show ∀ w, RamanujanBound.rank (act (.id (End X)) w) = size w from fun _ => rfl]
    simp [hc, hr, M, Finset.sum_add_distrib, Function.Embedding.punit]; ring
  have := mul_le_mul_of_nonneg_left (dom (e none none * o + r + c) (e none none)) (Fintype.card (Option (ι ⊕ κ))).cast_nonneg
  rw [← key α (by simp) idem', ← key β (by simp) idem] at this
  have f := rank_frobenius (solved α a b) (𝟙 _) (act α o)
  simp only [Category.id_comp, Category.comp_id, rank_id, rank_of_epi (cokernel.π _), len_cokernel] at f ⊢
  linarith

end FormsAsCovers.Summit.Far.Orders

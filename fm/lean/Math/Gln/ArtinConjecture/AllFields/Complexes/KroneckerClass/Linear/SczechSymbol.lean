import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.SubspaceLattice
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (Af Pl idem cob prism)
open Set Matrix
variable {E J J' A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [CommRing A] {n : ℕ}
  (P : Set (Pl E)) (χ : Eˣ →* A)

theorem symbol_val (m : Set (J → Af E) → A) (γ : GL J E) (U) : symbol P χ m γ.val U = χ γ.det * m (act P γ '' U) := by
  rw [symbol, dif_pos γ.isUnit, IsUnit.unit_of_val_units]

theorem pair_comp (o : J' ≃ J) (f : J → E) (y) : pair (f ∘ o) (y ∘ o) = pair f y := o.sum_comp fun i => algebraMap E _ (f i) * y i

theorem symbol_comp (o : J' ≃ J) (m : Set (J' → Af E) → A) (ξ : Matrix J J E) (U) :
    symbol P χ (fun U => m ((· ∘ o) '' U)) ξ U = symbol P χ m (ξ.submatrix o o) ((· ∘ o) '' U) := by
  by_cases h : IsUnit ξ
  swap
  · rw [symbol, dif_neg h, symbol, dif_neg (by simpa)]
  obtain ⟨γ, rfl⟩ := h
  let δ : GL J' E := Units.map (reindexAlgEquiv E E o.symm).toMonoidHom γ
  have d : GeneralLinearGroup.det γ = δ.det := Units.ext (det_submatrix_equiv_self o γ.val).symm
  have a (y) : act P γ y ∘ o = act P δ (y ∘ o) := funext fun i => ext_idem P
    (by rw [Function.comp, act_x, act_x, ← pair_comp o]; rfl) (by rw [Function.comp, act_l, act_l, ← pair_comp o]; rfl)
  refine .trans ?_ (symbol_val P χ m δ _).symm
  simp only [symbol_val, d, image_image, a]

theorem general_comp (o : J' ≃ J) (Ξ : Set (J → E)) : MapsTo (· ∘ o) (general P Ξ) (general P ((· ∘ o) '' Ξ)) := fun y h => by
  simp only [general, mem_setOf, forall_subset_image_iff, forall_mem_image, (o.bijective.comp_right (γ := E)).2.exists, pair_comp,
    comp_equiv_dotProduct_comp_equiv]
  exact ⟨h.1, fun T s ⟨f, f0, k⟩ => h.2 T s ⟨f, fun e => f0 (by simp [e]), k⟩⟩

variable {P χ} {μ : Set (Af E) → A}

theorem sczechCocycle_rel (h : IsSczechRelation P χ μ) (o : Fin n ≃ J) : ∃ m : Set (J → Af E) → A, IsPow P μ m ∧
    ∀ (ξ : Fin (n + 1) → J → E) U, IsTest (general P (range ξ)) U →
      ∑ i : Fin (n + 1), (-1) ^ i.1 * symbol P χ m (.of fun j => ξ (i.succAbove (o.symm j))) U = 0 := by
  obtain ⟨m, pow, rel⟩ := h.rel n
  let e : (J → Af E) ≃ₜ (Fin n → Af E) := (Homeomorph.piCongrLeft (Y := fun _ => Af E) o).symm
  refine ⟨fun U => m ((· ∘ o) '' U), ⟨pow.dist.image e fun y hy i _ => hy (o i) trivial, fun U u => ?_⟩, fun ξ U u => ?_⟩
  · rw [← o.prod_comp, ← pow.pi _ fun i => u (o i)]
    refine congrArg m (Set.ext (e.surjective.forall.2 fun y => e.injective.mem_set_image.trans o.surjective.forall))
  · refine .trans (Finset.sum_congr rfl fun i _ => ?_) (rel ((· ∘ o) ∘ ξ) ((· ∘ o) '' U) (u.image e (by rw [range_comp]; exact general_comp P o _)))
    rw [symbol_comp]
    congr 2
    ext; simp

theorem exists_cube [Nonempty J] (h : IsSczechRelation P χ μ) (o : Fin n ≃ J) : ∃ c, (lin J P χ).IsCocycle (Fintype.card J) c ∧ IsPow P μ (cube o c) := by
  obtain ⟨m, pow, rel⟩ := sczechCocycle_rel h o
  obtain ⟨σ, val, len⟩ : ∃ σ : List (J → E) → Set (J → Af E) → A, (∀ ξ, σ (.ofFn ξ) = symbol P χ m (.of fun j => ξ (o.symm j))) ∧
      ∀ t : List _, t.length ≠ n → σ t = 0 :=
    ⟨Function.extend List.ofFn (fun ξ => symbol P χ m (.of fun j => ξ (o.symm j))) 0, fun _ => List.ofFn_injective.extend_apply ..,
      fun t l => Function.extend_apply' _ _ _ fun ⟨ξ, e⟩ => l (by simp [← e])⟩
  have row (γ : GL J E) : σ (rows o γ) = fun U => χ γ.det * m (act P γ '' U) := by
    simp only [rows, val, Equiv.apply_symm_apply, ← symbol_val]; rfl
  have alt (t) : σ t = 0 ∨ ∃ γ, t = rows o γ := by
    rcases ne_or_eq t.length n with l | l
    · exact .inl (len t l)
    obtain ⟨ξ, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
    by_cases u : IsUnit (Matrix.of fun j => ξ (o.symm j))
    · exact .inr ⟨u.unit, congrArg _ (funext fun i => congrArg ξ (o.symm_apply_apply i).symm)⟩
    · exact .inl (funext fun U => by rw [val, symbol, dif_neg u]; rfl)
  have sym : (geom J P χ).IsSym σ := by
    refine ⟨fun t => ?_, fun t U u => ?_, fun t l => (alt t).resolve_right fun ⟨γ, e⟩ => l (e ▸ length_rows o γ),
      fun t l => (alt t).resolve_right fun ⟨γ, e⟩ => l (e ▸ iInf_kr_rows_eq_bot o γ)⟩
    · obtain e | ⟨γ, rfl⟩ := alt t
      · rw [e]; exact IsDist.zero
      · rw [row]; exact (pow.dist.image (actHomeo P γ) (mapsTo_iff_image_subset.2 (act_gen P χ o γ inter_subset_right))).const_mul _
    rcases ne_or_eq t.length (n + 1) with l | l
    · exact congrFun (cob_eq_zero fun r _ _ => len r (by omega)) U
    obtain ⟨ξ, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
    rw [ArtinSoluble.Z.K.cob_ofFn]
    simpa [val] using rel ξ U (u.mono (inter_subset_right.trans (by simp only [gen_eq, List.mem_ofFn]; exact subset_rfl)))
  obtain ⟨c, co, has⟩ := (geom J P χ).exists_cocycle (action J P χ) sym fun γ c raw has t U l b u s => by
    obtain ⟨δ, rfl⟩ := exists_rows o l b
    have s' := (compat J P χ).gen γ s
    rw [(compat J P χ).cube_twist γ raw l u s]
    rw [map_rows] at s' ⊢
    rw [has _ _ (length_rows o _) (iInf_kr_rows_eq_bot o _) (Action.test _ γ u) s', row, row]
    change χ γ.det * (χ (δ * γ⁻¹).det * m (act P _ '' (act P γ '' U))) = _
    rw [← mul_assoc, ← map_mul χ, map_mul GeneralLinearGroup.det, map_inv, mul_inv_cancel_comm_assoc]
    simp only [image_image, act_mul, act_inv_act]
  have eq (U) (u : IsTest (univ.pi fun _ => punct P) U) : cube o c U = m U := by
    rw [← cube_rows_one P χ, has _ U (length_rows o 1) (iInf_kr_rows_eq_bot o 1) (u.mono (pi_punct P)) (gen_one P χ o ▸ u.3), row]; simp
  exact ⟨c, co, pow.dist.congr eq, fun U u => (eq _ (.pi u)).trans (pow.pi U u)⟩

end ArtinAllFields.Kron.Lin

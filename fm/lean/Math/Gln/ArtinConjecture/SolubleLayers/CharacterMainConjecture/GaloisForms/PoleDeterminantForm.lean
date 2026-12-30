import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.DeterminantForm
namespace ArtinSoluble.C.Gal.Pole
open Matrix DetForm
variable {A X n k β ι : Type} [CommRing A] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module A X] (e : k ≃ β ⊕ ι)

def fm (B : Matrix β k A) (U : Matrix ι k A) : A := ((fromRows B U).submatrix e id).det

theorem detForm_eq_det_fromRows (B : Matrix β k A) (U) : fm e B U = (fromRows (B.submatrix id e.symm) (U.submatrix id e.symm)).det := by
  rw [fm, ← det_submatrix_equiv_self e.symm]; congr 1; ext (i | i) j <;> simp

theorem detForm_mul_left (C : Matrix β β A) (B : Matrix β k A) (U) : fm e (C * B) U = C.det * fm e B U := by
  rw [detForm_eq_det_fromRows, detForm_eq_det_fromRows, show C.det = (fromBlocks C 0 0 (1 : Matrix ι ι A)).det by simp, ← det_mul, fromBlocks_mul_fromRows]
  simp; rfl

theorem detForm_mul_add (C : Matrix ι β A) (B : Matrix β k A) (U) : fm e B (C * B + U) = fm e B U := by
  rw [detForm_eq_det_fromRows, detForm_eq_det_fromRows]; exact det_add_mul (B.submatrix id e.symm) (U.submatrix id e.symm) C

theorem exists_pres [IsLocalRing A] (D : Matrix n (n ⊕ ι) A) (y : k → RowCokernel D) (hy : Submodule.span A (.range y) = ⊤) :
    ∃ (B : Matrix β k A) (u : Aˣ), (∀ v : k → A, ∑ j, v j • y j = 0 ↔ ∃ a, a ᵥ* B = v) ∧
      ∀ U V, act U (univ D) = act V y → (fromRows D U).det = u * fm e B V := by
  let π := Fintype.linearCombination A y
  have sπ : Function.Surjective π := by rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  obtain ⟨Y, hY⟩ := Module.projective_lifting_property (Submodule.mkQ _) π (Submodule.mkQ_surjective _)
  let φ := D.vecMulLinear.coprod Y
  have hφ (v x) : π v = Submodule.Quotient.mk x ↔ ∃ a, φ (a, v) = x := by
    rw [← hY, LinearMap.comp_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, ← range_vecMulLinear]
    exact exists_congr fun a => eq_sub_iff_add_eq
  clear_value φ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ .id fun x =>
    let ⟨v, h⟩ := sπ (Submodule.Quotient.mk x); let ⟨a, h⟩ := (hφ v x).1 h; ⟨_, h⟩
  have E := ((LinearMap.exact_subtype_ker_map φ).splitSurjectiveEquiv Subtype.val_injective ⟨s, hs⟩).1
  have : Module.Finite A (LinearMap.ker φ) := .of_surjective (.fst A _ _ ∘ₗ E.toLinearMap) (Prod.fst_surjective.comp E.surjective)
  have : Module.Projective A (LinearMap.ker φ) := .of_split (E.symm.toLinearMap ∘ₗ .inl A _ _) (.fst A _ _ ∘ₗ E.toLinearMap) (LinearMap.ext (by simp))
  have : Module.Free A (LinearMap.ker φ) := Module.free_of_flat_of_isLocalRing
  have F : (β → A) ≃ₗ[A] LinearMap.ker φ := .ofFinrankEq _ _ (by have := E.finrank_eq; simp [Fintype.card_congr e] at this ⊢; omega)
  obtain ⟨B, hB⟩ : ∃ B : Matrix β k A, ∀ a, a ᵥ* B = (F a).1.2 :=
    ⟨(LinearMap.toMatrix' (.snd A _ _ ∘ₗ (LinearMap.ker φ).subtype ∘ₗ F.toLinearMap))ᵀ, fun a => by simp [vecMul_transpose]⟩
  have ker (v) : π v = 0 ↔ ∃ a, a ᵥ* B = v := (hφ v 0).trans
    ⟨fun ⟨a, h⟩ => ⟨F.symm ⟨_, h⟩, by simp [hB]⟩, fun ⟨a, h⟩ => ⟨(F a).1.1, by rw [← h, hB]; exact (F a).2⟩⟩
  have re {m : Type} (V : Matrix m k A) : act (V.submatrix id e.symm) (y ∘ e.symm) = act V y := funext fun i => e.symm.sum_comp fun j => V i j • y j
  rw [← e.symm.surjective.range_comp] at hy
  obtain ⟨a, ha⟩ := exists_factor_of_span D (B.submatrix id e.symm) _ ((re B).trans (funext fun i => (ker _).2 ⟨Pi.single i 1, single_one_vecMul ..⟩)) hy
  obtain ⟨G, hG⟩ : ∃ G : RowCokernel (B.submatrix id e.symm) ≃ₗ[A] RowCokernel D, ∀ v, G (Submodule.Quotient.mk v) = ∑ j, v j • y (e.symm j) := by
    refine ⟨Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ (Fintype.linearCombination A (y ∘ e.symm)).quotKerEquivOfSurjective
      (by rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]), fun _ => rfl⟩
    ext v
    rw [← range_vecMulLinear, LinearMap.mem_ker, Fintype.linearCombination_apply, ← e.sum_comp]
    simp only [Function.comp_apply, e.symm_apply_apply]
    exact (exists_congr fun a => e.comp_symm_eq v (a ᵥ* B)).trans (ker (v ∘ e)).symm
  have mp {m : Type} (U : Matrix m _ A) (i) : act U (G.symm.toLinearMap ∘ univ D) i = G.symm (act U (univ D) i) := by simp [act_apply]
  obtain ⟨b, hb⟩ := exists_factor_of_span (B.submatrix id e.symm) D (G.symm.toLinearMap ∘ univ D)
    (funext fun i => by rw [mp, act_univ_self]; exact map_zero _) (top_unique fun x _ => by
      obtain ⟨U, hU⟩ := exists_act_univ D fun _ : Unit => G x
      exact (Submodule.mem_span_range_iff_exists_fun A).2 ⟨U (), (mp U ()).trans (by simp [hU])⟩)
  obtain ⟨u, hu⟩ := exists_unit (α := {x : Matrix ι _ A × Matrix ι k A // act x.1 (univ D) = act x.2 y})
    (v := fun x => (fromRows D x.1.1).det) (w := fun x => fm e B x.1.2)
    ⟨b, fun x => by rw [detForm_eq_det_fromRows]; exact hb _ _ (funext fun i => by rw [mp, x.2, act_univ, G.eq_symm_apply, hG, ← re]; rfl)⟩
    ⟨a, fun x => by rw [detForm_eq_det_fromRows]; exact ha _ _ (x.2.trans (re _).symm)⟩
  exact ⟨B, u, ker, fun U V h => hu ⟨(U, V), h⟩⟩

theorem exists_comb [IsDomain A] {F κ : Type} [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] (f : F →+* κ) (N : Matrix β k A) (v : k → κ)
    (h : ∀ x, N *ᵥ x = 0 → ∑ j, f (algebraMap A F (x j)) * v j = 0) : ∃ a, a ᵥ* N.map (f.comp (algebraMap A F)) = v := by
  let _ := f.toAlgebra
  let M := (N.map (algebraMap A F)).mulVecLin
  have le : LinearMap.ker M ≤ LinearMap.ker (Fintype.linearCombination F v) := fun x hx => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) x
    choose y hy using hd
    have e : algebraMap A F d • x = algebraMap A F ∘ y := by ext; simp [hy, Algebra.smul_def]
    rw [← Submodule.smul_mem_iff _ (IsLocalization.map_units F d).ne_zero, e] at hx ⊢
    exact h y (funext fun i => IsFractionRing.to_map_eq_zero_iff.1 ((RingHom.map_mulVec (algebraMap A F) N y i).trans (congrFun hx i)))
  obtain ⟨g, hg⟩ := ((LinearMap.ker M).liftQ M le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  obtain ⟨G, hG⟩ : ∃ G : (β → F) →ₗ[F] κ, ∀ x, G (M x) = Fintype.linearCombination F v x :=
    ⟨Submodule.liftQ _ _ le ∘ₗ g, fun x => congrArg (Submodule.liftQ _ _ le) (LinearMap.congr_fun hg (Submodule.Quotient.mk x))⟩
  refine ⟨fun i => G fun j => if i = j then 1 else 0, funext fun j => ?_⟩
  have := hG (Pi.single j 1)
  rw [G.pi_apply_eq_sum_univ] at this
  simpa [M, vecMul, dotProduct, Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra] using this
end ArtinSoluble.C.Gal.Pole

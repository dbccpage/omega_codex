import Mathlib
noncomputable section
open Classical Kronecker TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductDeterminants
open Matrix
variable {k : Type} [Field k] [CharZero k]
theorem hom_det {n : Type} [Fintype n] [DecidableEq n] (f : Matrix n n k →* k) (i₀ : n) (A : Matrix n n k) :
    f A = f (diagonal (Pi.mulSingle i₀ A.det)) := by
  let dg : (n → k) →* k := f.comp (diagonalRingHom n k).toMonoidHom
  let g : k →* k := dg.comp (MonoidHom.mulSingle (fun _ : n => k) i₀)
  have nz : ∀ B : Matrix n n k, B.det ≠ 0 → f B ≠ 0 := fun B h =>
    (((isUnit_iff_isUnit_det B).2 h.isUnit).map f).ne_zero
  have sw : ∀ i a, dg (Pi.mulSingle i a) = g a := fun i a => by
    have e : swap k i i₀ * diagonal (Pi.mulSingle i a) = diagonal (Pi.mulSingle i₀ a) * swap k i i₀ := by
      ext x y
      simp only [mul_diagonal, diagonal_mul, swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, Pi.mulSingle_apply, Equiv.swap_apply_def]
      grind
    have u : f (swap k i i₀) ≠ 0 := ((IsUnit.of_mul_eq_one _ (swap_mul_self i i₀)).map f).ne_zero
    have := congrArg f e
    rw [map_mul, map_mul, mul_comm] at this
    exact mul_right_cancel₀ u this
  show f A = g A.det
  refine diagonal_transvection_induction (fun A => f A = g A.det) A (fun D _ => ?_) (fun t => ?_) fun A B a b => by
    rw [map_mul, det_mul, map_mul, a, b]
  · rw [det_diagonal, map_prod]
    show dg D = _
    conv_lhs => rw [← Finset.univ_prod_mulSingle D, map_prod]
    simp only [sw]
  · obtain ⟨i, j, h, c⟩ := t
    rw [TransvectionStruct.det, map_one, TransvectionStruct.toMatrix_mk]
    have e : diagonal (Pi.mulSingle i (2 : k)) * transvection i j c =
        transvection i j c * transvection i j c * diagonal (Pi.mulSingle i (2 : k)) := by
      rw [transvection_mul_transvection_same _ _ h]
      ext x y
      simp only [mul_diagonal, diagonal_mul, transvection, Matrix.add_apply, one_apply, single, of_apply, Pi.mulSingle_apply]
      grind
    have u := nz (diagonal (Pi.mulSingle i (2 : k))) (by simp)
    have v := nz (transvection i j c) (by rw [det_transvection_of_ne _ _ h]; simp)
    have := congrArg f e
    rw [map_mul, map_mul, map_mul, mul_comm] at this
    exact mul_left_cancel₀ v ((mul_right_cancel₀ u this).symm.trans (mul_one _).symm)
theorem pi_det {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (f : (∀ i, Matrix (n i) (n i) k) →* k) (x y : ∀ i, Matrix (n i) (n i) k) (h : ∀ i, (x i).det = (y i).det) : f x = f y := by
  have e : ∀ x, f x = ∏ i, f (Pi.mulSingle i (x i)) := fun x => by
    exact (congrArg f (Finset.noncommProd_mulSingle x)).symm.trans ((Finset.map_noncommProd _ _ _ f).trans (Finset.noncommProd_eq_prod _ _))
  rw [e x, e y]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hom_det (f.comp (MonoidHom.mulSingle (fun i => Matrix (n i) (n i) k) i)) (Classical.arbitrary _)
  exact (this (x i)).trans (by rw [h i]; exact (this (y i)).symm)
variable [IsAlgClosed k]
theorem exists_wedderburn_matrix_factorization {G : Type} [Group G] (U : Subgroup G) [U.Normal] [U.FiniteIndex] {B : Type} [Ring B] [Algebra k B] (τ : G →* B) (h : ∀ g ∈ U, τ g = 1) :
    ∃ (m : ℕ) (e : Fin m → ℕ) (σ : ∀ i, G →* Matrix (Fin (e i)) (Fin (e i)) k) (ψ : (∀ i, Matrix (Fin (e i)) (Fin (e i)) k) →ₐ[k] B),
      (∀ i, NeZero (e i)) ∧ (∀ i, ∀ g ∈ U, σ i g = 1) ∧ (∀ g, ψ (fun i => σ i g) = τ g) ∧ ∀ b, (∀ g, Commute (τ g) b) → ∀ x, Commute (ψ x) b := by
  have : NeZero (Nat.card (G ⧸ U) : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨m, e, he, ⟨φ⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (MonoidAlgebra k (G ⧸ U))
  let τ' : G ⧸ U →* B := QuotientGroup.lift U τ h
  let ω : G →* _ := φ.toMonoidHom.comp ((MonoidAlgebra.of k (G ⧸ U)).comp (QuotientGroup.mk' U))
  refine ⟨m, e, fun i => (Pi.evalMonoidHom _ i).comp ω, (MonoidAlgebra.lift k B _ τ').comp φ.symm.toAlgHom, he, fun i g hg => ?_, fun g => ?_, fun b hb x => ?_⟩
  · have : QuotientGroup.mk' U g = 1 := (QuotientGroup.eq_one_iff g).2 hg
    simp only [ω, MonoidHom.comp_apply, this, map_one]
  · show MonoidAlgebra.lift k B _ τ' (φ.symm (φ (MonoidAlgebra.of k (G ⧸ U) (QuotientGroup.mk' U g)))) = _
    rw [φ.symm_apply_apply, MonoidAlgebra.lift_of]; rfl
  · show Commute (MonoidAlgebra.lift k B _ τ' (φ.symm x)) b
    rw [MonoidAlgebra.lift_apply]
    refine Commute.sum_left _ _ _ fun q _ => Commute.smul_left ?_ _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hb g
theorem prod_det {G : Type} [Group G] (U V : Subgroup G) [U.Normal] [U.FiniteIndex] [V.Normal] [V.FiniteIndex] {d : ℕ}
    (τ τ' : G →* Matrix (Fin d) (Fin d) k) (h : ∀ g ∈ U, τ g = 1) (h' : ∀ g ∈ V, τ' g = 1) (hc : ∀ g g', Commute (τ g) (τ' g'))
    (s s' : Finset G) (c c' : G → k) (a b a' b' : G → G)
    (H : ∀ e e' (σ : G →* Matrix (Fin e) (Fin e) k) (σ' : G →* Matrix (Fin e') (Fin e') k), (∀ g ∈ U, σ g = 1) → (∀ g ∈ V, σ' g = 1) →
      (∑ i ∈ s, c i • σ (a i) ⊗ₖ σ' (b i)).det = (∑ i ∈ s', c' i • σ (a' i) ⊗ₖ σ' (b' i)).det) :
    (∑ i ∈ s, c i • (τ (a i) * τ' (b i))).det = (∑ i ∈ s', c' i • (τ (a' i) * τ' (b' i))).det := by
  obtain ⟨m, e, σ, ψ, h1, h2, h3, h4⟩ := exists_wedderburn_matrix_factorization (k := k) U τ h
  obtain ⟨m', e', σ', ψ', h1', h2', h3', h4'⟩ := exists_wedderburn_matrix_factorization (k := k) V τ' h'
  let L := Algebra.TensorProduct.lift ψ ψ' fun x y => h4 _ (fun g => (h4' _ (fun g' => (hc g g').symm) y).symm) x
  let E := (Algebra.TensorProduct.piRight k k (∀ i, Matrix (Fin (e i)) (Fin (e i)) k) fun j => Matrix (Fin (e' j)) (Fin (e' j)) k).trans
    (AlgEquiv.piCongrRight fun j => (Algebra.TensorProduct.comm k _ _).trans ((Algebra.TensorProduct.piRight k k _ _).trans
      (AlgEquiv.piCongrRight fun i => (Algebra.TensorProduct.comm k _ _).trans (kroneckerAlgEquiv _ _ k))))
  have hE : ∀ x y, E.symm (fun j i => x i ⊗ₖ y j) = x ⊗ₜ y := fun x y => by
    rw [AlgEquiv.symm_apply_eq]; funext j i; simp [E]
  let cu : (∀ q : Fin m × Fin m', Matrix (Fin (e q.1) × Fin (e' q.2)) (Fin (e q.1) × Fin (e' q.2)) k) →*
      ∀ j i, Matrix (Fin (e i) × Fin (e' j)) (Fin (e i) × Fin (e' j)) k := ⟨⟨fun x j i => x (i, j), rfl⟩, fun _ _ => rfl⟩
  have key : ∀ (s : Finset G) (c : G → k) (a b : G → G), L (E.symm (cu fun q => ∑ i ∈ s, c i • σ q.1 (a i) ⊗ₖ σ' q.2 (b i))) =
      ∑ i ∈ s, c i • (τ (a i) * τ' (b i)) := fun s c a b => by
    have : cu (fun q => ∑ i ∈ s, c i • σ q.1 (a i) ⊗ₖ σ' q.2 (b i)) = ∑ x ∈ s, c x • fun j i => σ i (a x) ⊗ₖ σ' j (b x) := by
      funext j i; simp only [Finset.sum_apply, Pi.smul_apply]; rfl
    rw [this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, map_smul, hE (fun i => σ i (a x)) (fun j => σ' j (b x)), Algebra.TensorProduct.lift_tmul, h3, h3']
  rw [← key, ← key]
  exact pi_det (detMonoidHom.comp (L.toMonoidHom.comp (E.symm.toMonoidHom.comp cu))) _ _ fun q => H _ _ _ _ (h2 _) (h2' _)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductDeterminants

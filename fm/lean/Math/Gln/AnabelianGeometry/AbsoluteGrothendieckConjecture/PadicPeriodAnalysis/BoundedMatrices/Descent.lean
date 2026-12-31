import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.MatrixAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecomposition.Main

open Filter Topology

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

section
variable {S : Type} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] {I : Type}

noncomputable def nullColMatrixEntry (i j : I) : nullColMatrix S I →+ S where
  toFun a := a.1 i j
  map_zero' := by simp
  map_add' a b := by simp

theorem nullColMatrixEntry_continuous (i j : I) : Continuous (nullColMatrixEntry (S := S) i j) :=
  AddMonoidHomClass.continuous_of_bound (nullColMatrixEntry i j) 1 (fun a => by
    rw [one_mul]; exact nullColMatrix_norm_entry_le a i j)

theorem nullColMatrix_val_sum_apply {ι : Type} (Q : Finset ι) (f : ι → nullColMatrix S I) (i j : I) :
    (∑ q ∈ Q, f q).1 i j = ∑ q ∈ Q, (f q).1 i j :=
  map_sum (nullColMatrixEntry (S := S) i j) f Q

theorem isMat_map (f : S → S) (hf : ∀ x, ‖f x‖ = ‖x‖) (a : nullColMatrix S I) :
    isNullColMatrix (fun i j => f (a.1 i j)) :=
  isMat_of_bound _ a.1 1 a.2 (fun i j => by rw [hf, one_mul])

theorem map_nullColMatrix_mul_apply (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) (a b : nullColMatrix S I) (i j : I) :
    f ((a * b).1 i j) = ∑' k, f (a.1 i k) * f (b.1 k j) := by
  have hc : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 (fun x => by rw [hf, one_mul])
  have h := (nullColMatrix_hasSum_mul a b i j).map f hc
  simp only [Function.comp_def, map_mul] at h
  exact h.tsum_eq.symm

noncomputable def nullColMatrixMap [NormOneClass S] (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    nullColMatrix S I →+* nullColMatrix S I where
  toFun a := ⟨fun i j => f (a.1 i j), isMat_map f hf a⟩
  map_one' := by
    apply Subtype.ext; funext i j
    show f ((1 : nullColMatrix S I).1 i j) = (1 : nullColMatrix S I).1 i j
    rw [nullColMatrix_val_one]; unfold infiniteIdentityMatrix; split_ifs <;> simp
  map_mul' a b := by
    apply Subtype.ext; funext i j
    show f ((a * b).1 i j) = (_ * _ : nullColMatrix S I).1 i j
    exact (map_nullColMatrix_mul_apply f hf a b i j).trans (congrFun (congrFun (nullColMatrix_val_mul
      (⟨fun i j => f (a.1 i j), isMat_map f hf a⟩ : nullColMatrix S I)
      ⟨fun i j => f (b.1 i j), isMat_map f hf b⟩) i) j).symm
  map_zero' := by
    apply Subtype.ext; funext i j
    show f ((0 : nullColMatrix S I).1 i j) = (0 : nullColMatrix S I).1 i j
    simp
  map_add' a b := by
    apply Subtype.ext; funext i j
    show f ((a + b).1 i j) = (_ + _ : nullColMatrix S I).1 i j
    exact (congrArg f (congrFun (congrFun (nullColMatrix_val_add a b) i) j)).trans
      ((map_add f _ _).trans (congrFun (congrFun (nullColMatrix_val_add
        (⟨fun i j => f (a.1 i j), isMat_map f hf a⟩ : nullColMatrix S I)
        ⟨fun i j => f (b.1 i j), isMat_map f hf b⟩) i) j).symm)

theorem nullColMatrixMap_val [NormOneClass S] (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (a : nullColMatrix S I) : (nullColMatrixMap f hf a).1 = fun i j => f (a.1 i j) := rfl

theorem nullColMatrixMap_norm [NormOneClass S] (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (a : nullColMatrix S I) : ‖nullColMatrixMap f hf a‖ = ‖a‖ := by
  rw [nullColMatrix_norm_eq, nullColMatrix_norm_eq, nullColMatrixMap_val]
  simp only [matrixSupNorm, hf]

noncomputable def nullColMatrixAction [NormOneClass S] (G : Type) [Group G] [MulSemiringAction G S]
    (hiso : ∀ (g : G) (x : S), ‖g • x‖ = ‖x‖) : MulSemiringAction G (nullColMatrix S I) where
  smul g a := nullColMatrixMap (MulSemiringAction.toRingHom G S g) (hiso g) a
  one_smul a := by
    apply Subtype.ext; funext i j
    show (1 : G) • a.1 i j = a.1 i j
    exact one_smul G _
  mul_smul g h a := by
    apply Subtype.ext; funext i j
    show (g * h) • a.1 i j = g • h • a.1 i j
    exact mul_smul g h _
  smul_zero g := map_zero (nullColMatrixMap (MulSemiringAction.toRingHom G S g) (hiso g))
  smul_add g a b := map_add (nullColMatrixMap (MulSemiringAction.toRingHom G S g) (hiso g)) a b
  smul_one g := map_one (nullColMatrixMap (MulSemiringAction.toRingHom G S g) (hiso g))
  smul_mul g a b := map_mul (nullColMatrixMap (MulSemiringAction.toRingHom G S g) (hiso g)) a b

noncomputable def nullColScalarMatrix [NormOneClass S] (α : S) : nullColMatrix S I :=
  ⟨fun i j => α * infiniteIdentityMatrix i j,
    isMat_of_bound _ infiniteIdentityMatrix ‖α‖ isMat_one (fun i j => norm_mul_le _ _)⟩

theorem nullColScalarMatrix_comm [NormOneClass S] (α : S) (g : nullColMatrix S I) :
    g * nullColScalarMatrix α = nullColScalarMatrix α * g := by
  apply Subtype.ext; funext i j
  rw [nullColMatrix_val_mul, nullColMatrix_val_mul]
  unfold tsumMatrixMul
  rw [tsum_eq_single j (fun k hk => by simp [nullColScalarMatrix, infiniteIdentityMatrix, hk]),
    tsum_eq_single i (fun k hk => by simp [nullColScalarMatrix, infiniteIdentityMatrix, Ne.symm hk])]
  simp [nullColScalarMatrix, infiniteIdentityMatrix, mul_comm]

end

theorem nullColNearOneCocycleCoboundary_thm : NullColNearOneCocycleCoboundary := by
  intro G _ _ _ _ _ S _ _ _ _ _ I _ C₁ ε U hiso htr hU hcont hcoc hε hε0 hC
  letI : MulSemiringAction G (nullColMatrix S I) := nullColMatrixAction G hiso
  have hval : ∀ (g : G) (a : nullColMatrix S I), (g • a).1 = fun i j => g • a.1 i j :=
    fun g a => rfl
  let U' : G → nullColMatrix S I := fun σ => ⟨U σ, hU σ⟩
  have hDi := AbsoluteGrothendieck.tate_decomposition_and_descent.2.2.2.1
  obtain ⟨B, hB1, hB2⟩ := hDi G (nullColMatrix S I) C₁ ε U'
    (fun g a => by
      rw [nullColMatrix_norm_eq, nullColMatrix_norm_eq, hval]
      simp only [matrixSupNorm, hiso])
    (by
      intro H hHo hHn
      obtain ⟨α, hαfix, hαC, Q, hQ, hsum⟩ := htr H hHo hHn
      refine ⟨nullColScalarMatrix α, Subring.mem_center_iff.mpr (fun g => nullColScalarMatrix_comm α g),
        ?_, ?_, Q, hQ, ?_⟩
      · intro h hh
        apply Subtype.ext
        rw [hval]; funext i j
        show h • (α * infiniteIdentityMatrix i j) = α * infiniteIdentityMatrix i j
        rw [smul_mul', hαfix h hh]
        unfold infiniteIdentityMatrix; split_ifs <;> simp
      · refine (nullColMatrix_norm_le_of_forall_le _ ‖α‖ (norm_nonneg _) (fun i j => ?_)).trans hαC
        show ‖α * infiniteIdentityMatrix i j‖ ≤ ‖α‖
        unfold infiniteIdentityMatrix; split_ifs <;> simp
      · apply Subtype.ext; funext i j
        rw [nullColMatrix_val_sum_apply, nullColMatrix_val_one]
        have hq : ∀ q : G, (q • nullColScalarMatrix (I := I) α).1 i j = (q • α) * infiniteIdentityMatrix i j := by
          intro q
          show q • (α * infiniteIdentityMatrix i j) = (q • α) * infiniteIdentityMatrix i j
          rw [smul_mul']
          unfold infiniteIdentityMatrix; split_ifs <;> simp
        simp_rw [hq]
        rw [← Finset.sum_mul, hsum, one_mul])
    (continuous_iff_continuousAt.mpr fun σ₀ => Metric.tendsto_nhds.mpr fun δ hδ =>
      (hcont σ₀ δ hδ).mono fun σ hσ => by
        rw [dist_eq_norm, nullColMatrix_norm_eq, nullColMatrix_val_sub]; exact hσ)
    (fun σ τ => by
      apply Subtype.ext
      rw [nullColMatrix_val_mul, hval]
      exact hcoc σ τ)
    (fun σ => by
      rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one]; exact hε σ)
    hε0 hC
  refine ⟨(B : nullColMatrix S I).1, ((B⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).1,
    (B : nullColMatrix S I).2, ((B⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).2, ?_, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val B.mul_inv
    rw [nullColMatrix_val_mul, nullColMatrix_val_one] at h; exact h
  · have h := congrArg Subtype.val B.inv_mul
    rw [nullColMatrix_val_mul, nullColMatrix_val_one] at h; exact h
  · have h := hB1
    rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one] at h; exact h
  · intro σ
    have h := congrArg Subtype.val (hB2 σ)
    rw [nullColMatrix_val_mul, hval] at h; exact h

theorem nullColProjectionDescent_thm : nullColProjectionDescent := by
  intro S _ _ _ _ I _ γ Sm R C₂ C₃ β U hγ hSm hRm hRb hV hC₂ hC₃ hβ hβ' hU hU1
  have hγs : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), RingEquiv.apply_symm_apply]
  let f : nullColMatrix S I →+* nullColMatrix S I := nullColMatrixMap (γ : S →+* S) (fun x => hγ x)
  let g : nullColMatrix S I →+* nullColMatrix S I := nullColMatrixMap (γ.symm : S →+* S) (fun x => hγs x)
  let γM : nullColMatrix S I ≃+* nullColMatrix S I := RingEquiv.ofRingHom f g
    (RingHom.ext fun a => Subtype.ext (by
      funext i j
      show γ (γ.symm (a.1 i j)) = a.1 i j
      simp))
    (RingHom.ext fun a => Subtype.ext (by
      funext i j
      show γ.symm (γ (a.1 i j)) = a.1 i j
      simp))
  have hγM : ∀ a, (γM a).1 = fun i j => γ (a.1 i j) := fun a => rfl
  let Mm : Subring (nullColMatrix S I) :=
    { carrier := {a | ∀ i j, a.1 i j ∈ Sm}
      mul_mem' := by
        intro a b ha hb i j
        exact hSm.mem_of_tendsto (nullColMatrix_hasSum_mul a b i j)
          (Eventually.of_forall fun s => Sm.sum_mem fun k _ => Sm.mul_mem (ha i k) (hb k j))
      one_mem' := by
        intro i j
        show (1 : nullColMatrix S I).1 i j ∈ Sm
        rw [nullColMatrix_val_one]; unfold infiniteIdentityMatrix; split_ifs
        · exact Sm.one_mem
        · exact Sm.zero_mem
      add_mem' := by
        intro a b ha hb i j
        show (a + b).1 i j ∈ Sm
        rw [nullColMatrix_val_add]; exact Sm.add_mem (ha i j) (hb i j)
      zero_mem' := by
        intro i j
        show (0 : nullColMatrix S I).1 i j ∈ Sm
        rw [nullColMatrix_val_zero]; exact Sm.zero_mem
      neg_mem' := by
        intro a ha i j
        show (-a).1 i j ∈ Sm
        rw [nullColMatrix_val_neg]; exact Sm.neg_mem (ha i j) }
  have hMmC : IsClosed (Mm : Set (nullColMatrix S I)) := by
    have : (Mm : Set (nullColMatrix S I)) = ⋂ i, ⋂ j, (nullColMatrixEntry (S := S) i j) ⁻¹' (Sm : Set S) := by
      ext a; simp only [Set.mem_iInter, Set.mem_preimage]; exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      hSm.preimage (nullColMatrixEntry_continuous i j)
  have hC₂0 : 0 ≤ C₂ := le_trans zero_le_one hC₂
  let RM : nullColMatrix S I →+ nullColMatrix S I :=
    { toFun := fun a => ⟨fun i j => R (a.1 i j),
        isMat_of_bound _ a.1 C₂ a.2 (fun i j => hRb _)⟩
      map_zero' := by
        apply Subtype.ext; funext i j
        show R ((0 : nullColMatrix S I).1 i j) = (0 : nullColMatrix S I).1 i j
        exact (congrArg R (congrFun (congrFun (nullColMatrix_val_zero (S := S) (I := I)) i) j)).trans
          ((map_zero R).trans (congrFun (congrFun (nullColMatrix_val_zero (S := S) (I := I)) i) j).symm)
      map_add' := fun a b => by
        apply Subtype.ext; funext i j
        show R ((a + b).1 i j) = (_ + _ : nullColMatrix S I).1 i j
        exact (congrArg R (congrFun (congrFun (nullColMatrix_val_add a b) i) j)).trans
          ((map_add R _ _).trans (congrFun (congrFun (nullColMatrix_val_add
            (⟨fun i j => R (a.1 i j), isMat_of_bound _ a.1 C₂ a.2 (fun i j => hRb _)⟩ :
              nullColMatrix S I)
            ⟨fun i j => R (b.1 i j), isMat_of_bound _ b.1 C₂ b.2 (fun i j => hRb _)⟩) i) j).symm) }
  have hRMv : ∀ a, (RM a).1 = fun i j => R (a.1 i j) := fun a => rfl
  let U' : nullColMatrix S I := ⟨U, hU⟩
  have hDii := AbsoluteGrothendieck.tate_decomposition_and_descent.2.2.2.2
  obtain ⟨X, hX, hXu, Y, hYm, hXY, hY1⟩ := hDii (nullColMatrix S I) γM Mm RM C₂ C₃ β U'
    (fun a => by rw [nullColMatrix_norm_eq, nullColMatrix_norm_eq, hγM]; simp only [matrixSupNorm, hγ])
    hMmC
    (fun a i j => by rw [hRMv]; exact hRm _)
    (fun a => nullColMatrix_norm_le_of_forall_le _ _ (mul_nonneg hC₂0 (norm_nonneg _)) (fun i j => by
      rw [hRMv]
      exact (hRb _).trans (mul_le_mul_of_nonneg_left (nullColMatrix_norm_entry_le a i j) hC₂0)))
    (fun a => by
      choose V hV1 hV2 using fun (ij : I × I) => hV (a.1 ij.1 ij.2)
      have hVm : isNullColMatrix (fun i j => V (i, j)) :=
        isMat_of_bound _ a.1 (C₂ * C₃) a.2 (fun i j => hV2 (i, j))
      let Vt : nullColMatrix S I := ⟨fun i j => V (i, j), hVm⟩
      refine ⟨Vt, ?_, ?_⟩
      · apply Subtype.ext; funext i j
        exact (congrFun (congrFun (nullColMatrix_val_sub a (RM a)) i) j).trans ((hV1 (i, j)).trans
          (congrFun (congrFun (nullColMatrix_val_sub Vt (γM Vt)) i) j).symm)
      · refine nullColMatrix_norm_le_of_forall_le _ _ (mul_nonneg (mul_nonneg hC₂0 (le_trans zero_le_one hC₃))
          (norm_nonneg _)) (fun i j => ?_)
        exact (hV2 (i, j)).trans (mul_le_mul_of_nonneg_left (nullColMatrix_norm_entry_le a i j)
          (mul_nonneg hC₂0 (le_trans zero_le_one hC₃))))
    hC₂ hC₃ hβ hβ'
    (by rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one]; exact hU1)
  obtain ⟨u, hu⟩ := hXu
  have h1X : (1 + X).1 = (infiniteIdentityMatrix : I → I → S) + X.1 := by
    rw [nullColMatrix_val_add, nullColMatrix_val_one]
  refine ⟨X.1, Y.1, X.2, ?_, ⟨((u⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).1,
    ((u⁻¹ : (nullColMatrix S I)ˣ) : nullColMatrix S I).2, ?_, ?_⟩, Y.2, hYm, ?_, ?_⟩
  · rw [← nullColMatrix_norm_eq]; exact hX
  · have h := congrArg Subtype.val u.mul_inv
    rw [nullColMatrix_val_mul, nullColMatrix_val_one, hu, h1X] at h; exact h
  · have h := congrArg Subtype.val u.inv_mul
    rw [nullColMatrix_val_mul, nullColMatrix_val_one, hu, h1X] at h; exact h
  · have h := congrArg Subtype.val hXY
    rw [nullColMatrix_val_mul, nullColMatrix_val_mul, hγM, h1X] at h; exact h
  · have h := hY1
    rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one] at h; exact h

end AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

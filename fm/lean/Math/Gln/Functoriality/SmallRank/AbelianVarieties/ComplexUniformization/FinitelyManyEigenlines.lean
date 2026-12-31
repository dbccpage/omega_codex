import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
open Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace UniformisationClosure
variable {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]
  [Algebra.IsCentral k B] {N : ℕ}

omit [Algebra.IsCentral k B] in
theorem pow_indep (γ : B) (hd : (minpoly k γ).natDegree = N) :
    LinearIndependent k fun j : Fin N => γ ^ (j : ℕ) := by
  have hi : IsIntegral k γ := Algebra.IsIntegral.isIntegral γ
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  let Q : k[X] := ∑ i : Fin N, C (g i) * X ^ (i : ℕ)
  have hco : ∀ i : Fin N, Q.coeff i = g i := by
    intro i
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Fin.val_ne_of_ne hb.symm]
    · simp
  have hQ : Q ≠ 0 := fun h => hj (by rw [← hco j, h, coeff_zero])
  have hdeg : Q.degree < N := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  have h0 : aeval γ Q = 0 := by
    simpa [Q, Algebra.smul_def, map_sum] using hg
  have := minpoly.degree_le_of_ne_zero k γ hQ h0
  rw [degree_eq_natDegree (minpoly.ne_zero hi), hd] at this
  exact absurd hdeg (not_lt.2 this)

variable (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ)

theorem poly_ne (hψ : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (γ : B)
    (hd : (minpoly k γ).natDegree = N) (Q : ℂ[X]) (hQ : Q ≠ 0) (hdeg : Q.natDegree < N) :
    aeval (ψ γ) Q ≠ 0 := by
  let _ : Algebra k ℂ := φ.toAlgebra
  have hi : IsIntegral k γ := Algebra.IsIntegral.isIntegral γ
  have hN : 0 < N := hd ▸ minpoly.natDegree_pos hi
  have : NeZero N := ⟨hN.ne'⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let g : B →ₐ[k] Matrix (Fin N) (Fin N) ℂ :=
    { ψ with
      commutes' := fun a => by
        show ψ _ = _
        rw [hψ a, Matrix.algebraMap_eq_diagonal]
        rfl }
  let Ψ : ℂ ⊗[k] B →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ _) g (fun a b => Algebra.commutes (R := ℂ) a (g b))
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := k) (B := B) ℂ
  have hinj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hli := Module.Flat.linearIndependent_one_tmul (S := ℂ) (pow_indep (k := k) γ hd)
  intro h0
  have hsum : ∑ j : Fin N, Q.coeff j • ((1 : ℂ) ⊗ₜ[k] (γ ^ (j : ℕ))) = 0 := by
    apply hinj
    rw [map_zero, ← h0, map_sum, aeval_eq_sum_range' hdeg]
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact map_pow ψ γ _
  have hz := Fintype.linearIndependent_iff.1 hli _ hsum
  refine hQ (Polynomial.ext fun n => ?_)
  by_cases hn : n < N
  · simpa using hz ⟨n, hn⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem eig_finite [CharZero k] (hψ : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (γ : B)
    (hd : (minpoly k γ).natDegree = N) : ∃ F : Set (Fin N → ℂ), F.Finite ∧
      ∀ (v : Fin N → ℂ) (l : ℂ), v ≠ 0 → ψ γ *ᵥ v = l • v → ∃ e ∈ F, ∃ z : ℂ, v = z • e := by
  have hi : IsIntegral k γ := Algebra.IsIntegral.isIntegral γ
  let P : ℂ[X] := (minpoly k γ).map φ
  have hmon : P.Monic := (minpoly.monic hi).map φ
  have hdP : P.natDegree = N := by rw [natDegree_map, hd]
  have hsep : P.Separable := ((minpoly.irreducible hi).separable).map
  have hAP : aeval (ψ γ) P = 0 := by
    have h1 : ∀ q : k[X], aeval (ψ γ) (q.map φ) = ψ (aeval γ q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
      | monomial n a =>
        simp only [map_monomial, aeval_monomial, map_mul, map_pow, hψ]
        rfl
    rw [h1, minpoly.aeval, map_zero]
  let R : Finset ℂ := P.roots.toFinset
  have hcard : R.card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hdP]
    exact (IsAlgClosed.card_roots_eq_natDegree ..)
  have hev : ∀ μ : R, ∃ e : Fin N → ℂ, e ≠ 0 ∧ ψ γ *ᵥ e = (μ : ℂ) • e := by
    rintro ⟨μ, hμ⟩
    have hr : P.IsRoot μ := (mem_roots hmon.ne_zero).1 (Multiset.mem_toFinset.1 hμ)
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hr
    have hQ0 : Q ≠ 0 := by rintro rfl; exact hmon.ne_zero (by simpa using hQ)
    have hdeg : Q.natDegree < N := by
      have := congrArg natDegree hQ
      rw [natDegree_mul (X_sub_C_ne_zero μ) hQ0, natDegree_X_sub_C, hdP] at this
      omega
    have hne := poly_ne φ ψ hψ γ hd Q hQ0 hdeg
    obtain ⟨w, hw⟩ : ∃ w, aeval (ψ γ) Q *ᵥ w ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Matrix.mulVec_injective (funext fun w => by simpa using hc w))
    refine ⟨_, hw, ?_⟩
    have h1 : aeval (ψ γ) P = (ψ γ - algebraMap ℂ _ μ) * aeval (ψ γ) Q := by
      rw [hQ]; simp
    have h2 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M *ᵥ w) (hAP.symm.trans h1)
    simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    exact (sub_eq_zero.1 h2.symm)
  choose e he0 he using hev
  have hli : LinearIndependent ℂ e := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (ψ γ)) (fun μ : R => (μ : ℂ))
      Subtype.coe_injective e fun μ => ?_
    refine ⟨?_, he0 μ⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa using he μ
  have hN : 0 < N := hd ▸ minpoly.natDegree_pos hi
  have : Nonempty R := by
    apply Finset.Nonempty.to_subtype
    rw [← Finset.card_pos, hcard]; exact hN
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hcard])
  have hb : ∀ i, b i = e i := fun i => by simp [b]
  refine ⟨Set.range e, Set.finite_range e, fun v l hv hl => ?_⟩
  have hs : ∑ i, b.repr v i • e i = v := by
    simp_rw [← hb]; exact b.sum_repr v
  have hz : ∀ i, b.repr v i * ((i : ℂ) - l) = 0 := by
    refine Fintype.linearIndependent_iff.1 hli _ ?_
    have h1 : ψ γ *ᵥ v = ∑ i, (b.repr v i * (i : ℂ)) • e i := by
      have := congrArg (Matrix.mulVecLin (ψ γ)) hs
      simp only [map_sum, map_smul, Matrix.mulVecLin_apply, he, smul_smul] at this
      exact this.symm
    have h2 : ∑ i, (b.repr v i * l) • e i = l • v := by
      conv_rhs => rw [← hs]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, ← h1, hl]
    rw [h2, sub_self]
  obtain ⟨i, hi0⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (hs.symm.trans (by simp [hc]))
  have hli' : (i : ℂ) = l := sub_eq_zero.1 ((mul_eq_zero.1 (hz i)).resolve_left hi0)
  refine ⟨e i, ⟨i, rfl⟩, b.repr v i, ?_⟩
  refine hs.symm.trans (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h))
  have : (j : ℂ) ≠ l := fun h => hj (Subtype.ext (h.trans hli'.symm))
  rw [(mul_eq_zero.1 (hz j)).resolve_right (sub_ne_zero.2 this), zero_smul]

end UniformisationClosure
end UnitaryShimuraModels

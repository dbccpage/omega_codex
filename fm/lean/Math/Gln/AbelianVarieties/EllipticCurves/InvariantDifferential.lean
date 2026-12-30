import Gln.AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open WeierstrassCurve
open scoped Classical
variable {K : Type*} [Field K] {W : WeierstrassCurve K}

lemma exists_logDeriv {F : Type*} [Field F] [Algebra K F] (D : Derivation K F F) :
    ∃ ω : Pt W F →+ F, ∀ P, D (xc P) = ω P * veluGy P ∧ D (yc P) = -ω P * veluGx P := by
  have (P : Pt W F) : ∃ w, (P = 0 → w = 0) ∧ D (xc P) = w * veluGy P ∧ D (yc P) = -w * veluGx P := by
    by_cases h : P = 0
    · exact ⟨0, by simp [h, xc, yc]⟩
    have e := congr(D $(equation h))
    simp only [baseChange_a, map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap,
      smul_eq_mul, nsmul_eq_mul] at e
    have e : D (xc P) * veluGx P = -D (yc P) * veluGy P := by
      simp only [veluGx, veluGy, baseChange_a]
      norm_num at e
      linear_combination -e
    have := veluGx_ne_zero_or_veluGy_ne_zero h
    by_cases h' : veluGy P = 0
    · exact ⟨-D (yc P) / veluGx P, by grind⟩
    · exact ⟨D (xc P) / veluGy P, by grind⟩
  choose ω h0 hx hy using this
  have neg (P : Pt W F) : ω (-P) = -ω P := by
    by_cases h : P = 0
    · simp [h, h0]
    have e := hy (-P)
    have e' := hx (-P)
    rw [xCoord_neg₆, veluGy_neg h] at e'
    simp only [yCoord_neg h, veluGx_neg h, baseChange_a, map_sub, map_neg, Derivation.leibniz,
      D.map_algebraMap, smul_eq_mul] at e
    grind [veluGx_ne_zero_or_veluGy_ne_zero h]
  refine ⟨.mk' ω fun P Q => ?_, fun P => ⟨hx P, hy P⟩⟩
  by_cases hP : P = 0
  · simp [hP, h0]
  by_cases hQ : Q = 0
  · simp [hQ, h0]
  by_cases h : P + Q = 0
  · simp [h, eq_neg_of_add_eq_zero_left h, h0, neg]
  suffices ∀ R ≠ 0, P + Q + R = 0 → ω P + ω Q + ω R = 0 by
    have := this _ (neg_ne_zero.2 h) (add_neg_cancel _)
    grind
  intro R hR h
  obtain ⟨l, n, h₁, h₂, h₃, h₄, h₅⟩ := chord hP hQ hR h
  have e {S T : Pt W F} (hS : S ≠ 0) (hT : T ≠ 0) (h : yc S = l * xc S + n)
      (h' : yc T = l * xc T + n) (e : xc S = xc T) : ω S = ω T := by
    rw [pt_ext hS hT e (by rw [h, h', e])]
  have e₁ := e hP hQ h₁ h₂
  have e₂ := e hQ hR h₂ h₃
  have e₃ := e hR hP h₃ h₁
  have d₁ := congr(D $h₁)
  have d₂ := congr(D $h₂)
  have d₃ := congr(D $h₃)
  have d₄ := congr(D $h₄)
  have d₅ := congr(D $h₅)
  simp only [baseChange_a, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    D.map_algebraMap, smul_eq_mul, nsmul_eq_mul, hx, hy, show D 2 = 0 from D.map_natCast 2] at d₁ d₂ d₃ d₄ d₅
  have c {S : Pt W F} (h : yc S = l * xc S + n) : veluGx S = (xc S - xc P) * (xc S - xc Q) +
      (xc S - xc Q) * (xc S - xc R) + (xc S - xc R) * (xc S - xc P) - l * veluGy S := by
    simp only [veluGx, veluGy]
    grind
  have g₁ := veluGx_ne_zero_or_veluGy_ne_zero hP
  have g₂ := veluGx_ne_zero_or_veluGy_ne_zero hQ
  have g₃ := veluGx_ne_zero_or_veluGy_ne_zero hR
  simp only [c h₁, c h₂, c h₃, veluGy, h₁, h₂, h₃, baseChange_a] at d₁ d₂ d₃ d₄ d₅ g₁ g₂ g₃
  clear h₁ h₂ h₃ h₄ h₅ c hx hy e neg h0
  by_cases a : xc P = xc Q <;> by_cases b : xc Q = xc R <;> by_cases c : xc R = xc P <;> grind

lemma ptMap_nsmul {F L : Type*} [Field F] [Algebra K F] [Field L] [Algebra K L] (f : F →ₐ[K] L)
    (n : ℕ) (P : Pt W F) : ptMap W f (n • P) = n • ptMap W f P := map_nsmul ..

variable {L : Type*} [Field L] [Algebra K L] (p : ℕ) [ExpChar L p]

universe u in
lemma exists_pow_smul_separable (F : Type u) [Field F] [Algebra K F] [Algebra L F]
    [IsScalarTower K L F] [FiniteDimensional L F] (P : Pt W F) :
    ∃ e : ℕ, IsSeparable L (xc (p ^ e • P)) ∧ IsSeparable L (yc (p ^ e • P)) := by
  induction h : Module.finrank L F using Nat.strong_induction_on generalizing F with | _ n ih =>
  by_cases hs : Algebra.IsSeparable L F
  · exact ⟨0, Algebra.IsSeparable.isSeparable L _, Algebra.IsSeparable.isSeparable L _⟩
  obtain ⟨D, z, hz⟩ : ∃ (D : Derivation L F F) (z : F), D z ≠ 0 := by
    by_contra! H
    refine hs ((Algebra.FormallyUnramified.iff_isSeparable L F).1 ⟨⟨fun a b => ?_⟩⟩)
    have : Submodule.span F (Set.range (KaehlerDifferential.D L F)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨z, rfl⟩
      exact (Module.forall_dual_apply_eq_zero_iff F _).1 fun f => H (f.compDer _) z
    rw [KaehlerDifferential.span_range_derivation] at this
    exact ((Submodule.subsingleton_iff F).1 (subsingleton_of_bot_eq_top this.symm)).elim a b
  have hp : (p : F) = 0 := by
    obtain _ | _ := ‹ExpChar L p›
    · exact (hs inferInstance).elim
    · rw [← map_natCast (algebraMap L F), CharP.cast_eq_zero, map_zero]
  let F' : IntermediateField L F :=
    { carrier := {z | D z = 0}
      mul_mem' := by simp +contextual
      add_mem' := by simp +contextual
      algebraMap_mem' := D.map_algebraMap
      inv_mem' := by simp +contextual [D.leibniz_inv] }
  obtain ⟨ω, hω⟩ := exists_logDeriv (W := W) (D.restrictScalars K)
  have := hω (p • P)
  simp only [map_nsmul, nsmul_eq_mul, hp, zero_mul, neg_zero] at this
  obtain ⟨Q, hQ⟩ := mem_range_ptMap (F'.val.restrictScalars K) ⟨⟨_, this.1⟩, rfl⟩ ⟨⟨_, this.2⟩, rfl⟩
  obtain ⟨e, he⟩ := ih _ (h ▸ Submodule.finrank_lt (s := F'.toSubmodule) fun e =>
    hz (show z ∈ F'.toSubmodule from e ▸ trivial)) F' Q rfl
  refine ⟨e + 1, ?_⟩
  rw [pow_succ, mul_smul, ← hQ, ← ptMap_nsmul, xCoord_ptMap, yCoord_ptMap]
  exact ⟨he.1.map F'.val F'.val.injective, he.2.map F'.val F'.val.injective⟩

theorem exists_pow_smul_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (P : Pt W (AlgebraicClosure K))
    (h : ∀ σ : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K,
      ptMap W (σ.restrictScalars K : _ →ₐ[K] _) P = P) :
    ∃ r, xc (ringExpChar K ^ r • P) ∈ (algebraMap L _).range ∧
      yc (ringExpChar K ^ r • P) ∈ (algebraMap L _).range := by
  have := expChar_of_injective_algebraMap (algebraMap K L).injective (ringExpChar K)
  have := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  let F := IntermediateField.adjoin L {xc P, yc P}
  have : FiniteDimensional L F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨Q, hQ⟩ := mem_range_ptMap (F.val.restrictScalars K) (P := P)
    ⟨⟨xc P, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩
    ⟨⟨yc P, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩
  obtain ⟨r, hx, hy⟩ := exists_pow_smul_separable (L := L) (ringExpChar K) F Q
  have key {z : AlgebraicClosure K} (hz : IsSeparable L z)
      (h : ∀ σ : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K, σ z = z) :
      z ∈ (algebraMap L _).range := by
    by_contra H
    obtain ⟨y, hy, e⟩ := (notMem_iff_exists_ne_and_isConjRoot hz (Normal.splits ‹_› z)).1 H
    obtain ⟨σ, rfl⟩ := e.symm.exists_algEquiv
    exact hy (h σ).symm
  have e (σ) := (AddMonoidHom.map_nsmul _ (ringExpChar K ^ r) P).trans (congrArg _ (h σ))
  refine ⟨r, key ?_ fun σ => (xCoord_ptMap ..).symm.trans (congrArg xc (e σ)),
    key ?_ fun σ => (yCoord_ptMap ..).symm.trans (congrArg yc (e σ))⟩
  · rw [← hQ, ← ptMap_nsmul, xCoord_ptMap]
    exact hx.map F.val F.val.injective
  · rw [← hQ, ← ptMap_nsmul, yCoord_ptMap]
    exact hy.map F.val F.val.injective

end Map

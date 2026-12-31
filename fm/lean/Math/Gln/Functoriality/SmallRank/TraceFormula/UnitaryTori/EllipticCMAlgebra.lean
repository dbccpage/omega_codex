import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CMNormProperness
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
section
open scoped NumberField TensorProduct Matrix ComplexConjugate Classical
open NumberField Polynomial Matrix UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
section
variable {R : Type} [CommRing R] [Algebra E R] [FiniteDimensional E R] (ι : R →ₐ[E] 𝔅) (hι : Function.Injective ι)
include hι
theorem exists_eigenvector_of_embedding (hN : 0 < N) (g : R) (i : A.I) (σ : R →+* ℂ) (hσ : σ.comp (algebraMap E R) = A.φ i) :
    ∃ v ≠ 0, A.ψ i (ι g) *ᵥ v = σ g • v := by
  let _ := (A.φ i).toAlgebra
  have := A.simple
  obtain ⟨Ψ, hΨ⟩ := exPsi A hN i
  let χ : ℂ ⊗[E] R →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id _ _) ⟨σ, RingHom.congr_fun hσ⟩ fun _ _ => .all _ _
  let j := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) ι
  have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) ι.toLinearMap hι
  let u : ℂ ⊗[E] R := 1 ⊗ₜ g - algebraMap _ _ (σ g)
  obtain ⟨w, hw, w0⟩ : ∃ w, u * w = 0 ∧ w ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℂ u)).1
      ((injective_iff_map_eq_zero _).2 h) 1
    have := congrArg χ hx
    simp [u, χ] at this
  have h1 : Ψ (j w) ≠ 0 := fun h => w0 (hj (Ψ.injective (by simpa using h)))
  have h2 : A.ψ i (ι g) * Ψ (j w) = σ g • Ψ (j w) := by
    have := congrArg (fun x => Ψ (j x)) hw
    simp only [u, map_mul, map_sub, sub_mul, map_zero, sub_eq_zero, ← Algebra.smul_def, map_smul] at this
    rw [← this, ← hΨ]; rfl
  obtain ⟨v, hv⟩ : ∃ v, Ψ (j w) *ᵥ v ≠ 0 := by
    by_contra! h
    exact h1 (toLin'.injective (LinearMap.ext fun v => by simpa using h v))
  exact ⟨_, hv, by rw [mulVec_mulVec, h2, smul_mulVec]⟩
end
section
variable (γ : 𝔅)
theorem mp_ne : minpoly E γ ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
instance fdA : FiniteDimensional E (AdjoinRoot (minpoly E γ)) := (AdjoinRoot.powerBasis (mp_ne γ)).finite
def i0 : AdjoinRoot (minpoly E γ) →ₐ[E] 𝔅 := Ideal.Quotient.liftₐ _ (aeval γ) fun a ha => by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
  simp
theorem i0_mk (x : E[X]) : i0 γ (AdjoinRoot.mk _ x) = aeval γ x := rfl
theorem i0_root : i0 γ (AdjoinRoot.root (minpoly E γ)) = γ := aeval_X _
theorem i0_inj : Function.Injective (i0 (E := E) γ) := (injective_iff_map_eq_zero _).2 fun y hy => by
  obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
  exact AdjoinRoot.mk_eq_zero.2 (minpoly.dvd E γ hy)
end
variable {γ : 𝔅ˣ}
theorem eig_root (hN : 0 < N) (i : A.I) {z : ℂ} (hz : eval₂ (A.φ i) z (minpoly E γ.val) = 0) :
    ∃ v ≠ 0, A.ψ i γ.val *ᵥ v = z • v := by
  obtain ⟨v, v0, hv⟩ := exists_eigenvector_of_embedding A (i0 γ.val) (i0_inj _) hN (AdjoinRoot.root _) i (AdjoinRoot.lift (A.φ i) z hz)
    (RingHom.ext fun a => AdjoinRoot.lift_of hz)
  rw [i0_root, AdjoinRoot.lift_root] at hv
  exact ⟨v, v0, hv⟩
theorem exDiag (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) (i : A.I) : ∃ (d : Fin N → ℂ) (V : GL (Fin N) ℂ),
    Function.Injective d ∧ A.ψ i γ.val * V.val = V.val * diagonal d := by
  have sep : ((minpoly E γ.val).map (A.φ i)).Separable := hr.1.map
  have nd := nodup_roots sep
  have cr : Multiset.card ((minpoly E γ.val).map (A.φ i)).roots = N := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_map, hr.2]
  let e := (Finset.equivFinOfCardEq ((Multiset.toFinset_card_of_nodup nd).trans cr)).symm
  have hz : ∀ a, eval₂ (A.φ i) (e a).1 (minpoly E γ.val) = 0 := fun a => by
    rw [← eval_map]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 (e a).2)
  choose v v0 hv using fun a => eig_root A hN i (hz a)
  have dinj : Function.Injective fun a => (e a).1 := fun a b h => e.injective (Subtype.ext h)
  have li := Module.End.eigenvectors_linearIndependent' (toLin' (A.ψ i γ.val)) _ dinj v fun a =>
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv a), v0 a⟩
  have u : IsUnit (of v)ᵀ := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨_, u.unit, dinj, ?_⟩
  ext a b
  rw [mul_diagonal, mul_comm]
  exact congrFun (hv b) a
include A in
theorem centralizer_of_regular {R : Type} [CommRing R] [Algebra E R] (ι : R →ₐ[E] 𝔅) (hι : Function.Injective ι) {g : R} (hg : ι g = γ)
    (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) (hd : Module.finrank E R = N) {b : 𝔅}
    (hb : Commute b γ.val) : b ∈ ι.range := by
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  let _ := (A.φ i).toAlgebra
  have := A.simple
  obtain ⟨Ψ, hΨ⟩ := exPsi A hN i
  obtain ⟨d, V, dinj, hV⟩ := exDiag A hN hr i
  let Z := (Subalgebra.centralizer E {γ.val}).toSubmodule
  let e := Module.finBasis E Z
  have l1 := (Module.Flat.linearIndependent_one_tmul (S := ℂ)
    (e.linearIndependent.map' Z.subtype Z.ker_subtype)).map' Ψ.toLinearMap Ψ.toLinearEquiv.ker
  let L : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    .mulRight ℂ (V⁻¹).val ∘ₗ .mulLeft ℂ V.val ∘ₗ diagonalLinearMap _ ℂ ℂ
  have l2 : LinearIndependent ℂ fun k => ((V⁻¹).val * A.ψ i (e k).1 * V.val).diag := by
    refine .of_comp L (Eq.mpr (congrArg (LinearIndependent ℂ ·) ?_) l1)
    refine funext fun k => Eq.trans ?_ (hΨ (e k).1).symm
    change V.val * diagonal _ * _ = _
    rw [← diag_of dinj]
    · simp [mul_assoc]
    · have := congrArg (A.ψ i) ((e k).2 _ rfl)
      rw [map_mul, map_mul] at this
      have d' : diagonal d = (V⁻¹).val * A.ψ i γ.val * V.val := by rw [mul_assoc, hV]; simp
      simp only [d', mul_assoc, Units.mul_inv_cancel_left]
      rw [← mul_assoc (A.ψ i _), ← this, mul_assoc]
  have l3 := l2.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at l3
  have : LinearMap.range ι.toLinearMap = Z := Submodule.eq_of_le_of_finrank_le (by
    rintro _ ⟨y, rfl⟩ _ rfl
    rw [← hg]
    exact (map_mul ι _ _).symm.trans ((congrArg ι (mul_comm _ _)).trans (map_mul ι _ _)))
    (by rwa [LinearMap.finrank_range_of_inj hι, hd])
  have hb : b ∈ Z := by rintro _ rfl; exact hb.symm
  rwa [← this] at hb
theorem norm_root (hN : 0 < N) (he : A.EllI γ) {K : Type} [Field K] [Algebra E K] {y : K}
    (hy : aeval y (minpoly E γ.val) = 0) (φ : K →+* ℂ) : conj (φ y) * φ y = 1 := by
  have k : ∀ (φ : K →+* ℂ) i, φ.comp (algebraMap E K) = A.φ i → ‖φ y‖ = 1 := fun φ i e => by
    have hz : eval₂ (A.φ i) (φ y) (minpoly E γ.val) = 0 := by
      rw [← e, ← hom_eval₂, ← aeval_def, hy, map_zero]
    obtain ⟨v, v0, hv⟩ := eig_root A hN i hz
    refine he i _ ?_
    rw [IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨v, v0, by rw [sub_mulVec, hv, sub_eq_zero]; ext; simp [mulVec_diagonal]⟩
  obtain ⟨i, hi⟩ := A.bij.2 (.mk (φ.comp (algebraMap E K)))
  rw [Complex.conj_mul']
  obtain e | e := InfinitePlace.mk_eq_iff.1 hi.symm
  · simp [k φ i e]
  · have := k (ComplexEmbedding.conjugate φ) i e
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj] at this
    simp [this]
theorem cm_adj (q : E[X]) [Fact (Irreducible q)] [NumberField (AdjoinRoot q)]
    (n1 : ∀ φ : AdjoinRoot q →+* ℂ, conj (φ (AdjoinRoot.root q)) * φ (AdjoinRoot.root q) = 1) :
    ∃ _ : IsCMField (AdjoinRoot q), StarModule E (AdjoinRoot q) ∧ star (AdjoinRoot.root q) * AdjoinRoot.root q = 1 := by
  let K := AdjoinRoot q
  let g : K := AdjoinRoot.root q
  have n2 : ∀ φ : K →+* ℂ, φ g⁻¹ = conj (φ g) := fun φ => by rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_left (n1 φ)).symm
  have n3 : ∀ φ : K →+* ℂ, φ.comp ((algebraMap E K).comp (starRingEnd E)) = (starRingEnd ℂ).comp (φ.comp (algebraMap E K)) :=
    fun φ => RingHom.ext fun a => UnitaryTraceComparison.CMClassFieldTheory.emb_star (φ.comp (algebraMap E K)) a
  let φ₀ : K →+* ℂ := Classical.arbitrary _
  let τ : K →+* K := AdjoinRoot.lift ((algebraMap E K).comp (starRingEnd E)) g⁻¹ (φ₀.injective (by
    rw [hom_eval₂, n3, n2, ← hom_eval₂, ← hom_eval₂, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]; simp))
  have hτ : ∀ (φ : K →+* ℂ) y, φ (τ y) = conj (φ y) := fun φ => RingHom.congr_fun
    (show φ.comp τ = (starRingEnd ℂ).comp φ from AdjoinRoot.ringHom_ext (by
      refine Eq.trans ?_ (n3 φ); ext a; exact congrArg φ (AdjoinRoot.lift_of _)) (by
      exact (congrArg φ (AdjoinRoot.lift_root _)).trans (n2 φ)))
  have : IsCMField K := by
    let _ : StarRing K :=
      { star := τ
        star_involutive := fun y => φ₀.injective (by rw [hτ, hτ, Complex.conj_conj])
        star_mul := fun x y => (map_mul τ x y).trans (mul_comm _ _)
        star_add := map_add τ }
    exact UnitaryTraceComparison.CMClassFieldTheory.isCMField_of_map_star_eq_conj (E := E) hτ
  have : StarModule E K := ⟨fun a x => φ₀.injective (by
    rw [UnitaryTraceComparison.CMClassFieldTheory.emb_star, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, UnitaryTraceComparison.CMClassFieldTheory.emb_star]
    exact congrArg (· * _) (RingHom.congr_fun (n3 φ₀) a).symm)⟩
  exact ⟨inferInstance, inferInstance, φ₀.injective (by rw [map_mul, UnitaryTraceComparison.CMClassFieldTheory.emb_star, n1, map_one])⟩
end UnitaryBaseChange.UnitaryTorusNorm
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate Classical
open NumberField Polynomial Matrix UnitaryBaseChange.Ct UniqueFactorizationMonoid
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
section dec
variable (p : E[X])
abbrev IrreducibleFactor : Type := {q // q ∈ (normalizedFactors p).toFinset}
theorem Jp_mem_normalizedFactors (q : IrreducibleFactor p) : q.1 ∈ normalizedFactors p := Multiset.mem_toFinset.1 q.2
instance instFactIrreduciblePolynomialValMemFinsetToFinsetNormalizedFactors (q : IrreducibleFactor p) : Fact (Irreducible q.1) := ⟨irreducible_of_normalized_factor _ (Jp_mem_normalizedFactors p q)⟩
abbrev IrreducibleFactorField (q : IrreducibleFactor p) : Type := AdjoinRoot q.1
instance (q : IrreducibleFactor p) : FiniteDimensional E (IrreducibleFactorField p q) := (AdjoinRoot.powerBasis (Fact.out : Irreducible q.1).ne_zero).finite
instance (q : IrreducibleFactor p) : NumberField (IrreducibleFactorField p q) := NumberField.of_module_finite E _
def PolynomialToFactorFields : E[X] →ₐ[E] ∀ q, IrreducibleFactorField p q := Pi.algHom E _ fun q => aeval (AdjoinRoot.root q.1)
theorem Fp_apply (x : E[X]) (q : IrreducibleFactor p) : PolynomialToFactorFields p x q = AdjoinRoot.mk q.1 x := AdjoinRoot.aeval_eq x
theorem Jp_isCoprime_of_ne {a b : IrreducibleFactor p} (h : a ≠ b) : IsCoprime a.1 b.1 := by
  refine ((Fact.out : Irreducible a.1).coprime_iff_not_dvd).2 fun d => h (Subtype.ext ?_)
  have e := (Fact.out : Irreducible a.1).associated_of_dvd (Fact.out : Irreducible b.1) d
  rw [← normalize_normalized_factor _ (Jp_mem_normalizedFactors p a), ← normalize_normalized_factor _ (Jp_mem_normalizedFactors p b)]
  exact normalize_eq_normalize_iff.2 ⟨e.dvd, e.symm.dvd⟩
theorem Fp_surj : Function.Surjective (PolynomialToFactorFields p) := fun y => by
  let I : IrreducibleFactor p → Ideal E[X] := fun q => Ideal.span {q.1}
  have hI : Pairwise (Function.onFun IsCoprime I) := fun a b h => (Ideal.isCoprime_span_singleton_iff _ _).2 (Jp_isCoprime_of_ne p h)
  obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj hI y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, funext fun q => (Fp_apply p x q).trans (congrFun hz q)⟩
theorem dvd_of_Fp (hp : p ≠ 0) (hs : p.Separable) {x : E[X]} (h : PolynomialToFactorFields p x = 0) : p ∣ x := by
  have hq : ∀ q : IrreducibleFactor p, q.1 ∣ x := fun q => AdjoinRoot.mk_eq_zero.1 ((Fp_apply p x q).symm.trans (congrFun h q))
  have d : (∏ q : IrreducibleFactor p, q.1) ∣ x := Finset.prod_dvd_of_coprime (fun a _ b _ h => Jp_isCoprime_of_ne p h) fun q _ => hq q
  have nd : (normalizedFactors p).Nodup := (squarefree_iff_nodup_normalizedFactors hp).1 hs.squarefree
  have e : ∏ q : IrreducibleFactor p, q.1 = (normalizedFactors p).prod := by
    rw [Finset.prod_coe_sort (normalizedFactors p).toFinset fun q => q, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd, Multiset.map_id']
  rw [e] at d
  exact (prod_normalizedFactors hp).symm.dvd.trans d
def AdjoinRootToFactorFields : AdjoinRoot p →ₐ[E] ∀ q, IrreducibleFactorField p q := Ideal.Quotient.liftₐ _ (PolynomialToFactorFields p) fun a ha => by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
  refine funext fun q => (Fp_apply p _ q).trans (AdjoinRoot.mk_eq_zero.2 ?_)
  exact (dvd_of_mem_normalizedFactors (Jp_mem_normalizedFactors p q)).trans (dvd_mul_right _ _)
theorem Gp_mk_eq_Fp (x : E[X]) : AdjoinRootToFactorFields p (AdjoinRoot.mk p x) = PolynomialToFactorFields p x := rfl
theorem bijective_Gp_of_separable (hp : p ≠ 0) (hs : p.Separable) : Function.Bijective (AdjoinRootToFactorFields p) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    exact AdjoinRoot.mk_eq_zero.2 (dvd_of_Fp p hp hs hy)
  · obtain ⟨x, rfl⟩ := Fp_surj p y
    exact ⟨_, Gp_mk_eq_Fp p x⟩
theorem Gp_root_eq_root (q : IrreducibleFactor p) : AdjoinRootToFactorFields p (AdjoinRoot.root p) q = AdjoinRoot.root q.1 :=
  (Fp_apply p X q).trans rfl
end dec
structure CMFieldProductDecomposition (γ : 𝔅ˣ) where
  J : Type
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  K : J → Type
  [f : ∀ j, Field (K j)]
  [nf : ∀ j, NumberField (K j)]
  [cm : ∀ j, IsCMField (K j)]
  [al : ∀ j, Algebra E (K j)]
  [sm : ∀ j, StarModule E (K j)]
  [fd : ∀ j, FiniteDimensional E (K j)]
  ι : (∀ j, K j) →ₐ[E] 𝔅
  inj : Function.Injective ι
  g : ∀ j, K j
  hg : ι g = γ
  gen : Algebra.adjoin E {g} = ⊤
  dim : Module.finrank E (∀ j, K j) = N
  sg : star g * g = 1
attribute [instance] CMFieldProductDecomposition.fJ CMFieldProductDecomposition.dJ CMFieldProductDecomposition.f CMFieldProductDecomposition.nf CMFieldProductDecomposition.cm CMFieldProductDecomposition.al CMFieldProductDecomposition.sm CMFieldProductDecomposition.fd
variable {γ : 𝔅ˣ}
theorem exTorF (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) (he : A.EllI γ) : Nonempty (CMFieldProductDecomposition (E := E) (N := N) γ) := by
  obtain ⟨p, hp⟩ : ∃ p, p = minpoly E γ.val := ⟨_, rfl⟩
  have h0 : p ≠ 0 := hp ▸ mp_ne _
  have hs : p.Separable := hp ▸ hr.1
  have hroot : ∀ q : IrreducibleFactor p, aeval (AdjoinRoot.root q.1) (minpoly E γ.val) = 0 := fun q => by
    obtain ⟨c, hc⟩ := dvd_of_mem_normalizedFactors (Jp_mem_normalizedFactors p q)
    rw [← hp]
    refine (congrArg (aeval (AdjoinRoot.root q.1)) hc).trans ?_
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  choose c1 c2 c3 using fun q : IrreducibleFactor p => cm_adj q.1 fun φ => norm_root A hN he (hroot q) φ
  have : ∀ q, IsCMField (IrreducibleFactorField p q) := c1
  have : ∀ q, StarModule E (IrreducibleFactorField p q) := c2
  let ε := AlgEquiv.ofBijective (AdjoinRootToFactorFields p) (bijective_Gp_of_separable p h0 hs)
  subst hp
  refine ⟨{ J := IrreducibleFactor _, K := IrreducibleFactorField _, ι := (i0 γ.val).comp ε.symm.toAlgHom, inj := (i0_inj _).comp ε.symm.injective
            g := ε (AdjoinRoot.root _), hg := ?_, gen := ?_, dim := ?_, sg := ?_ }⟩
  · change i0 γ.val (ε.symm (ε _)) = _
    rw [AlgEquiv.symm_apply_apply, i0_root]
  · have := AlgHom.map_adjoin ε.toAlgHom {AdjoinRoot.root (minpoly E γ.val)}
    rw [AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top, (AlgHom.range_eq_top ε.toAlgHom).2 ε.surjective, Set.image_singleton] at this
    exact this.symm
  · exact ε.toLinearEquiv.finrank_eq.symm.trans ((AdjoinRoot.powerBasis h0).finrank.trans hr.2)
  · refine funext fun q => ?_
    have e : ε (AdjoinRoot.root (minpoly E γ.val)) q = AdjoinRoot.root q.1 := Gp_root_eq_root _ q
    rw [Pi.mul_apply, Pi.star_apply, e, Pi.one_apply]; exact c3 q
end UnitaryBaseChange.UnitaryTorusNorm
end
end
section
open scoped NumberField TensorProduct Topology Classical
open NumberField AutomorphyLiftingStatement UnitaryBaseChange.Ct UnitaryBaseChange.Sf
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem CMFieldProductDecomposition.star_algebraMap_pi (a : E) : star (algebraMap E (∀ j, T.K j) a) = algebraMap E (∀ j, T.K j) (star a) := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Algebra.algebraMap_eq_smul_one]
theorem CMFieldProductDecomposition.bar {R : Type} [Ring R] [StarRing R] [Algebra E R] (f : 𝔅 →ₐ[E] R) (hf : ∀ b, f (star b) = star (f b))
    {z : R} (hz : star (f γ) * z * f γ = z) (y : ∀ j, T.K j) : star (f (T.ι y)) * z = z * f (T.ι (star y)) := by
  have hy : y ∈ Algebra.adjoin E {T.g} := T.gen ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [hx, T.hg]
    conv_rhs => rw [← hz, ← T.hg, mul_assoc, ← map_mul, ← map_mul, mul_comm T.g, T.sg, map_one, map_one, mul_one, T.hg]
  | algebraMap r =>
    rw [T.star_algebraMap_pi, T.ι.commutes, T.ι.commutes, ← hf, ← algebraMap_star_comm, f.commutes, Algebra.commutes]
  | add x y _ _ a b => simp only [map_add, star_add, a, b, add_mul, mul_add]
  | mul x y _ _ a b =>
    rw [map_mul, map_mul, star_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc, ← map_mul, ← map_mul, star_mul]
def CMFieldProductDecomposition.AdelicTorusAlgHom : FiniteAdelicAlgebra E (∀ j, T.K j) →ₐ[AutomorphicRepresentationsGL.FiniteAdeles₄ E] FiniteAdelicAlgebra E 𝔅 := Algebra.TensorProduct.map (AlgHom.id _ _) T.ι
theorem CMFieldProductDecomposition.continuous_Jt : Continuous T.AdelicTorusAlgHom := IsModuleTopology.continuous_of_linearMap T.AdelicTorusAlgHom.toLinearMap
theorem CMFieldProductDecomposition.isClosedEmbedding_Jt : Topology.IsClosedEmbedding T.AdelicTorusAlgHom := by
  obtain ⟨ρ, hρ⟩ := T.ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 T.inj)
  let Rt : FiniteAdelicAlgebra E 𝔅 →ₗ[AutomorphicRepresentationsGL.FiniteAdeles₄ E] FiniteAdelicAlgebra E (∀ j, T.K j) := ρ.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have h : Function.LeftInverse Rt T.AdelicTorusAlgHom := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a y => exact congrArg (a ⊗ₜ ·) (LinearMap.congr_fun hρ y)
  exact h.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap Rt) T.continuous_Jt
def ThH : FiniteAdelicAlgebra E (∀ j, T.K j) ≃ₜ ProductFiniteAdeles T.K := ⟨Th.toEquiv, Th_cont, Th_symm_cont⟩
def CMFieldProductDecomposition.j : ProductFiniteAdeles T.K →+* FiniteAdelicAlgebra E 𝔅 := T.AdelicTorusAlgHom.toRingHom.comp Th.symm.toRingHom
theorem CMFieldProductDecomposition.j_Th (x : FiniteAdelicAlgebra E (∀ j, T.K j)) : T.j (Th x) = T.AdelicTorusAlgHom x := congrArg T.AdelicTorusAlgHom (Th.symm_apply_apply x)
theorem CMFieldProductDecomposition.j_isClosedEmbedding : Topology.IsClosedEmbedding T.j := T.isClosedEmbedding_Jt.comp (ThH T).symm.isClosedEmbedding
theorem CMFieldProductDecomposition.j_inj : Function.Injective T.j := T.j_isClosedEmbedding.injective
def CMFieldProductDecomposition.AdelicTorusUnitsHom : (ProductFiniteAdeles T.K)ˣ →* FiniteAdelicUnits₃ E 𝔅 := Units.map T.j.toMonoidHom
theorem CMFieldProductDecomposition.val_Ju_eq_j (s : (ProductFiniteAdeles T.K)ˣ) : (T.AdelicTorusUnitsHom s).val = T.j s.val := rfl
theorem CMFieldProductDecomposition.continuous_Ju : Continuous T.AdelicTorusUnitsHom := Continuous.units_map _ T.j_isClosedEmbedding.continuous
theorem CMFieldProductDecomposition.injective_Ju : Function.Injective T.AdelicTorusUnitsHom := Units.map_injective T.j_inj
theorem CMFieldProductDecomposition.isCompact_preimage_Ju {Q : Set (FiniteAdelicUnits₃ E 𝔅)} (hQ : IsCompact Q) : IsCompact (T.AdelicTorusUnitsHom ⁻¹' Q) := by
  have h1 := T.j_isClosedEmbedding.isCompact_preimage (hQ.image Units.continuous_val)
  have h2 := T.j_isClosedEmbedding.isCompact_preimage (hQ.image Units.continuous_coe_inv)
  refine (AutomorphicRepresentationsGL.unit_cpt h1 h2).of_isClosed_subset (hQ.isClosed.preimage T.continuous_Ju) fun u hu =>
    ⟨⟨_, hu, rfl⟩, ⟨_, hu, ?_⟩⟩
  exact (Units.ext_iff.1 (map_inv T.AdelicTorusUnitsHom u)).symm
theorem CMFieldProductDecomposition.j_one (y : ∀ j, T.K j) : T.j (Th ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ y)) = 1 ⊗ₜ T.ι y := T.j_Th _
theorem CMFieldProductDecomposition.rat_eq_Ju (t : (∀ j, T.K j)ˣ) : rat (E := E) (Units.map T.ι.toRingHom.toMonoidHom t) = T.AdelicTorusUnitsHom (rationalUnitsPi t) := by
  refine Units.ext ?_
  rw [T.val_Ju_eq_j]
  have : (rationalUnitsPi t).val = Th ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ t.val) := funext fun j => by
    rw [Th_tmul, map_one, one_mul]; rfl
  rw [this, T.j_one]; rfl
theorem CMFieldProductDecomposition.j_comm (s : ProductFiniteAdeles T.K) : Commute (T.j s) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ γ.val) := by
  rw [← T.hg, ← T.j_one]
  exact (Commute.all _ _).map T.j
include A in
theorem CMFieldProductDecomposition.j_range (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) (x : FiniteAdelicAlgebra E 𝔅) (hx : Commute x ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ γ.val)) :
    x ∈ T.j.range := by
  have := A.simple
  have : x ∈ Subalgebra.centralizer E (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) '' {γ.val}) := by
    rintro _ ⟨_, rfl, rfl⟩; exact hx.symm
  rw [Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct] at this
  obtain ⟨w, rfl⟩ := this
  clear hx
  induction w with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul a b =>
    obtain ⟨y, hy⟩ := centralizer_of_regular A T.ι T.inj T.hg hN hr T.dim (b := b.1) (b.2 _ rfl).symm
    exact ⟨Th (a ⊗ₜ y), (T.j_Th _).trans (congrArg (a ⊗ₜ ·) hy)⟩
include A in
theorem CMFieldProductDecomposition.Ju_surjective_of_regular (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) {k : FiniteAdelicUnits₃ E 𝔅} (hk : Commute k (rat γ)) : ∃ s, T.AdelicTorusUnitsHom s = k :=
  unit_rng T.j T.j_inj (T.j_range A hN hr) hk
theorem CMFieldProductDecomposition.commute_Ju_rat (s : (ProductFiniteAdeles T.K)ˣ) : Commute (T.AdelicTorusUnitsHom s) (rat γ) := Commute.units_of_val (T.j_comm s.val)
theorem Th_star_eq_cP (x : FiniteAdelicAlgebra E (∀ j, T.K j)) : Th (star x) = componentwiseAdelicConjugation T.K (Th x) := by
  refine funext fun j => ?_
  have e : (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) T.K) (star x) j =
      DefiniteUnitaryGroup.dag (T.K j) (DefiniteUnitaryGroup.adc (UnitaryLift.cA E)) ((Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) T.K) x j) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [star_add, map_add, Pi.add_apply, ha, hb]
    | tmul a y => simp [DefiniteUnitaryGroup.dagger_tmul₂, TensorProduct.star_tmul]; rfl
  exact (congrArg (UnitaryTraceComparison.CMClassFieldTheory.AdeleTensorHom E (T.K j)) e).trans (UnitaryTraceComparison.CMClassFieldTheory.Ps_dag_eq_conj_Ps (UnitaryLift.cA E) (UnitaryLift.cA (T.K j)) _)
theorem CMFieldProductDecomposition.j_star {z : FiniteAdelicAlgebra E 𝔅} (hz : star ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ γ.val) * z * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ γ.val = z) (s : ProductFiniteAdeles T.K) :
    star (T.j s) * z = z * T.j (componentwiseAdelicConjugation T.K s) := by
  obtain ⟨x, rfl⟩ := (Th (E := E) (K := T.K)).surjective s
  rw [← Th_star_eq_cP T, T.j_Th, T.j_Th]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, star_add, add_mul, mul_add, ha, hb]
  | tmul a y =>
    have := T.bar (R := FiniteAdelicAlgebra E 𝔅) Algebra.TensorProduct.includeRight incl_star hz y
    change star a ⊗ₜ star (T.ι y) * z = z * star a ⊗ₜ T.ι (star y)
    have s1 : ∀ b : 𝔅, star a ⊗ₜ[E] b = star a • (1 : Ad E) ⊗ₜ[E] b := fun b => by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e : star ((1 : Ad E) ⊗ₜ[E] T.ι y) = 1 ⊗ₜ star (T.ι y) := by rw [TensorProduct.star_tmul, star_one]
    rw [s1, s1, smul_mul_assoc, mul_smul_comm, ← e]
    exact congrArg _ this
end UnitaryBaseChange.UnitaryTorusNorm
end
end

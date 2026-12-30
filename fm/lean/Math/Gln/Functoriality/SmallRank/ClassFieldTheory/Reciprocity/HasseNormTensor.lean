import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
open scoped NumberField Classical Pointwise TensorProduct
open NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ClassFieldsTheory.I
lemma prod_coset {D Γ A : Type} [Group D] [Group Γ] [Fintype D] [Fintype Γ] [CommMonoid A] (ρ : D →* Γ)
    (hρ : Function.Injective ρ) (z : Γ → A) : ∏ g, z g = ∏ δ, ∏ q : Γ ⧸ ρ.range, z (ρ δ * q.out⁻¹) := by
  rw [← Fintype.prod_prod_type']
  refine (Fintype.prod_bijective (fun p : D × Γ ⧸ ρ.range => ρ p.1 * p.2.out⁻¹) ⟨?_, fun g => ?_⟩ _ _
    fun _ => rfl).symm
  · rintro ⟨a, q⟩ ⟨b, q'⟩ e
    obtain rfl : q = q' := Quotient.out_injective.eq_iff.1 (congrArg _ (by
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      exact ⟨a⁻¹ * b, by
        rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, show ρ a * q.out⁻¹ = _ from e]; simp⟩))
    exact Prod.ext (hρ (mul_right_cancel e)) rfl
  · obtain ⟨⟨_, δ, rfl⟩, h⟩ := QuotientGroup.mk_out_eq_mul ρ.range g⁻¹
    exact ⟨(δ, (g⁻¹ : Γ)), by simp [h]⟩
lemma cyc_comm {A : Type} [Group A] [IsCyclic A] (a b : A) : a * b * a⁻¹ * b⁻¹ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨m, rfl⟩ := hg a
  obtain ⟨n, rfl⟩ := hg b
  dsimp only; group
lemma tensor_norm {E L F F' : Type} [Field E] [Field L] [Field F] [Field F'] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Algebra E F] [Algebra F F'] [Algebra L F'] [Algebra E F'] [IsScalarTower E F F']
    [IsScalarTower E L F'] [FiniteDimensional F F'] [IsGalois F F']
    (hi : ∀ δ : F' ≃ₐ[F] F', (∀ x : L, δ (algebraMap L F' x) = algebraMap L F' x) → δ = 1) (y : F ⊗[E] L) :
    ∃ b : F', Algebra.norm F b = Algebra.norm F y := by
  let θ : F ⊗[E] L →ₐ[F] F' := Algebra.TensorProduct.lift (Algebra.ofId F F') (IsScalarTower.toAlgHom E L F')
    fun _ _ => Commute.all _ _
  let ρ : (F' ≃ₐ[F] F') →* (L ≃ₐ[E] L) := (AlgEquiv.restrictNormalHom L).comp
    (MonoidHom.mk' (fun δ : F' ≃ₐ[F] F' => δ.restrictScalars E) fun _ _ => rfl)
  have hρ : ∀ δ x, algebraMap L F' (ρ δ x) = δ (algebraMap L F' x) := fun δ x =>
    AlgEquiv.restrictNormal_commutes (δ.restrictScalars E) L x
  have h : ∀ (δ : F' ≃ₐ[F] F') g y, δ (θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F g y)) = θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F (ρ δ * g) y) := by
    intro δ g y
    induction y using TensorProduct.inductionOn with
    | add x y a b => simp only [map_add, a, b]
    | tmul a x => simp [θ, DefiniteUnitaryGroup.CyclicAlgebraConstruction.T_tmul, hρ]
  refine ⟨∏ q : _ ⧸ ρ.range, θ (DefiniteUnitaryGroup.CyclicAlgebraConstruction.T F q.out⁻¹ y), (algebraMap F F').injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← θ.commutes, DefiniteUnitaryGroup.CyclicAlgebraConstruction.norm_eq, map_prod, prod_coset ρ
    ((injective_iff_map_eq_one _).2 fun δ e => hi δ fun x => by rw [← hρ, e]; rfl)]
  simp only [map_prod, h]
section
variable {K M : Type} [Field K] [NumberField K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
  {k L : Fld} [NumberField k] [NumberField L] (eK : K ≃+* k) (eM : M ≃+* L)
  (he : ∀ a, (eM (algebraMap K M a) : Qb) = eK a)
include he
lemma fin_cond (hG : GalOver k L) (a : Kˣ) (H : ∀ w : Pl K, ∃ y : FinitePlaceCompletion w ⊗[K] M, Algebra.norm (FinitePlaceCompletion w) y = algebraMap K _ (a : K))
    (v : Pl k) : evI v (principalIdele₄ k (Units.map eK.toMonoidHom a)) ∈ LocalNormGroupAt L v := by
  let x := ptV k v
  let y := yV L v
  have l : x.IsLocalExtension y := ⟨hG.1, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y l
  obtain ⟨g, r, rs, rk, -, rc⟩ := locGal x y l (fun g hg h hh => by
    rw [ab_D l] at hh ⊢
    exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), hG.2 g hg.2 h hh.2⟩) f hf
  let w : Pl K := v.comap (RingOfIntegers.mapRingHom eK.toRingHom) (RingOfIntegers.mapRingEquiv eK).surjective
  obtain ⟨F, hF⟩ := PlaceLiesOverAlong₂.equiv (σ := eK) (v := w) (w := v) rfl
  obtain ⟨t, ht⟩ := H w
  let _ := f.toAlgebra
  have := fin_ext l.1 hf
  let _ : Algebra K x.K := ((algebraMap x.k x.K).comp eK.toRingHom).toAlgebra
  let _ : Algebra M y.K := ((algebraMap y.k y.K).comp eM.toRingHom).toAlgebra
  let _ : Algebra K y.K := (f.comp (algebraMap K x.K)).toAlgebra
  have : IsScalarTower K x.K y.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M y.K := IsScalarTower.of_algebraMap_eq fun c => hf.2 (eK c) (eM (algebraMap K M c)) (he c).symm
  let F' : FinitePlaceCompletion w ≃ₐ[K] x.K := AlgEquiv.ofRingEquiv (f := F) hF.2
  let e := Algebra.TensorProduct.congr F' (AlgEquiv.refl : M ≃ₐ[K] M)
  obtain ⟨b, hb⟩ := tensor_norm (E := K) (L := M) (F := x.K) (F' := y.K) (fun δ hδ => by
    obtain ⟨s, rfl⟩ := rs δ
    refine (rk s).2 ?_
    rw [ab_D l]
    refine Subgroup.mem_inf.2 ⟨s.2, mem_Gal.2 fun c hc => ?_⟩
    have := (rc s ⟨c, hc⟩ ⟨_, map_mem hG ⟨s, s.2.2⟩ ⟨c, hc⟩⟩ rfl).symm
    have h2 := hδ (eM.symm ⟨c, hc⟩)
    change r s (algebraMap y.k y.K (eM (eM.symm _))) = algebraMap y.k y.K (eM (eM.symm _)) at h2
    rw [eM.apply_symm_apply] at h2
    exact congrArg Subtype.val ((algebraMap y.k y.K).injective (this.trans h2))) (e t)
  have h3 := Algebra.norm_eq_of_equiv_equiv (A₂ := x.K) F e.toRingEquiv (RingHom.ext fun _ => rfl) t
  rw [ht] at h3
  replace h3 := (congrArg F h3).trans (F.apply_symm_apply _)
  have h4 : (evI v (principalIdele₄ k (Units.map eK.toMonoidHom a)) : FinitePlaceCompletion v) = Algebra.norm x.K b :=
    (hF.2 a).symm.trans (h3.trans hb.symm)
  have b0 : b ≠ 0 := fun z => Units.ne_zero _ (h4.trans (by rw [z, Algebra.norm_zero]; rfl))
  exact Subgroup.subset_closure ⟨Units.mk0 b b0, h4.trans (localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf) b).symm⟩
omit [NumberField L] in
lemma real_cond (a : Kˣ) (H : ∀ φ : K →+* ℝ, letI := φ.toAlgebra; ∃ y : ℝ ⊗[K] M, Algebra.norm ℝ y = φ a)
    (v : {w : InfinitePlace k // w.IsReal}) (c) (hc : IsConjAt k v.1 c) (hL : c ∉ Gal L) :
    0 < InfinitePlace.embedding_of_isReal v.2 (eK a) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨φ, rfl, hφ⟩ := hc
  let ψ : K →+* ℝ := (InfinitePlace.embedding_of_isReal hv).comp eK.toRingHom
  obtain ⟨t, ht⟩ := H ψ
  let _ := ψ.toAlgebra
  let _ : Algebra M ℂ := (φ.comp ((algebraMap L Qb).comp eM.toRingHom)).toAlgebra
  let _ : Algebra K ℂ := ((algebraMap ℝ ℂ).comp ψ).toAlgebra
  have : IsScalarTower K ℝ ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    refine (InfinitePlace.embedding_of_isReal_apply hv (eK c)).trans ?_
    rw [InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hv)]
    exact congrArg φ (he c).symm
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have : Normal ℝ ℂ := IsAlgClosure.normal ℝ ℂ
  have : IsGalois ℝ ℂ := IsGalois.mk
  obtain ⟨b, hb⟩ := tensor_norm (E := K) (L := M) (F := ℝ) (F' := ℂ) (fun δ hδ => by
    refine (Complex.real_algHom_eq_id_or_conj δ).elim (fun e => AlgEquiv.ext (AlgHom.congr_fun e)) fun e => (hL ?_).elim
    refine mem_Gal.2 fun z hz => φ.injective ((hφ z).trans ?_)
    have h2 := hδ (eM.symm ⟨z, hz⟩)
    change δ (φ (eM (eM.symm _))) = φ (eM (eM.symm _)) at h2
    rw [eM.apply_symm_apply] at h2
    exact (AlgHom.congr_fun e _).symm.trans h2) t
  rw [ht, Algebra.norm_complex_apply] at hb
  exact lt_of_le_of_ne (hb ▸ Complex.normSq_nonneg b : 0 ≤ ψ a) ((map_ne_zero ψ).2 a.ne_zero).symm
omit [NumberField K] [NumberField k] [NumberField L] [FiniteDimensional K M] in
lemma res_hom : ∃ ρ : Gal k →* (M ≃ₐ[K] M), Function.Surjective ρ ∧ ∀ g, ρ g = 1 ↔ (g : G) ∈ Gal L := by
  let _ : Algebra K Qb := ((algebraMap k Qb).comp eK.toRingHom).toAlgebra
  let _ : Algebra M Qb := ((algebraMap L Qb).comp eM.toRingHom).toAlgebra
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun c => (he c).symm
  have : CharZero K := eK.toRingHom.charZero
  have : IsScalarTower ℚ K Qb := IsScalarTower.of_algebraMap_eq fun c => by simp
  have : Normal K Qb := Normal.tower_top_of_normal ℚ K Qb
  let t : Gal k →* (Qb ≃ₐ[K] Qb) := MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv)
    fun a => mem_Gal.1 g.2 _ (eK a).2) fun _ _ => rfl
  refine ⟨(AlgEquiv.restrictNormalHom M).comp t, fun s => ?_, fun g => ?_⟩
  · obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) Qb s
    refine ⟨⟨τ.restrictScalars ℚ, mem_Gal.2 fun z hz => ?_⟩, rfl⟩
    have := τ.commutes (eK.symm ⟨z, hz⟩)
    change τ (eK (eK.symm _)) = eK (eK.symm _) at this
    rwa [eK.apply_symm_apply] at this
  · have h : ∀ x, algebraMap M Qb (((AlgEquiv.restrictNormalHom M).comp t) g x) = (g : G) (algebraMap M Qb x) :=
      AlgEquiv.restrictNormal_commutes (t g) M
    refine ⟨fun e => mem_Gal.2 fun z hz => ?_, fun e => AlgEquiv.ext fun x => (algebraMap M Qb).injective
      ((h x).trans (mem_Gal.1 e _ (eM x).2))⟩
    have := h (eM.symm ⟨z, hz⟩)
    rw [e] at this
    change ((eM (eM.symm _) : L) : Qb) = (g : G) (eM (eM.symm _)) at this
    rw [eM.apply_symm_apply] at this
    exact this.symm
lemma hasseNorm_of_tensor_local_norms (I2 : T.SecondInequality) (cy : IsCyclic (M ≃ₐ[K] M)) (a : K) (a0 : a ≠ 0)
    (H1 : ∀ w : Pl K, ∃ y : FinitePlaceCompletion w ⊗[K] M, Algebra.norm (FinitePlaceCompletion w) y = algebraMap K _ a)
    (H2 : ∀ φ : K →+* ℝ, letI := φ.toAlgebra; ∃ y : ℝ ⊗[K] M, Algebra.norm ℝ y = φ a) :
    ∃ y : M, Algebra.norm K y = a := by
  have h : k ≤ L := fun x hx => by
    have := he (eK.symm ⟨x, hx⟩)
    rw [eK.apply_symm_apply] at this
    exact (show x = _ from this.symm) ▸ (eM _).2
  obtain ⟨ρ, rs, rk⟩ := res_hom eK eM he
  have ab : AbG k L := ⟨h, inferInstance, fun a ha b hb => by
    have := (rk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal k)⁻¹ * (⟨b, hb⟩ : Gal k)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]; exact cyc_comm _ _)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this⟩
  have c : IsCyclicQuotient₂ (Gal k) (Gal L) := by
    obtain ⟨s, hs⟩ := cy.exists_generator
    obtain ⟨σ, rfl⟩ := rs s
    refine ⟨σ, σ.2, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := hs (ρ ⟨g, hg⟩)
    have := (rk ((σ ^ n)⁻¹ * ⟨g, hg⟩)).1 (by rw [map_mul, map_inv, map_zpow, inv_mul_eq_one]; exact hn)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
    exact ⟨n, this⟩
  obtain ⟨b, hb⟩ := hasseF k L h ab c (I2 k L inferInstance (ab_over ab)) (Units.map eK.toMonoidHom (Units.mk0 a a0))
    ⟨fun v P hP ho y l e => (Set.ext_iff.1 (localNorms_eq_localNormGroupAt (ab_over ab) v l e) _).2
      (fin_cond eK eM he (ab_over ab) (Units.mk0 a a0) H1 v),
      real_cond eK eM he (Units.mk0 a a0) H2⟩
  let _ := alg h
  refine ⟨eM.symm b, ?_⟩
  rw [Algebra.norm_eq_of_equiv_equiv eK eM (RingHom.ext fun x => Subtype.ext (he x).symm), eM.apply_symm_apply, hb]
  exact eK.symm_apply_apply a
end
end ClassFieldsTheory.I
namespace ClassFieldsTheory
open I
theorem hasseNormI (I2 : T.SecondInequality) : DefiniteUnitaryGroup.HasseNorm := by
  intro K M _ _ _ _ _ _ cy a a0 H1 H2
  have : NumberField M := NumberField.of_module_finite K M
  let ι : M →ₐ[ℚ] Qb := IsAlgClosed.lift
  let κ : K →ₐ[ℚ] Qb := ι.comp (IsScalarTower.toAlgHom ℚ K M)
  let L : Fld := ι.fieldRange
  let k : Fld := κ.fieldRange
  let eM : M ≃+* L := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  let eK : K ≃+* k := (AlgEquiv.ofInjectiveField κ).toRingEquiv
  have : NumberField L := NumberField.of_ringEquiv M L eM
  have : NumberField k := NumberField.of_ringEquiv K k eK
  exact hasseNorm_of_tensor_local_norms eK eM (fun _ => rfl) I2 cy a a0 H1 H2
end ClassFieldsTheory

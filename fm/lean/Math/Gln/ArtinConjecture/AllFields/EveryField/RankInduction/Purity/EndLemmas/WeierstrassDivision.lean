import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Polynomial
variable {T Q B V ι : Type} [CommRing T] [CommRing Q] [CommRing B] [Algebra T Q] [Fintype ι]

theorem exists_onto [IsDomain B] [Algebra T B] [Module.Finite T Q] (r : V → Q) (gen : Algebra.adjoin T (.range r) = ⊤) (P : V → T[X]) (x : V → ι → B)
    (root : ∀ v, aeval (r v) (P v) = 0) (sp : ∀ v, (P v).map (algebraMap T B) = ∏ i, (X - Polynomial.C (x v i))) (c : ι)
    (H : ∀ (ψ : Q →ₐ[T] B) (i : V → ι), (∀ v, ψ (r v) = x v (i v)) → ∀ v, i v = c) : ∃ u, algebraMap T B u ≠ 0 ∧ ∀ q : Q, ∃ a, algebraMap T Q a = u • q := by
  have zero {L : Type} [CommRing L] [Algebra T L] (j : B →ₐ[T] L) (ψ : Q →ₐ[T] L) (v) : ∏ i, (ψ (r v) - j (x v i)) = 0 := by
    have := congrArg (eval₂ (j : B →+* L) (ψ (r v))) (sp v)
    rw [eval₂_map, j.comp_algebraMap, ← aeval_def, aeval_algHom_apply, root] at this
    simpa [eval₂_finsetProd] using this.symm
  have fac {L : Type} [CommRing L] [Algebra T L] (j : B →ₐ[T] L) (ψ : Q →ₐ[T] L) {y : V → B} (h : ∀ v, ψ (r v) = j (y v)) (q) : ψ q ∈ j.range :=
    Algebra.adjoin_le (S := j.range.comap ψ) (Set.range_subset_iff.2 fun v => ⟨_, (h v).symm⟩) (gen.ge trivial)
  have dom {L : Type} [CommRing L] [IsDomain L] [Algebra T L] (j : B →ₐ[T] L) (ψ : Q →ₐ[T] L) (inj : Injective j) (v i) (h : ψ (r v) = j (x v i)) : i = c := by
    have (u : V) : ∃ k, ψ (r u) = j (x u k) ∧ (u = v → i = k) := by
      obtain rfl | ne := eq_or_ne u v
      exacts [⟨i, h, fun _ => rfl⟩, (Finset.prod_eq_zero_iff.1 (zero j ψ u)).imp fun _ h => ⟨sub_eq_zero.1 h.2, ne.elim⟩]
    choose k a b using this
    exact (b v rfl).trans (H ((AlgEquiv.ofInjective j inj).symm.toAlgHom.comp (ψ.codRestrict _ (fac j ψ a))) k
      (fun u => (AlgEquiv.ofInjective j inj).symm_apply_eq.2 (Subtype.ext (a u))) v)
  obtain ⟨K, _, _, e, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra T K) (e : B →ₐ[T] K), Injective e :=
    ⟨FractionRing B, _, _, IsScalarTower.toAlgHom T B _, IsFractionRing.injective B _⟩
  have all {L : Type} [CommRing L] [Algebra T L] (j : K →ₐ[T] L) (ψ : Q →ₐ[T] L) (v) : ψ (r v) = j.comp e (x v c) := by
    have := zero (j.comp e) ψ v
    rw [Fintype.prod_eq_mul_prod_compl c] at this
    refine sub_eq_zero.1 ((IsUnit.mul_left_eq_zero (IsUnit.prod_iff.2 fun i ne => by_contra fun u => ?_)).1 this)
    obtain ⟨𝔫, _, m⟩ := exists_max_ideal_of_mem_nonunits u
    let π := Ideal.Quotient.mkₐ T 𝔫
    simp [dom ((π.comp j).comp e) (π.comp ψ) ((π.comp j).toRingHom.injective.comp inj) v i (Ideal.Quotient.eq.2 m)] at ne
  let 𝔮 : PrimeSpectrum T := ⟨_, RingHom.ker_isPrime (algebraMap T K)⟩
  have := 𝔮.2
  obtain ⟨π, one⟩ : ∃ π : K →ₗ[T] 𝔮.1.ResidueField, π 1 = 1 := by
    let i := Ideal.ResidueField.liftₐ 𝔮.1 (Algebra.ofId T K) le_rfl fun _ h => Ne.isUnit h
    let _ := i.toRingHom.toAlgebra
    have : IsScalarTower T 𝔮.1.ResidueField K := .of_algHom i
    obtain ⟨π, h⟩ := Module.Projective.exists_dual_eq_one 𝔮.1.ResidueField (one_ne_zero' K)
    exact ⟨π.restrictScalars T, h⟩
  let N := (Algebra.linearMap T Q).range
  have z (q) : (1 : 𝔮.1.ResidueField) ⊗ₜ[T] N.mkQ q = 0 := by
    obtain ⟨b, h⟩ := fac _ _ (all (L := K ⊗[T] Q) Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight) q
    have h : π (e b) ⊗ₜ[T] N.mkQ 1 = π 1 ⊗ₜ N.mkQ q := congrArg (TensorProduct.map π N.mkQ) h
    rw [← one, ← h, show N.mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero N).2 ⟨1, map_one (algebraMap T Q)⟩, TensorProduct.tmul_zero]
  have : 𝔮 ∉ Module.support T (Q ⧸ N) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun t => t.inductionOn (fun k q => ?_) (by simp +contextual)
    obtain ⟨q, rfl⟩ := N.mkQ_surjective q
    rw [TensorProduct.tmul_eq_smul_one_tmul, z, smul_zero]
  obtain ⟨u, a, b⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
  exact ⟨u, fun h => b ((e.commutes u).symm.trans (by rw [h, map_zero])), fun q => (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 a (N.mkQ q))⟩

theorem exists_split [IsDomain B] [IsCNL B] [Finite V] {N : ℕ} (P : V → B[X]) (m : ∀ v, (P v).Monic) (d : ∀ v, (P v).natDegree = N) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : IsCNL L) (j : B →+* L) (x : V → Fin N → L), IsLocalHom j ∧ Injective j ∧
      ∀ v, (P v).map j = ∏ i, (X - Polynomial.C (x v i)) := by
  obtain ⟨K, _, _, _, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsAlgClosed K ∧ Injective (algebraMap B K) :=
    ⟨AlgebraicClosure (FractionRing B), inferInstance, inferInstance, inferInstance,
      (algebraMap (FractionRing B) (AlgebraicClosure (FractionRing B))).injective.comp (IsFractionRing.injective B _)⟩
  have (v : V) : ∃ x : Fin N → K, (P v).map (algebraMap B K) = ∏ i, (X - Polynomial.C (x i)) := by
    have s := IsAlgClosed.splits ((P v).map (algebraMap B K))
    obtain ⟨l, e⟩ : ∃ l : List K, ((P v).map (algebraMap B K)).roots = l := ⟨_, (Multiset.coe_toList _).symm⟩
    obtain rfl : N = l.length := by rw [← d v, ← (m v).natDegree_map (algebraMap B K), s.natDegree_eq_card_roots, e]; rfl
    exact ⟨fun i => l[i.1], by rw [s.eq_prod_roots_of_monic ((m v).map _), e, Fin.prod_univ_fun_getElem l (X - Polynomial.C ·)]; simp⟩
  choose x e using this
  let L := Algebra.adjoin B (.range (uncurry x))
  have : Module.Finite B L := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) <| Set.forall_mem_range.2 fun ⟨v, i⟩ => ⟨_, m v, by
    rw [← eval_map, e, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)⟩
  have inj : Injective (algebraMap B L) := .of_comp (f := Subtype.val) inj
  have fin := RingHom.finite_algebraMap.2 this
  refine ⟨L, inferInstance, inferInstance, isCNL_of_finite_of_isDomain _ fin, algebraMap B L, fun v i => ⟨x v i, Algebra.subset_adjoin ⟨(v, i), rfl⟩⟩,
    fin.to_isIntegral.isLocalHom inj, inj, fun v => map_injective (algebraMap L K) Subtype.val_injective ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, e]; simp [Polynomial.map_prod]

theorem adjoin_top [IsCNL T] [IsNoetherianRing Q] [IsLocalRing Q] [IsLocalHom (algebraMap T Q)] (y : ι → Q)
    (h : ∀ i, IsIntegral T (y i) ∧ y i ∈ ((maximalIdeal T).map (algebraMap T Q)).radical) (sp : ∀ q, ∃ c, q - algebraMap T Q c ∈ Ideal.span (.range y)) (q) :
    q ∈ Algebra.adjoin T (.range y) := by
  set M := Algebra.adjoin T (.range y)
  have : Module.Finite T M := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (Set.forall_mem_range.2 fun i => (h i).1)
  have := isAdicComplete_of_finite (M := M) (maximalIdeal T)
  have : IsHausdorff (maximalIdeal T) Q := .of_map (J := maximalIdeal Q) (map_maximalIdeal_le _)
  have near (k : ℕ) : ∀ q, ∃ m ∈ M, m - q ∈ Ideal.span (.range y) ^ k := by
    induction k with
    | zero => exact fun _ => ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      choose m a b using ih
      intro q
      obtain ⟨c, e⟩ := sp q
      obtain ⟨t, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 e
      refine ⟨algebraMap T Q c + ∑ i, m (t i) * y i, add_mem (M.algebraMap_mem c) (sum_mem fun i _ => mul_mem (a _) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
      rw [pow_succ]
      convert Ideal.sum_mem _ (t := .univ) fun i _ => Ideal.mul_mem_mul (b (t i)) (Ideal.subset_span (Set.mem_range_self (f := y) i))
      simp only [sub_mul, Finset.sum_sub_distrib, e]; ring
  obtain ⟨k, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (h i).2)) (IsNoetherian.noetherian _)
  obtain ⟨m, rfl⟩ := surjective_of_mkQ_comp_surjective (I := maximalIdeal T) (f := M.val.toLinearMap) ((Submodule.mkQ_surjective _).forall.2 fun q =>
    let ⟨m, a, b⟩ := near k q; ⟨⟨m, a⟩, (Submodule.Quotient.eq _).2 (by rw [Ideal.smul_top_eq_map]; exact le b)⟩) q
  exact m.2

open scoped ArtinAllFields.EF.RankInduction₂.Rep
open Ideal.Quotient (mkₐ)
variable {p : ℕ} {O σ τ α : Type} [CommRing O] [IsScal p O]

variable (O) in
def seriesRename (j : σ → τ) : Ser O σ →ₐ[O] Ser O τ := Ser.ev O fun i => Ser.X O (j i)

include p

@[simp] theorem seriesRename_X (j : σ → τ) (i) : seriesRename O j (Ser.X O i) = Ser.X O (j i) := Ser.ev_X (fun _ => Ser.X_mem _) i

theorem mem_range [Algebra O Q] (π : Ser O τ →ₐ[O] Q) (Φ : Ser O σ →ₐ[O] Ser O τ) (Ψ : Ser O α →ₐ[O] Ser O τ) (h : ∀ a, π (Ψ (Ser.X O a)) ∈ (π.comp Φ).range) (y) :
    π (Ψ y) ∈ (π.comp Φ).range := by
  obtain _ | _ := subsingleton_or_nontrivial Q
  · exact ⟨0, Subsingleton.elim ..⟩
  choose z e using fun a => (AlgHom.mem_range _).1 (h a)
  replace e (a) := (RingHom.sub_mem_ker_iff π).2 (e a)
  have m (a) : z a ∈ maximalIdeal _ := fun u =>
    (Submodule.sub_mem_iff_left _ (Rep.X_mem Ψ a)).1 (le_maximalIdeal (RingHom.ker_ne_top π) (e a)) (u.map Φ)
  exact ⟨Ser.ev O z y, (RingHom.sub_mem_ker_iff π).1 (Ser.sub_mem (Φ.comp (Ser.ev O z)) Ψ (fun a => by rw [AlgHom.comp_apply, Ser.ev_X m]; exact e a) y)⟩

theorem weier [Finite V] {N : ℕ} (M : Subring Q) (Φ : Ser O (σ ⊕ V) →+* Q) (a : V → Fin N → σ) (hl : ∀ z, Φ (seriesRename O .inl z) ∈ M) (hr : ∀ v, Φ (Ser.X O (.inr v)) ∈ M)
    (rel : ∀ v, Φ (Ser.X O (.inr v) ^ N + ∑ i, Ser.X O (.inl (a v i)) * Ser.X O (.inr v) ^ i.1) = 0) (z) : Φ z ∈ M := by
  obtain _ | _ := subsingleton_or_nontrivial Q
  · exact Subsingleton.elim 0 (Φ z) ▸ zero_mem M
  wlog fin : Finite σ generalizing σ
  · obtain ⟨t, x, rfl⟩ := SerAux.exists_inc z
    obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := t)
    obtain ⟨x, rfl⟩ := e.surjective x
    let j : t.toLeft ⊕ V × Fin N → σ := Sum.elim (↑) (uncurry a)
    obtain ⟨z, (h : seriesRename O _ z = SerAux.inc O t (e x))⟩ := mem_range (.id O _) (seriesRename O (Sum.map j (id : V → V))) ((SerAux.inc O t).comp e.toAlgHom) (by
      rintro ⟨i | v, m⟩
      exacts [⟨Ser.X O (.inl (.inl ⟨i, by simpa⟩)), by simp [he, j]⟩, ⟨Ser.X O (.inr v), by simp [he]⟩]) x
    have c : (seriesRename O (Sum.map j (id : V → V))).comp (seriesRename O .inl) = (seriesRename O .inl).comp (seriesRename O j) := Ser.hom_ext _ _ (by simp)
    rw [← h]
    exact this (Φ.comp (seriesRename O (Sum.map j id)).toRingHom) (fun v i => .inr (v, i)) (fun z => (congrArg (fun f => Φ (f z) ∈ M) c).mpr (hl _)) (by simpa using hr)
      (by simpa [j] using rel) z inferInstance
  have := Rep.isCompleteNoetherianLocal_series_of_finite (O := O) (σ := σ)
  have := Rep.isCompleteNoetherianLocal_series_of_finite (O := O) (σ := σ ⊕ V)
  have := Fintype.ofFinite (σ ⊕ V)
  obtain ⟨L, _, π, e, su, inj, rfl⟩ : ∃ (L : Type) (_ : CommRing L) (π : _ →+* L) (e : L →+* Q), Surjective π ∧ Injective e ∧ Φ = e.comp π :=
    ⟨_, inferInstance, Φ.rangeRestrict, Φ.range.subtype, Φ.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  have := e.domain_nontrivial
  have := isCNL_of_surjective_of_nontrivial π su
  have := IsLocalHom.of_surjective π su
  let _ := (π.comp (seriesRename O Sum.inl).toRingHom).toAlgebra
  have al (z) : algebraMap (Ser O σ) L z = π (seriesRename O .inl z) := rfl
  have : IsLocalHom (algebraMap (Ser O σ) L) := ⟨fun _ u => (u.of_map π _).of_map (seriesRename O Sum.inl) _⟩
  have sm (i) : π (Ser.X O (.inl i)) ∈ (maximalIdeal _).map (algebraMap (Ser O σ) L) := by
    simpa [al] using Ideal.mem_map_of_mem (algebraMap (Ser O σ) L) (Ser.X_mem i)
  refine Algebra.adjoin_le (R := Ser O σ) (S := ⟨(M.comap e).toSubsemiring, hl⟩) ?_ (adjoin_top (fun i => π (Ser.X O i)) ?_ (su.forall.2 fun q => ?_) (π z))
  · rintro _ ⟨i | v, rfl⟩
    exacts [show e (π _) ∈ M by simpa using hl (Ser.X O i), hr v]
  · rintro (i | v)
    · exact ⟨by simpa [al] using isIntegral_algebraMap (A := L) (x := Ser.X O i), Ideal.le_radical (sm i)⟩
    have r := (map_eq_zero_iff e inj).1 (rel v)
    simp only [map_add, map_pow, map_sum, map_mul] at r
    refine ⟨⟨X ^ N + ∑ i, Polynomial.C (Ser.X O (a v i)) * X ^ i.1, monic_X_pow_add (degree_sum_fin_lt _), by simpa [eval₂_finsetSum, al] using r⟩, N, ?_⟩
    rw [eq_neg_of_add_eq_zero_left r]
    exact neg_mem (sum_mem fun i _ => Ideal.mul_mem_right _ _ (sm _))
  · refine ⟨algebraMap O _ (Ser.const O q), ?_⟩
    simpa [al, Ideal.map_span, ← Set.range_comp, comp_def] using Ideal.mem_map_of_mem π (Ser.sub_const_mem q)

end ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas

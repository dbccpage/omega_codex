import Mathlib
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
open Module Function TensorProduct
variable {R V W ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Fintype ι] {n : ℕ}

variable (R V n) in
structure Bundle : Prop where
  fin : Module.Finite R V
  proj : Projective R V
  alt : ∀ (ω : V [⋀^Fin (n + 1)]→ₗ[R] R) z, ω z = 0
  rank : ∀ (I : Ideal R) [I.IsMaximal], rankAtStalk V ⟨I, inferInstance⟩ = n

theorem bundle [Module.Finite R V] [Projective R V] {J : Type} {g : J → R} {s : J → ι → V} (t : Ideal.span (Set.range g) = ⊤)
    (h : ∀ i x, ∃ d : ι → R, g i • x = ∑ σ, d σ • s i σ) (pt : ∀ I : Ideal R, I ≠ ⊤ →
      ∃ (k : Type) (_ : Field k) (_ : Algebra R k), I ≤ RingHom.ker (algebraMap R k) ∧ finrank k (k ⊗[R] V) = Fintype.card ι) : Bundle R V (Fintype.card ι) := by
  refine ⟨‹_›, ‹_›, fun ω z => (⊥ : Ideal R).mem_of_span_eq_top_of_smul_pow_mem _ t _ ?_, fun I hI => ?_⟩
  · rintro ⟨_, i, rfl⟩
    choose d hd using h i
    have : ω.compLinearMap (Fintype.linearCombination R (s i)) = 0 := (Pi.basisFun R ι).ext_alternating fun v h => by simpa using Fintype.card_le_of_injective v h
    exact ⟨Fintype.card ι + 1, by simpa [Fintype.linearCombination_apply, ← hd, ω.map_smul_univ] using DFunLike.congr_fun this (d ∘ z)⟩
  · obtain ⟨k, _, _, le, e⟩ := pt I hI.ne_top
    rw [show (⟨I, inferInstance⟩ : PrimeSpectrum R) = .comap (algebraMap R k) ⊥ from PrimeSpectrum.ext (hI.eq_of_le (RingHom.ker_ne_top _) le),
      ← rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free, e]; rfl

theorem Bundle.exists_up (h : Bundle R V n) : ∃ e : (V [⋀^Fin n]→ₗ[R] R) ≃ₗ[R] (V × R) [⋀^Fin (n + 1)]→ₗ[R] R,
    ∀ v z, e v (Matrix.vecCons (0, 1) z) = v fun i => (z i).1 := by
  obtain ⟨e, he⟩ : ∃ e : (V [⋀^Fin n]→ₗ[R] R) →ₗ[R] (V × R) [⋀^Fin (n + 1)]→ₗ[R] R, ∀ v z, e v (Matrix.vecCons (0, 1) z) = v fun i => (z i).1 := by
    obtain ⟨c, hc⟩ : ∃ c : (V [⋀^Fin n]→ₗ[R] R) →ₗ[R] (V × R) [⋀^Fin n]→ₗ[R] R, ∀ v, c v = v.compLinearMap (.fst R V R) :=
      ⟨⟨⟨fun v => v.compLinearMap (.fst R V R), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
    refine ⟨AlternatingMap.alternatizeUncurryFinLM ∘ₗ LinearMap.smulRightₗ (.snd R V R) ∘ₗ c, fun v z => ?_⟩
    refine (AlternatingMap.alternatizeUncurryFin_apply _ _).trans ((Fintype.sum_eq_single 0 fun i hi => ?_).trans (by simp [hc]))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi.symm
    simp [hc, v.map_coord_zero (m := fun j => (i.removeNth (Matrix.vecCons ((0, 1) : V × R) z) j).1) j (by simp [Fin.removeNth, hj])]
  have inj : ∀ ω : (V × R) [⋀^Fin (n + 1)]→ₗ[R] R, (∀ z : _ → V, ω (Matrix.vecCons (0, 1) fun i => (z i, 0)) = 0) → ω = 0 := fun ω z => by
    refine AlternatingMap.coe_multilinearMap_injective (MultilinearMap.ext_of_span_eq_top (g := fun _ (x : {x : V × R // x ≠ (0, 1) → x = (x.1, 0)}) => x.1)
      (fun _ => Submodule.eq_top_iff'.2 fun x => ?_) fun g => show ω _ = 0 from ?_)
    · rw [show x = (x.1, 0) + x.2 • (0, 1) by simp]
      exact add_mem (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    by_contra ne
    by_cases! c : ∀ i, (g i).1 ≠ (0, 1)
    · exact ne ((congrArg ω (funext fun i => (g i).2 (c i))).trans (h.alt (ω.compLinearMap (.inl R V R)) _))
    obtain ⟨i, hi⟩ := c
    refine ne ?_
    rw [show (fun i => (g i).1) = i.insertNth (0, 1) fun j => ((g (i.succAbove j)).1.1, 0) from Fin.eq_insertNth_iff.2
      ⟨hi, funext fun j => (g _).2 fun e => ne (ω.map_eq_zero_of_eq _ (e.trans hi.symm) (i.succAbove_ne j))⟩, ω.map_insertNth, z, smul_zero]
  exact ⟨.ofBijective e ⟨fun a b h => AlternatingMap.ext fun z => by simpa [he] using DFunLike.congr_fun h (Matrix.vecCons (0, 1) fun i => (z i, 0)),
    fun ω => ⟨(ω.curryLeft (0, 1)).compLinearMap (.inl R V R), sub_eq_zero.1 (inj _ (by simp [he]))⟩⟩, he⟩

variable (ι) in
def HasDet (A : W →ₗ[R] V) (w : R) : Prop := ∃ e : (V [⋀^ι]→ₗ[R] R) ≃ₗ[R] W [⋀^ι]→ₗ[R] R, ∀ v x, v (A ∘ x) = w * e v x

theorem hasDet_one {A : V →ₗ[R] V} (h : ∀ x, A x = x) : HasDet ι A 1 := ⟨.refl R _, by simp [comp_def, h]⟩
theorem HasDet.comp {U : Type} [AddCommGroup U] [Module R U] {A : W →ₗ[R] V} {B : U →ₗ[R] W} {D : U →ₗ[R] V} {a b} :
    HasDet ι A a → HasDet ι B b → (∀ x, A (B x) = D x) → HasDet ι D (a * b) := fun ⟨e, h⟩ ⟨f, k⟩ c =>
  ⟨e.trans f, fun v x => by rw [mul_assoc, e.trans_apply, ← k, ← h]; simp [comp_def, c]⟩

theorem hasDet (hV : Bundle R V (Fintype.card ι)) (hW : Bundle R W (Fintype.card ι)) {A : W →ₗ[R] V} {w : R} (q : V →ₗ[R] R ⧸ Ideal.span {w})
    (ex : LinearMap.ker q = LinearMap.range A) (a : V → R) (y : V → W) (ha : ∀ x, q x = Ideal.Quotient.mk _ (a x)) (hy : ∀ x, A (y x) = w • x)
    (pt : ∀ I : Ideal R, I ≠ ⊤ → w ∈ I → (∃ x, a x ∉ I) ∧ ∀ x, a x - 1 ∈ I → y x ∉ I • (⊤ : Submodule R W)) : HasDet ι A w := by
  have := hV.fin; have := hV.proj; have := hW.fin; have := hW.proj
  obtain ⟨x, hx⟩ : ∃ x, q x = Ideal.Quotient.mk _ 1 := by_contra fun n =>
    (pt ((LinearMap.range q).comap (Submodule.mkQ _)) ((Ideal.ne_top_iff_one _).2 n) ⟨0, by simp⟩).1.elim fun x h => h ⟨x, ha x⟩
  obtain ⟨b, _, ⟨φ, rfl⟩, e : b * w + φ (y x) = 1⟩ := (Ideal.mem_span_singleton_sup (x := 1) (y := w) (I := LinearMap.range (Dual.eval R W (y x)))).1 (by_contra fun n =>
    (pt _ ((Ideal.ne_top_iff_one _).2 n) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w))).2 x (Ideal.mem_sup_left (Ideal.Quotient.eq.1 ((ha x).symm.trans hx))) (by
      obtain ⟨s, hs⟩ := hW.proj.out
      refine Set.mem_of_eq_of_mem (hs (y x)).symm ?_
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (Ideal.mem_sup_right ⟨Finsupp.lapply i ∘ₗ s, rfl⟩) trivial))
  obtain ⟨M, hM⟩ : ∃ M : (W × R) ≃ₗ[R] V × R, ∀ z t, M (z, t) = (A z + t • -x, φ z + t * b) := by
    refine ⟨.ofBijective ((A.prod φ).coprod (.toSpanSingleton R _ (-x, b))) (Module.bijective_of_surjective_of_rankAtStalk_eq (fun ⟨v, t⟩ => ?_)
      fun I _ => by simp only [rankAtStalk_prod, Pi.add_apply, hV.rank, hW.rank]), fun _ _ => rfl⟩
    obtain ⟨z, hz⟩ := ex.le (show q (v - a v • x) = 0 by simp [hx, ha v, Algebra.smul_def])
    obtain ⟨r, rfl⟩ := add_left_surjective (φ z - a v * b) t
    refine ⟨(z + r • y x, r * w - a v), ?_⟩
    ext <;> simp [hz, hy]; module; linear_combination r * e
  obtain ⟨u, hu⟩ := hV.exists_up
  obtain ⟨u', hu'⟩ := hW.exists_up
  obtain ⟨E, hE⟩ : HasDet (Fin (Fintype.card ι)) A w := ⟨u ≪≫ₗ AlternatingMap.domLCongr R R _ R M.symm ≪≫ₗ u'.symm, fun v z => by
    obtain ⟨ω, h⟩ : ∃ ω, ω = (u v).compLinearMap M.toLinearMap := ⟨_, rfl⟩
    have h1 := hu' (u'.symm ω) fun i => (z i, 0)
    have h2 : ω (Matrix.vecCons (y x, 0) fun i => (z i, 0)) = 0 := (congrArg ω (funext (Fin.cases (by simp) (by simp)))).trans
      (hW.alt (ω.compLinearMap (.inl R W R)) (Matrix.vecCons (y x) z))
    have h3 : ω (Matrix.vecCons ((y x, 0) + w • (0, 1)) fun i => (z i, 0)) = v (A ∘ z) := by
      refine .trans ?_ (hu v fun i => (A (z i), φ (z i)))
      rw [h, AlternatingMap.compLinearMap_apply]
      exact congrArg _ (funext (Fin.cases (by simp [hM, hy]; linear_combination e) (by simp [hM])))
    rw [u'.apply_symm_apply] at h1
    rw [← h3, ω.map_vecCons_add, ω.map_vecCons_smul, h2, h1, zero_add, h]; rfl⟩
  have o := Fintype.equivFin ι
  exact ⟨AlternatingMap.domDomCongrₗ R o ≪≫ₗ E ≪≫ₗ AlternatingMap.domDomCongrₗ R o.symm, by simp [← hE, comp_def]⟩

end ArtinSoluble.L.Blk.BlockBundleRank

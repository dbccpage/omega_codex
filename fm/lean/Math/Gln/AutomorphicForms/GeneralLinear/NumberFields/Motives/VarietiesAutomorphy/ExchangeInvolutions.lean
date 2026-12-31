import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.SpreadingOut

open NumberField MvPolynomial Matrix GaussianVarieties GaussianVarieties.Weil
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem mem_of_eval {P : Factor} {g : MvPolynomial P.Var Qbar} (h : ∀ x ≠ 0, (∀ f ∈ P.eqs, aeval x f = 0) → eval x g = 0) :
    g ∈ Ideal.span (MvPolynomial.map (Int.castRingHom Qbar) '' P.eqs) := by
  have := (obj P).e.reduce_eq_zero.1 <| Jets.eq_zero_of_eval (e := (obj P).e) (a := (obj P).e.reduce (rename (Sigma.mk ()) g)) fun q => by
    rw [Jets.ofCoords_reduce, eval_rename]
    exact h _ (q ()).2.1 (q ()).2.2
  replace this := Ideal.mem_map_of_mem (rename (R := Qbar) (τ := P.Var) fun v : P.blocks.Var => v.2) (Blocks.ideal_eq_iSup.le this)
  rw [rename_rename, Ideal.map_iSup] at this
  refine (iSup_le fun i => Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun f m => ?_ : _ ≤ Ideal.span _) (rename_id_apply g ▸ this)
  rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename]
  exact (rename_id_apply f).symm ▸ m

theorem mem_of_map {σ k E : Type} [Field k] [Field E] [Algebra k E] {T : Set (MvPolynomial σ k)} {g}
    (h : MvPolynomial.map (algebraMap k E) g ∈ Ideal.span (MvPolynomial.map (algebraMap k E) '' T)) : g ∈ Ideal.span T := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k E).injective)
  have ex (u : MvPolynomial σ E) : ∃ v : MvPolynomial σ k, ∀ d, v.coeff d = l (u.coeff d) :=
    ⟨∑ d ∈ u.support, monomial d (l (u.coeff d)), fun d => by simp +contextual [coeff_monomial]⟩
  choose Λ hΛ using ex
  have key {f} (m : f ∈ Ideal.span (MvPolynomial.map (algebraMap k E) '' T)) : ∀ u, Λ (u * f) ∈ Ideal.span T := by
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨t, m, rfl⟩ := m
      refine fun u => Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun d => ?_) (Ideal.mul_mem_left _ (Λ u) (Ideal.subset_span m))
      simp only [hΛ, coeff_mul, map_sum, coeff_map]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    | zero => exact fun u => Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun d => by simp [hΛ]) (zero_mem _)
    | add f g _ _ a b => exact fun u => Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun d => by simp [hΛ, mul_add]) (add_mem (a u) (b u))
    | smul f g _ b => exact fun u => by simpa only [smul_eq_mul, mul_assoc] using b (u * f)
  exact Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun d => by simpa [hΛ, coeff_map] using (LinearMap.congr_fun hl _).symm) (key h 1)

theorem map_subst {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B] (h : A →+* B) (M : Matrix ι ι A) (f : MvPolynomial ι ℤ) :
    MvPolynomial.map h (Count.subst M (MvPolynomial.map (Int.castRingHom A) f)) = Count.subst (M.map h) (MvPolynomial.map (Int.castRingHom B) f) := by
  induction f using MvPolynomial.induction_on <;> simp_all [Count.subst, Algebra.smul_def]

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {P : Factor} {W : Matrix (Slot K × ι) P.Var Qbar} {C : Matrix P.Var (Slot K × ι) Qbar}

theorem sub_mul_swapAt (h : W * C = 1) (f : Slot K × ι → Slot K × ι) (U) :
    W.submatrix f id * swapAt W C U = W.submatrix (fun x => (((f x).1.1, xor (f x).1.2 (decide ((f x).1.1 ∈ U))), (f x).2)) id := by
  have : W.submatrix f id * swapAt W C U = (W * swapAt W C U).submatrix f id := rfl
  rw [this, swapAt, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rfl

theorem s_swap : St_swap := by
  intro K ι _ _ _ S P W C m
  have one : swapAt W C ∅ = 1 := by simpa [swapAt] using! m.right
  have mul (U U') : swapAt W C U * swapAt W C U' = swapAt W C (symmDiff U U') := by
    rw [swapAt, Matrix.mul_assoc, sub_mul_swapAt m.left, swapAt]
    congr 2 with ⟨⟨τ, ε⟩, i⟩ : 1
    by_cases τ ∈ U <;> by_cases τ ∈ U' <;> simp [Finset.mem_symmDiff, *]
  refine ⟨one, fun U => ?_⟩
  have sq : swapAt W C U * swapAt W C U = 1 := by rw [mul, symmDiff_self]; exact one
  refine ⟨⟨sq, fun f hf => mem_of_eval fun x x0 hx => ?_⟩, mul U, fun σ => ?_⟩
  · obtain ⟨s, pts⟩ := m.points
    replace pts := pts Qbar ⊤ id (fun τ => τ.comp (algebraMap _ K)) ⟨Subring.subtype _, fun _ => rfl⟩ (fun _ _ => trivial) fun _ _ => rfl
    simp only [Matrix.map_id] at pts
    obtain ⟨⟨τ, ε⟩, off, on⟩ := (pts x x0).1 hx
    have ne : swapAt W C U *ᵥ x ≠ 0 := fun z => x0 (by rw [← one_mulVec x, ← sq, ← mulVec_mulVec, z, mulVec_zero])
    have w (t : Slot K) (i) : (W *ᵥ swapAt W C U *ᵥ x) (t, i) = (W *ᵥ x) ((t.1, xor t.2 (decide (t.1 ∈ U))), i) := by
      rw [mulVec_mulVec, show W * swapAt W C U = _ from sub_mul_swapAt m.left id U]
      rfl
    have := (pts _ ne).2 ⟨(τ, xor ε (decide (τ ∈ U))), fun t n i => (w t i).trans (off _ (fun z => n (by cases z; simp)) i), fun g k => by simpa [w] using on g k⟩ f hf
    rw [← coe_aeval_eq_eval]
    refine (Count.aeval_subst _ x _).trans ?_
    simpa [aeval_def, eval_map] using! this
  · let t (x : Slot K × ι) : Slot K × ι := ((σ.toRingHom.comp x.1.1, x.1.2), x.2)
    have conj : W.map σ.toRingHom = W.submatrix t id := Matrix.ext fun _ _ => m.conj ..
    have inv : C.map σ.toRingHom * W.submatrix t id = 1 := by rw [← conj, ← Matrix.map_mul, m.right]; simp
    have inj : Function.Injective (σ.toRingHom.comp : (K →+* Qbar) → _) := fun a b h => RingHom.ext fun x => σ.injective (RingHom.congr_fun h x)
    rw [← Matrix.one_mul (swapAt W C (U.image _)), ← inv, Matrix.mul_assoc, sub_mul_swapAt m.left]
    refine (Matrix.map_mul (f := σ.toRingHom)).trans (congrArg _ (Matrix.ext fun x a => (m.conj ..).trans ?_))
    simp only [submatrix_apply, t, inj.mem_finset_image]

open Setting Ground in
theorem s_meet [Ground] : St_meet := by
  intro P M st
  obtain ⟨s, hs⟩ := spread_int (P.finite.image fun f => Count.subst M (MvPolynomial.map (Int.castRingHom Qbar) f)) (Set.image_subset_iff.2 st.mem)
  refine ⟨s ∪ Finset.univ.image fun t : _ × _ => M t.1 t.2, fun x O r ⟨acts, ⟨h, red⟩, ker, raise⟩ fix => ?_⟩
  have sub (a k) := (raise a k 0).1
  simp only [pow_zero, map_one, RingAut.one_apply] at sub
  have ent (a b) : M a b ∈ s ∪ Finset.univ.image fun t : _ × _ => M t.1 t.2 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))
  let M₀ : Matrix P.Var P.Var O := fun a b => ⟨_, sub _ (ent a b)⟩
  let i := algebraMap (ZMod x.1.1.1) (ZModAlgebraicClosure x.1.1)
  have ex (a b) : ∃ n : ℤ, (n : ZModAlgebraicClosure x.1.1) = r (M a b) := by
    obtain ⟨n, hn⟩ := GaussianCohomology.Weil.exists_of_pow_card i (c := r (M a b)) (by simpa [show gal x.2 (M a b) = M a b from congrFun₂ fix a b] using (raise _ (ent a b) 1).2)
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
    exact ⟨n, by simpa using hn⟩
  choose B hB using ex
  have eq : (Matrix.map B (Int.cast : ℤ → ZMod x.1.1.1)).map i = M₀.map h := Matrix.ext fun a b => (map_intCast i (B a b)).trans ((hB a b).trans (red (M₀ a b)).symm)
  have sq : M₀ * M₀ = 1 := Matrix.map_injective O.subtype_injective (Matrix.map_mul.trans (st.sq.trans (by simp)))
  refine ⟨B, ⟨⟨Matrix.map_injective i.injective (Matrix.map_mul.trans ?_), fun f m => mem_of_map (E := ZModAlgebraicClosure x.1.1) ?_⟩, O, acts, fun a b => ?_⟩, Matrix.ext hB⟩
  · rw [eq, ← Matrix.map_mul, sq]; simp
  · rw [map_subst, map_image_int, eq, ← map_subst]
    exact hs O (fun a k => sub a (Finset.mem_union_left _ k)) _ h _ ⟨f, m, (map_subst O.subtype M₀ f).symm⟩
  · obtain ⟨c, m, z⟩ := ker _ (M₀ a b - B a b).2 ((red _).symm.trans (by rw [map_sub, map_intCast, hB, red, sub_self]))
    exact ⟨c, m, by rw [← z]; simp [M₀]⟩

end GeneralLinearForms.Link.VarietiesAutomorphy

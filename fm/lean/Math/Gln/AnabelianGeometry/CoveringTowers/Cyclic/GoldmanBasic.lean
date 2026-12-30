import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Goldman

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Goldman

open TensorProduct Polynomial

variable {S O : Type} [CommRing S] [Ring O] [Algebra S O] {tr : O →ₗ[S] S}

section BaseChange

variable {S' O' : Type} [CommRing S'] [Ring O'] [Algebra S' O'] {tr' : O' →ₗ[S'] S'}

theorem map_mem (φ : S →+* S') (f : O →+* O') (hf : ∀ (a : S) w, f (a • w) = φ a • f w)
    (htr : ∀ w, tr' (f w) = φ (tr w)) (hspan : Submodule.span S' (Set.range f) = ⊤) {s : S}
    (hs : s ∈ goldmanIdeal tr) : φ s ∈ goldmanIdeal tr' := by
  obtain ⟨ι, _, z, z', h⟩ := hs
  refine ⟨ι, inferInstance, fun i => f (z i), fun i => f (z' i), fun w => ?_⟩
  have hw : w ∈ Submodule.span S' (Set.range f) := hspan ▸ trivial
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w, rfl⟩ := hw
    exact ⟨by simpa [hf, htr] using congrArg f (h w).1,
      by simpa [hf, ← htr] using congrArg f (h w).2⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add, add_mul, map_add, add_smul, smul_add, Finset.sum_add_distrib, hx.1, hx.2,
      hy.1, hy.2, and_self]
  | smul a x _ hx =>
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_assoc, ← Finset.smul_sum, hx.1, hx.2]
    exact ⟨trivial, smul_comm _ _ _⟩

variable (S') [Algebra S S']

theorem algebraMap_mem {s : S} (hs : s ∈ goldmanIdeal tr) :
    algebraMap S S' s ∈ goldmanIdeal (Module.Dual.baseChange S' tr) := by
  refine map_mem (algebraMap S S') Algebra.TensorProduct.includeRight.toRingHom (by simp)
    (by simp [Algebra.smul_def]) (Submodule.eq_top_iff'.2 fun w => ?_) hs
  induction w with
  | tmul a w =>
    rw [tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  | add _ _ hx hy => exact add_mem hx hy

theorem one_mem_baseChange {s : S} (hs : s ∈ goldmanIdeal tr) (hu : IsUnit (algebraMap S S' s)) :
    1 ∈ goldmanIdeal (Module.Dual.baseChange S' tr) :=
  (Ideal.eq_top_iff_one _).1 (Ideal.eq_top_of_isUnit_mem _ (algebraMap_mem S' hs) hu)

theorem baseChange_comm (hc : ∀ a b, tr (a * b) = tr (b * a)) (a b : S' ⊗[S] O) :
    Module.Dual.baseChange S' tr (a * b) = Module.Dual.baseChange S' tr (b * a) := by
  induction a with
  | add _ _ hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
  | tmul s a =>
    induction b with
    | add _ _ hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
    | tmul t b => simp [hc a b, mul_comm]

end BaseChange

theorem smul_mem_of_forall_mem {s : S} (hs : s ∈ goldmanIdeal tr) {P : Ideal S} {w : O}
    (h : ∀ y, tr (y * w) ∈ P) : s • w ∈ P • (⊤ : Submodule S O) := by
  obtain ⟨ι, _, z, z', hz⟩ := hs
  rw [← (hz w).2]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (h _) trivial

theorem projective (h : 1 ∈ goldmanIdeal tr) : Module.Projective S O := by
  obtain ⟨ι, _, z, z', hz⟩ := h
  exact .of_split (LinearMap.pi fun i => tr ∘ₗ LinearMap.mulLeft S (z' i))
    (Fintype.linearCombination S z) (LinearMap.ext fun w => by
      simpa [Fintype.linearCombination_apply] using (hz w).2)

variable [Module.Finite S O]

theorem trace_mulLeftRight [Module.Free S O] (hc : ∀ a b, tr (a * b) = tr (b * a))
    (h : 1 ∈ goldmanIdeal tr) (a b : O) :
    LinearMap.trace S O (LinearMap.mulLeftRight S (a, b)) = tr a * tr b := by
  obtain ⟨ι, _, z, z', hz⟩ := h
  have : LinearMap.mulLeftRight S (a, b) =
      ∑ i, (tr ∘ₗ LinearMap.mulLeft S (z' i)).smulRight (a * z i * b) := by
    ext w
    simpa [Finset.mul_sum, Finset.sum_mul] using congrArg (a * · * b) (hz w).2.symm
  simpa [this, Finset.mul_sum, hc (z' _), mul_assoc, mul_comm] using
    congrArg (fun w => tr (a * w)) (hz b).1

theorem projective_module (hc : ∀ a b, tr (a * b) = tr (b * a)) (h : 1 ∈ goldmanIdeal tr)
    (M : Type*) [AddCommGroup M] [Module S M] [Module O M] [IsScalarTower S O M]
    [Module.Projective S M] : Module.Projective O M := by
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (LinearMap.range tr) (⊤ : Submodule S O) Module.Finite.fg_top fun w _ => by
      simpa using smul_mem_of_forall_mem h (P := LinearMap.range tr) (w := w) fun _ => ⟨_, rfl⟩
  obtain ⟨ι, _, z, z', hz⟩ := h
  simp only [one_mul, one_smul] at hz
  have dual (w : O) : ∑ i, tr (w * z i) • z' i = w := by
    have (y : O) : tr (y * ∑ i, tr (w * z i) • z' i) = tr (y * w) := by
      simpa [Finset.mul_sum, hc y, mul_comm] using congrArg (fun x => tr (w * x)) (hz y).2
    rw [← (hz (∑ i, _)).2]
    simp only [this, (hz w).2]
  let π := Finsupp.linearCombination O (id : M → M)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (π.restrictScalars S) .id
    (Finsupp.linearCombination_id_surjective O M)
  have hg' (v : M) : π (g v) = v := LinearMap.congr_fun hg v
  refine .of_split (M := M →₀ O) ⟨⟨fun v => ∑ i, z i • u • g (z' i • v), fun _ _ => ?_⟩, fun a v => ?_⟩ π
    (LinearMap.ext fun v => ?_)
  · simp only [smul_add, map_add, Finset.sum_add_distrib]
  · trans ∑ i, ∑ j, tr (z' i * a * z j) • z i • u • g (z' j • v)
    · refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [smul_smul (z' i), ← dual (z' i * a)]
      simp only [Finset.sum_smul, map_sum, smul_assoc, map_smul, Finset.smul_sum,
        smul_comm (tr _) (z i), smul_comm (tr _) u]
    · rw [Finset.sum_comm]
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [smul_smul a, ← (hz (a * z j)).2]
      simp only [Finset.sum_smul, smul_assoc, mul_assoc]
  · change π (∑ i, z i • u • g (z' i • v)) = v
    simp only [map_sum, map_smul, hg']
    simp only [smul_smul, ← Finset.sum_smul, ← mul_assoc, (hz u).1, hu 1 trivial, one_smul]

section Field

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A] {t : A →ₗ[K] K}

theorem mul_mul_eq_smul [CharZero K] (hc : ∀ a b, t (a * b) = t (b * a)) (h : 1 ∈ goldmanIdeal t)
    {e : A} (he : e * e = e) (h1 : t e = 1) (w : A) : e * w * e = t (e * w) • e := by
  let π := LinearMap.mulLeftRight K (e, e) - (t ∘ₗ LinearMap.mulLeft K e).smulRight e
  have hπ (w : A) : π w = e * w * e - t (e * w) • e := rfl
  have idem : IsIdempotentElem π := LinearMap.ext fun w => by
    have hl : e * π w = π w := by simp [hπ, mul_sub, ← mul_assoc, he]
    have hr : π w * e = π w := by simp [hπ, sub_mul, mul_assoc, he]
    have h0 : t (π w) = 0 := by simp [hπ, h1, hc (e * w), ← mul_assoc, he]
    rw [Module.End.mul_apply, hπ, hl, hr, h0, zero_smul, sub_zero]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idem
    (by simp [π, trace_mulLeftRight hc h, he, h1])
  rw [← sub_eq_zero, ← hπ, this, LinearMap.zero_apply]

theorem exists_idempotent {z : A} {l : K} (hl : l ≠ 0) (hz : ∀ k, t (z ^ (k + 1)) = l ^ (k + 1)) :
    ∃ e : A, e * e = e ∧ t e = 1 := by
  have key (f : K[X]) : t (aeval z (f * X)) = (f * X).eval l := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [add_mul, map_add, eval_add, hf, hg]
    | monomial k a => simp [monomial_mul_X, ← Algebra.smul_def, hz]
  obtain ⟨n, g, hg, hm⟩ := WfDvdMonoid.max_power_factor
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) z)) irreducible_X
  obtain ⟨u, v, huv⟩ := (irreducible_X.coprime_iff_not_dvd.2 hg).pow_left (m := n + 1)
  have h0 : g.eval l = 0 := by
    have := key (minpoly K z)
    rw [map_mul, minpoly.aeval, hm] at this
    simpa [hl] using this.symm
  refine ⟨aeval z (u * X ^ n * X), ?_, ?_⟩
  · have : u * X ^ n * X * (u * X ^ n * X) = u * X ^ n * X - u * v * X * minpoly K z := by
      rw [hm]
      linear_combination u * X ^ n * X * huv
    rw [← map_mul, this]
    simp
  · rw [key]
    simpa [h0, pow_succ, mul_assoc] using congrArg (eval l) huv

end Field

theorem isSplitAt_of_trace_pow (hc : ∀ a b, tr (a * b) = tr (b * a)) {P : Ideal S} [hP : P.IsPrime]
    [CharZero (S ⧸ P)] (h : ¬ goldmanIdeal tr ≤ P) {z : O} {l : S} (hl : l ∉ P)
    (hz : ∀ k, tr (z ^ (k + 1)) - l ^ (k + 1) ∈ P) : IsSplitAt tr P := by
  obtain ⟨s, hs, hsP⟩ := Set.not_subset.1 h
  let K := P.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (S ⧸ P) K)
  let f : O →ₐ[S] K ⊗[S] O := Algebra.TensorProduct.includeRight
  let t := Module.Dual.baseChange K tr
  have ht (w : O) : t (f w) = algebraMap S K (tr w) := by simp [t, f, Algebra.smul_def]
  have ker (a : S) : algebraMap S K a = 0 ↔ a ∈ P := Ideal.algebraMap_residueField_eq_zero
  obtain ⟨e, he, h1⟩ := exists_idempotent (t := t) (z := f z) (mt (ker l).1 hl) fun k => by
    rw [← map_pow, ht, ← map_pow, ← sub_eq_zero, ← map_sub, ker]
    exact hz k
  have one := mul_mul_eq_smul (t := t) (baseChange_comm K hc)
    (one_mem_baseChange K hs (Ne.isUnit (mt (ker s).1 hsP))) he h1
  have clear (x : K ⊗[S] O) : ∃ a ∉ P, ∃ w, f w = a • x := by
    induction x with
    | tmul k w =>
      obtain ⟨k, rfl⟩ := IsLocalRing.residue_surjective k
      obtain ⟨⟨b, a⟩, hk⟩ := IsLocalization.surj P.primeCompl k
      refine ⟨a, a.2, b • w, ?_⟩
      rw [map_smul, Algebra.TensorProduct.includeRight_apply, smul_tmul', smul_tmul',
        Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
      exact congrArg (fun k => IsLocalRing.residue _ k ⊗ₜ w) hk.symm
    | add x y hx hy =>
      obtain ⟨a, ha, v, hv⟩ := hx
      obtain ⟨b, hb, w, hw⟩ := hy
      exact ⟨a * b, hP.mul_notMem ha hb, b • v + a • w, by simp [hv, hw, smul_smul, mul_comm]⟩
  obtain ⟨a, ha, x, hx⟩ := clear e
  rw [← algebraMap_smul K] at hx
  refine ⟨s • x, ?_, fun w => ?_⟩
  · rw [map_smul]
    refine hP.mul_notMem hsP ?_
    rwa [← ker, ← ht, hx, map_smul, h1, smul_eq_mul, mul_one, ker]
  · have h0 : f (x * w * x - tr (x * w) • x) = 0 := by
      rw [map_sub, map_smul, ← algebraMap_smul K (tr _), ← ht]
      simp only [map_mul, hx, smul_mul_assoc, mul_smul_comm, map_smul, one, smul_eq_mul,
        smul_smul]
      exact sub_eq_zero.2 (congrArg (· • e) (by ring))
    convert Submodule.smul_mem _ s (smul_mem_of_forall_mem hs (P := P)
      (w := x * w * x - tr (x * w) • x) fun y => by rw [← ker, ← ht, map_mul, h0, mul_zero, map_zero])
      using 1
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    module

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Goldman

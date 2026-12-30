import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P.Disc IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O R A C ι : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R]
  [CommRing A] [Algebra (PadicAlgCl p) A] [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

structure IsDense (X : Set (R →ₐ[O] PadicAlgCl p)) : Prop where
  stable : ∀ g : PadicAlgCl p →ₐ[O] PadicAlgCl p, ∀ x ∈ X, g.comp x ∈ X
  dense : ∀ a, (∀ x ∈ X, x a = 0) → a = 0

variable [hO : IsInt p O] {X : Set (R →ₐ[O] PadicAlgCl p)}

theorem independent [Fintype ι] (hX : ∀ g : PadicAlgCl p →ₐ[O] PadicAlgCl p, ∀ x ∈ X, g.comp x ∈ X) {a : ι → R}
    (ha : ∀ c : ι → O, (∀ x ∈ X, x (∑ i, c i • a i) = 0) → c = 0) : LinearIndependent (PadicAlgCl p) fun i (x : X) => x.1 (a i) := by
  classical
  suffices ∀ (u : Finset ι) (t : ι → PadicAlgCl p), (∀ i ∉ u, t i = 0) → (∀ x ∈ X, ∑ i, t i * x (a i) = 0) → ∀ i, t i = 0 from
    Fintype.linearIndependent_iff.2 fun t h => this .univ t (by simp) fun x hx => by simpa using congr_fun h ⟨x, hx⟩
  intro u
  induction u using Finset.strongInduction with | _ u ih => ?_
  refine fun t hu h i => by_contra fun hi => ?_
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (‖t ·‖)
  have k0 := norm_pos_iff.1 ((norm_pos_iff.2 hi).trans_le (hk i))
  have h (x) (hx : x ∈ X) : ∑ i, t i / t k * x (a i) = 0 := by simp only [div_mul_eq_mul_div, ← Finset.sum_div, h x hx, zero_div]
  choose c hc using fun i => hO.fixed (c := t i / t k) ((norm_div _ _).trans_le (div_le_one_of_le₀ (hk i) (norm_nonneg _))) fun g =>
    sub_eq_zero.1 (ih (u.erase k) (Finset.erase_ssubset (not_not.1 (mt (hu k) k0))) (fun i => g (t i / t k) - t i / t k)
      (fun i hi => by by_cases e : i = k; exacts [by simp [e, k0], by simp [hu i (by simpa [e] using hi)]])
      (fun x hx => by simpa [sub_mul, h x hx] using congrArg g (h _ (hX g.symm x hx))) i)
  simpa [ha c fun x hx => by simpa [Algebra.smul_def, hc] using h x hx, k0] using hc k

variable [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [Nonempty (R →ₐ[O] O)]

theorem IsDense.exists_coords (hX : IsDense X) (n : ℕ) : ∃ (d : ℕ) (e : Fin d → R) (c : R → Fin d → O),
    (∀ a, a - ∑ k, c a k • e k ∈ maximalIdeal R ^ n) ∧
    ∀ k, (fun a => algebraMap O (PadicAlgCl p) (c a k)) ∈ Submodule.span (PadicAlgCl p) (DFunLike.coe '' X) := by
  classical
  have := hO.isPrincipalIdealRing_of_noetherian
  obtain ⟨s, hs⟩ := CA.chevalley (fun s : Finset X => s.inf fun x => RingHom.ker x.1) (Antitone.directed_ge fun _ _ => Finset.inf_mono)
    (eq_bot_iff.2 fun a ha => hX.dense a fun x hx => by simpa using Ideal.mem_iInf.1 ha {⟨x, hx⟩}) n
  obtain ⟨d, c, surj, ker⟩ : ∃ (d : ℕ) (c : R →ₗ[O] Fin d → O), Function.Surjective c ∧ ∀ a, c a = 0 ↔ ∀ x : s, x.1.1 a = 0 := by
    let π : R →ₗ[O] s → PadicAlgCl p := .pi fun x => x.1.1.toLinearMap
    choose m e he using fun x : s => pt_finite x.1.1 x.1.1.toRingHom Ideal.le_radical
    have : Module.Finite O π.range := Module.Finite.iff_fg.2 ((Submodule.fg_pi fun x : s =>
      (Submodule.fg_span (R := O) (Set.finite_range (e x))).map x.1.1.toLinearMap).of_le (by
        rintro _ ⟨a, rfl⟩ x -
        obtain ⟨c, hc⟩ := he x a
        exact ⟨_, (Submodule.mem_span_range_iff_exists_fun O).2 ⟨c, rfl⟩, hc⟩))
    have : Module.IsTorsionFree O (PadicAlgCl p) := Module.isTorsionFree_iff_algebraMap_injective.2 hO.inj
    obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := π.range)
    exact ⟨d, b.equivFun.toLinearMap ∘ₗ π.rangeRestrict, b.equivFun.surjective.comp π.surjective_rangeRestrict,
      fun a => b.equivFun.map_eq_zero_iff.trans (Subtype.ext_iff.trans funext_iff)⟩
  choose e he using fun k => surj (Pi.single k 1)
  have sec (t : Fin d → O) : c (∑ k, t k • e k) = t := funext fun k => by simp [he, Pi.single_apply]
  have rest (a) : c (a - ∑ k, c a k • e k) = 0 := by rw [map_sub, sec, sub_self]
  refine ⟨d, e, c, fun a => hs (Submodule.mem_finsetInf.2 fun x hx => (ker _).1 (rest a) ⟨x, hx⟩), fun k => ?_⟩
  have top := span_flip_eq_top_iff_linearIndependent.2 (independent (X := {x ∈ X | ∀ a, c a = 0 → x a = 0}) (a := e)
    (fun g x h => ⟨hX.stable g x h.1, fun a ha => by simp [h.2 a ha]⟩)
    fun t h => (sec t).symm.trans ((ker _).2 fun x => h _ ⟨x.1.2, fun a ha => (ker a).1 ha x⟩))
  let F := Fintype.linearCombination (PadicAlgCl p) fun k a => algebraMap O (PadicAlgCl p) (c a k)
  have := (Submodule.span_le (p := (Submodule.span (PadicAlgCl p) (DFunLike.coe '' X)).comap F)).2 (by
    rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨x, x.2.1, funext fun a => ?_⟩
    simpa [F, Fintype.linearCombination_apply, sub_eq_zero, Algebra.smul_def, flip, mul_comm] using x.2.2 _ (rest a))
    (top.ge (Submodule.mem_top (x := Pi.single k 1)))
  simpa [F] using this

theorem IsDense.eq_zero (hX : IsDense X) {e : ι → R} {c : ι → C} {M : ℝ} (hc : ∀ i, ‖c i‖ ≤ M)
    (h : ∀ x ∈ X, HasSum (fun i => algebraMap _ C (x (e i)) * c i) 0) {y : R → C} (hy : Lin p O y) {z : C}
    (hz : HasSum (fun i => y (e i) * c i) z) : z = 0 := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  by_contra z0
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt (norm_pos_iff.2 z0) |M|
  obtain ⟨n, hn⟩ := hy.cont ε hε
  obtain ⟨d, a, t, h1, h2⟩ := hX.exists_coords n
  have H (φ) (hφ : φ ∈ Submodule.span (PadicAlgCl p) (DFunLike.coe '' X)) : HasSum (fun i => algebraMap _ C (φ (e i)) * c i) 0 := by
    induction hφ using Submodule.span_induction with
    | mem _ k => obtain ⟨x, hx, rfl⟩ := k; exact h x hx
    | zero => simp
    | add _ _ _ _ a b => simpa [add_mul] using a.add b
    | smul r _ _ a => simpa [mul_assoc] using a.mul_left (algebraMap _ C r)
  have := hz.sub (hasSum_sum (s := .univ) fun k _ => (H _ (h2 k)).mul_right (y (a k)))
  simp only [zero_mul, Finset.sum_const_zero, sub_zero] at this
  refine lt.not_ge (norm_hasSum_le this (by positivity) fun i =>
    (congrArg norm ?_).trans_le (norm_mul_le_of_le ((hc i).trans (le_abs_self M)) (hn _ (h1 (e i)))))
  obtain ⟨y, rfl⟩ : ∃ y' : R →+ C, ⇑y' = y := ⟨.mk' y hy.add, rfl⟩
  simp only [map_sub, map_sum, hy.smul, mul_sub, Finset.mul_sum]
  exact congrArg₂ _ (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def]; ring)

def pair (l : A →ₗ[PadicAlgCl p] C) : A ⊗[PadicAlgCl p] C →ₗ[PadicAlgCl p] C := LinearMap.mul' _ C ∘ₗ l.rTensor C

@[simp] theorem pair_tmul (l : A →ₗ[PadicAlgCl p] C) (a c) : pair l (a ⊗ₜ c) = l a * c := rfl

def Null (e : ι → R) (c : ι → C) : Prop := ∀ n : ℕ, ∀ ε > 0, ∀ᶠ i in cofinite, e i ∈ maximalIdeal R ^ n ∨ ‖c i‖ ≤ ε

theorem Null.summable [CompleteSpace C] {e : ι → R} {c : ι → C} (h : Null e c) {M : ℝ} (hc : ∀ i, ‖c i‖ ≤ M) {y : R → C}
    (hy : Lin p O y) : Summable fun i => y (e i) * c i := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Metric.nhds_basis_ball.tendsto_right_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hy.bdd
  obtain ⟨a, a0, ha⟩ := exists_pos_mul_lt hε M
  obtain ⟨b, b0, hb⟩ := exists_pos_mul_lt hε N
  obtain ⟨n, hn⟩ := hy.cont a a0
  exact (h n b b0).mono fun i h => mem_ball_zero_iff.2 (h.elim (fun h => (norm_mul_le_of_le (hn _ h) (hc i)).trans_lt (by linarith))
    fun h => (norm_mul_le_of_le (hN _) h).trans_lt hb)

def Rep (f : R →+* A) (φ : (R →ₐ[O] PadicAlgCl p) → C) (w : A ⊗[PadicAlgCl p] C) : Prop :=
  ∃ (ι : Type) (e : ι → R) (c : ι → C) (M : ℝ), Null e c ∧ (∀ i, ‖c i‖ ≤ M) ∧
    (∀ x, HasSum (fun i => ptC C x (e i) * c i) (φ x)) ∧ ∀ l, HasSum (fun i => (l : A →ₗ[PadicAlgCl p] C) (f (e i)) * c i) (pair l w)

variable {f : R →+* A} {φ ψ : (R →ₐ[O] PadicAlgCl p) → C} {v w : A ⊗[PadicAlgCl p] C}

theorem Rep.add (h : Rep f φ v) (k : Rep f ψ w) : Rep f (φ + ψ) (v + w) := by
  obtain ⟨ι, e, c, M, he, hc, h1, h2⟩ := h
  obtain ⟨κ, e', c', M', he', hc', k1, k2⟩ := k
  refine ⟨_, Sum.elim e e', Sum.elim c c', max M M', fun n ε h => Set.finite_preimage_inl_and_inr.1 ⟨he n ε h, he' n ε h⟩,
    by simp [hc, hc'], fun x => HasSum.sum (h1 x) (k1 x), fun l => ?_⟩
  rw [map_add]
  exact HasSum.sum (h2 l) (k2 l)

theorem Rep.sum {s : Finset ι} {φ : ι → (R →ₐ[O] PadicAlgCl p) → C} {w : ι → A ⊗[PadicAlgCl p] C} (h : ∀ i ∈ s, Rep f (φ i) (w i)) :
    Rep f (∑ i ∈ s, φ i) (∑ i ∈ s, w i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, 0, 0, 0, by simp [Null], by simp, by simp, by simp⟩
  | cons i s hi ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

variable (hf : ∀ l : A →ₗ[PadicAlgCl p] C, Lin p O fun a => l (f a))
include hf

theorem Rep.mul [CompleteSpace C] (h : Rep f φ v) (k : Rep f ψ w) : Rep f (φ * ψ) (v * w) := by
  obtain ⟨ι, e, c, M, he, hc, h1, h2⟩ := h
  obtain ⟨κ, e', c', M', he', hc', k1, k2⟩ := k
  have null : Null (fun i : ι × κ => e i.1 * e' i.2) fun i => c i.1 * c' i.2 := fun n ε hε => by
    obtain ⟨a, a0, ha⟩ := exists_pos_mul_lt hε M'
    obtain ⟨b, b0, hb⟩ := exists_pos_mul_lt hε M
    exact (Set.Finite.prod (he n a a0) (he' n b b0)).subset fun i hi =>
      ⟨fun h => hi (h.imp (Ideal.mul_mem_right _ _) fun h => (norm_mul_le_of_le h (hc' _)).trans (by linarith)),
        fun h => hi (h.imp (Ideal.mul_mem_left _ _) fun h => (norm_mul_le_of_le (hc _) h).trans hb.le)⟩
  have bdd (i : ι × κ) := norm_mul_le_of_le (hc i.1) (hc' i.2)
  have fub {y : R → C} (hy : Lin p O y) {u : ι → C} {z} (h : HasSum (fun i => u i * c i) z)
      (k : ∀ i, HasSum (fun j => y (e i * e' j) * c' j) (u i)) : HasSum (fun i : ι × κ => y (e i.1 * e' i.2) * (c i.1 * c' i.2)) z := by
    obtain ⟨z', s⟩ := null.summable bdd hy
    rwa [h.unique (s.prod_fiberwise fun i => ((k i).mul_right (c i)).congr_fun fun _ => by ring)]
  refine ⟨_, _, _, _, null, bdd, fun x => fub (lin_pt C x) (u := fun i => ptC C x (e i) * ψ x)
    (((h1 x).mul_right (ψ x)).congr_fun fun _ => mul_right_comm _ _ _) fun i => ((k1 x).mul_left _).congr_fun (by simp [mul_assoc]), fun l => ?_⟩
  have e1 (a c) (w : A ⊗[PadicAlgCl p] C) : pair l (a ⊗ₜ c * w) = pair (l ∘ₗ LinearMap.mulLeft _ a) w * c := by
    induction w with
    | zero => simp
    | tmul _ _ => simp; ring
    | add _ _ a b => simp only [mul_add, add_mul, map_add, a, b]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : A →ₗ[PadicAlgCl p] C, ∀ a, Λ a = pair l (a ⊗ₜ 1 * w) :=
    ⟨pair l ∘ₗ LinearMap.mulRight _ w ∘ₗ (TensorProduct.mk _ A C).flip 1, fun _ => rfl⟩
  have e2 (v) : pair l (v * w) = pair Λ v := by
    induction v with
    | zero => simp
    | tmul _ _ => simp [hΛ, e1]
    | add _ _ a b => simp only [add_mul, map_add, a, b]
  rw [e2]
  exact fub (hf l) (h2 Λ) fun i => by simpa [hΛ, e1] using k2 (l ∘ₗ LinearMap.mulLeft _ (f (e i)))

theorem Rep.eq_zero (h : Rep f φ w) (hX : IsDense X) (h0 : ∀ x ∈ X, φ x = 0) : φ = 0 ∧ w = 0 := by
  classical
  obtain ⟨ι, e, c, M, -, hc, h1, h2⟩ := h
  have z (x) (hx : x ∈ X) : HasSum (fun i => algebraMap _ C (x (e i)) * c i) 0 := h0 x hx ▸ h1 x
  refine ⟨funext fun x => hX.eq_zero hc z (lin_pt C x) (h1 x), ?_⟩
  obtain ⟨α, b⟩ := Module.Free.exists_basis (R := PadicAlgCl p) (M := A)
  refine (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i =>
    Eq.trans ?_ (hX.eq_zero hc z (hf _) (h2 (Algebra.linearMap _ C ∘ₗ b.coord i))))
  clear h2
  induction w with
  | zero => simp
  | tmul _ _ => simp [Algebra.smul_def]
  | add _ _ a b => simp only [map_add, Finsupp.add_apply, a, b]

end ArtinSoluble.D.BoundaryPointRing

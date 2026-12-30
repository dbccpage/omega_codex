import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck Matrix Submodule
section
variable {A κ : Type} [CommRing A] {N : ℕ}
theorem gc_minor_of {v : Fin N → κ → A} [Nontrivial A] (h : LinearIndependent A v) : ∃ s : Fin N → κ, (of fun k j => v j (s k)).det ≠ 0 := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ N i =>
    obtain ⟨s, e⟩ := i (h.comp Fin.succ (Fin.succ_injective _))
    by_contra! c
    have := Fintype.linearIndependent_iff.1 h (fun j => (-1) ^ (j : ℕ) * (of fun k l => v (j.succAbove l) (s k)).det) (funext fun x => by
      rw [Finset.sum_apply, Pi.zero_apply, ← c (Fin.cons x s), det_succ_row_zero]
      exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _) 0
    exact e (by simpa using this)
theorem gc_lift {C ι n : Type} [CommRing C] [Fintype n] [DecidableEq n] [Nonempty n] (φ : A →+* C) (f : Function.Surjective φ) (L : (ι → Matrix n n A) →ₗ[A] Matrix n n A)
    (L0 : (ι → Matrix n n C) → Matrix n n C) (t : ∀ ξ, (L ξ).trace = 0) (e : ∀ ξ, L0 (fun i => (ξ i).map φ) = (L ξ).map φ) (s : ∀ W : Matrix n n C, W.trace = 0 → ∃ ξ, L0 ξ = W)
    (ξ0) (z : L0 ξ0 = 0) : ∃ ξ, L ξ = 0 ∧ (fun i => (ξ i).map φ) = ξ0 := by
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have l : ∀ ξ : ι → Matrix n n C, ∃ η : ι → Matrix n n A, (fun i => (η i).map φ) = ξ := fun ξ =>
    ⟨fun i => (ξ i).map (Function.surjInv f), funext fun i => Matrix.ext fun k l => Function.surjInv_eq f _⟩
  let π : Matrix n n A →ₗ[A] Matrix n n A := LinearMap.id - (traceLinearMap n A A).smulRight (single o o 1)
  have p : ∀ W : Matrix n n A, W.trace = 0 → W = ∑ x : n × n, W x.1 x.2 • π (single x.1 x.2 1) := fun W w => by
    simp only [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one, Fintype.sum_prod_type, ← matrix_eq_sum_single]
    simp [π, w]
  obtain ⟨r, r1, r2⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker φ) (N := L.range) (N' := π.range) (P := π.range)
    (Module.Finite.iff_fg.1 inferInstance) le_rfl (by
      rintro _ ⟨W, rfl⟩
      have w : (π W).trace = 0 := by simp [π]
      obtain ⟨ξ, x⟩ := s ((π W).map φ) (by rw [← AddMonoidHom.map_trace, w, map_zero])
      obtain ⟨η, rfl⟩ := l ξ
      rw [← add_sub_cancel (L η) (π W), p (π W - L η) (by rw [trace_sub, w, t, sub_zero])]
      exact add_mem_sup ⟨η, rfl⟩ (sum_mem fun y _ => smul_mem_smul ((RingHom.sub_mem_ker_iff φ).2 (congrFun₂ (x.symm.trans (e η)) _ _)) ⟨_, rfl⟩))
  choose ζ y using fun x : n × n => r2 (smul_mem_pointwise_smul _ r _ ⟨single x.1 x.2 1, rfl⟩)
  obtain ⟨η, rfl⟩ := l ξ0
  refine ⟨r • η - ∑ x : n × n, L η x.1 x.2 • ζ x, ?_, funext fun i => Matrix.ext fun k m => ?_⟩
  · simp only [map_sub, map_smul, map_sum, y, smul_comm _ r, ← Finset.smul_sum, ← p _ (t η), sub_self]
  · have : ∀ k m, φ (L η k m) = 0 := congrFun₂ ((e η).symm.trans z)
    simp [Finset.sum_apply, Matrix.sum_apply, this, (RingHom.sub_mem_ker_iff φ).1 r1]
variable [IsDomain A] {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
theorem gc_minor {v : Fin N → κ → A} : LinearIndependent A v ↔ ∃ s : Fin N → κ, (of fun k j => v j (s k)).det ≠ 0 :=
  ⟨gc_minor_of, fun ⟨s, h⟩ => .of_comp (LinearMap.funLeft A A s) (linearIndependent_cols_of_det_ne_zero h)⟩
def gcSat (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ s : A, s ≠ 0 ∧ s • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨t * s, mul_ne_zero c a, by
    rw [smul_add, mul_smul, mul_comm, mul_smul]; exact W.add_mem (W.smul_mem _ b) (W.smul_mem _ d)⟩
  smul_mem' c _ := fun ⟨s, a, b⟩ => ⟨s, a, by rw [smul_comm]; exact W.smul_mem c b⟩
theorem gc_sat_le {U W : Submodule A M} (h : U ≤ gcSat W) : gcSat U ≤ gcSat W := fun _ ⟨s, a, b⟩ =>
  let ⟨t, c, d⟩ := h b; ⟨t * s, mul_ne_zero c a, by rwa [mul_smul]⟩
theorem gc_rank_le {U W : Submodule A M} (h : U ≤ gcSat W) : Module.rank A U ≤ Module.rank A W := by
  by_contra! c
  obtain ⟨x, e⟩ := exists_smul_notMem_of_rank_lt (N := W.comap U.subtype)
    ((LinearMap.rank_le_of_injective (U.subtype.submoduleComap W) fun _ _ a => Subtype.ext (Subtype.ext (congrArg (·.1) a))).trans_lt c)
  obtain ⟨s, a, b⟩ := h x.2
  exact e s a b
theorem gc_cons {v : Fin N → M} (h : LinearIndependent A v) {x} (c : x ∉ gcSat (span A (Set.range v))) : LinearIndependent A (Fin.cons x v : Fin (N + 1) → M) :=
  .finCons' x v h fun s y m e => by_contra fun a => c ⟨s, a, by rw [eq_neg_of_add_eq_zero_left e]; exact neg_mem m⟩
theorem gc_pick {S : Set M} (h : N ≤ Module.rank A (span A S)) : ∃ v : Fin N → M, (∀ j, v j ∈ S) ∧ LinearIndependent A v := by
  induction N with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type⟩
  | succ N i =>
    obtain ⟨v, a, b⟩ := i (.trans (by simp) h)
    obtain ⟨x, m, c⟩ : ∃ x ∈ S, x ∉ gcSat (span A (Set.range v)) := by
      by_contra! c
      have := (h.trans (gc_rank_le (span_le.2 c))).trans_eq (rank_span b)
      rw [Cardinal.mk_range_eq _ b.injective, Cardinal.mk_fin] at this
      exact absurd (Nat.cast_le.1 this) (by simp)
    exact ⟨_, Fin.cases m a, gc_cons b c⟩
theorem gc_le_rank {U : Submodule A M} {v : Fin N → M} (h : LinearIndependent A v) (m : ∀ j, v j ∈ U) : N ≤ Module.rank A U := by
  simpa using (LinearIndependent.of_comp U.subtype (v := fun j => (⟨v j, m j⟩ : U)) h).cardinal_le_rank
theorem gc_full {U : Submodule A M} {v : Fin N → M} (h : LinearIndependent A v) (m : ∀ j, v j ∈ U) (r : Module.rank A U ≤ N) : U ≤ gcSat (span A (Set.range v)) := fun x u =>
  by_contra fun c => absurd (Nat.cast_le.1 ((gc_le_rank (gc_cons h c) (Fin.cases u m)).trans r)) (by simp)
theorem gc_le_sat {U W : Submodule A M} (h : W ≤ U) (a : Module.rank A U ≤ N) (b : N ≤ Module.rank A W) : U ≤ gcSat W := by
  obtain ⟨v, c, d⟩ := gc_pick (A := A) (N := N) (S := (W : Set M)) (by rwa [span_eq])
  exact (gc_full d (fun j => h (c j)) a).trans (gc_sat_le fun x m => ⟨1, one_ne_zero, W.smul_mem _ (span_le.2 (Set.range_subset_iff.2 c) m)⟩)
theorem gc_span (Φ : M →ₗ[A] κ → A) (f : Function.Injective Φ) {Z : Submodule A M} (r : Module.rank A Z = N) (S : Set M) :
    (Z ≤ gcSat (span A S) → ∃ (v : Fin N → M) (s : Fin N → κ), (∀ j, v j ∈ S) ∧ (of fun k j => Φ (v j) (s k)).det ≠ 0) ∧
    ∀ (v : Fin N → M) (s : Fin N → κ), (∀ j, v j ∈ Z) → (of fun k j => Φ (v j) (s k)).det ≠ 0 → Z ≤ gcSat (span A (Set.range v)) :=
  ⟨fun h => let ⟨v, a, b⟩ := gc_pick (r.ge.trans (gc_rank_le h)); let ⟨s, c⟩ := gc_minor_of (b.map' Φ (LinearMap.ker_eq_bot.2 f)); ⟨v, s, a, c⟩,
    fun _ s m h => gc_full (.of_comp Φ (gc_minor.2 ⟨s, h⟩)) m r.le⟩
theorem gc_fun (Φ : M →ₗ[A] κ → A) {B : Submodule A M} (k : B ≤ Φ.ker) {b : ℕ} (r : Module.rank A M = N + b) (r' : Module.rank A B = b) :
    (∀ S : Set M, ⊤ ≤ gcSat (span A S) → Φ.ker ≤ gcSat B → ∃ (v : Fin N → M) (s : Fin N → κ), (∀ j, v j ∈ S) ∧ (of fun k j => Φ (v j) (s k)).det ≠ 0) ∧
    ∀ (v : Fin N → M) (s : Fin N → κ), (of fun k j => Φ (v j) (s k)).det ≠ 0 → Φ.ker ≤ gcSat B := by
  have e := Φ.rank_range_add_rank_ker.trans r
  refine ⟨fun S t h => ?_, fun v s h => gc_le_sat k ?_ r'.ge⟩
  · obtain ⟨u, a, c⟩ := gc_pick (A := A) (N := N) (S := Φ '' S) (.trans (Cardinal.add_nat_le_add_nat_iff b |>.1 (e.ge.trans (add_le_add_right ((gc_rank_le h).trans r'.le) _)))
      (gc_rank_le (by
        rintro _ ⟨x, rfl⟩
        obtain ⟨s, a, m⟩ := t (mem_top (x := x))
        exact ⟨s, a, by rw [← map_smul, span_image]; exact mem_map_of_mem m⟩)))
    choose v a d using a
    obtain rfl : u = Φ ∘ v := funext fun j => (d j).symm
    exact let ⟨s, c⟩ := gc_minor_of c; ⟨v, s, a, c⟩
  · refine (Cardinal.add_nat_le_add_nat_iff N).1 ?_
    rw [add_comm, add_comm (b : Cardinal), ← e]
    exact add_le_add_left (gc_le_rank (U := Φ.range) (v := fun j => Φ (v j)) (gc_minor.2 ⟨s, h⟩) fun j => ⟨_, rfl⟩) _
variable {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] {g : ℕ}
omit [Nonempty n] [DecidableEq n] in
theorem gc_den [Finite ι] (ξ : ι → Matrix n n (FractionRing A)) : ∃ (s : A) (η : ι → Matrix n n A), s ≠ 0 ∧
    (fun i => (η i).map (algebraMap A _)) = algebraMap A (FractionRing A) s • ξ := by
  obtain ⟨s, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun x : ι × n × n => ξ x.1 x.2.1 x.2.2
  choose η h using h
  exact ⟨s, fun i k l => η (i, k, l), nonZeroDivisors.coe_ne_zero s, funext fun i => Matrix.ext fun k l => (h _).trans (Algebra.smul_def _ _)⟩
theorem gc_tr : Module.rank A (traceLinearMap n A A).ker = (Fintype.card n ^ 2 - 1 : ℕ) := by
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have := LinearMap.rank_eq_of_surjective (f := traceLinearMap n A A) fun x => ⟨single o o x, by simp⟩
  refine (Cardinal.add_nat_inj 1).1 ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.pow_pos Fintype.card_pos), add_comm]
  simpa [rank_matrix, sq] using this.symm
theorem gc_cm (f : Matrix n n A →ₗ[A] M) (h : ∀ Z, f Z = 0 ↔ ∃ s, Z = scalar n s) : Module.rank A f.range = (Fintype.card n ^ 2 - 1 : ℕ) := by
  have := f.rank_range_add_rank_ker
  rw [show f.ker = (scalarAlgHom n A).toLinearMap.range from Submodule.ext fun Z => (h Z).trans (exists_congr fun _ => eq_comm),
    rank_range_of_injective (scalarAlgHom n A).toLinearMap fun _ _ => scalar_inj.1] at this
  refine (Cardinal.add_nat_inj 1).1 ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.pow_pos Fintype.card_pos)]
  simpa [rank_matrix, sq] using this
def relationLinearisationMap (lk : LinearisedRelationProperties) (α β : Fin g → GL n A) : (Fin g ⊕ Fin g → Matrix n n A) →ₗ[A] Matrix n n A := IsLinearMap.mk' (RelationDerivative α β) (lk A n g α β).1
omit [Nonempty n] in
theorem gc_onto (lk : LinearisedRelationProperties) {α β : Fin g → GL n A} (r : rel α β = 1) (c : ∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s) (W : Matrix n n A) (w : W.trace = 0) :
    ∃ s : A, s ≠ 0 ∧ ∃ ξ, RelationDerivative α β ξ = s • W := by
  let f := algebraMap A (FractionRing A)
  have j : Function.Injective f.mapMatrix := (map_injective (m := n) (n := n) (IsFractionRing.injective A (FractionRing A)) :)
  let u := GeneralLinearGroup.map (n := n) f
  have e : ∀ i, vl (u ∘ α) (u ∘ β) i = f.mapMatrix (vl α β i) := by rintro (_ | _) <;> rfl
  have k := lk _ n g (u ∘ α) (u ∘ β)
  obtain ⟨ξ, x⟩ := (k.2.2.2.2.2 (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one])).2 (Field.toIsField _) (fun Z z => by
    obtain ⟨s, Y, a, b⟩ := gc_den fun _ : Unit => Z
    have b : f.mapMatrix (Y ()) = f s • Z := congrFun b ()
    obtain ⟨t, d⟩ := c (Y ()) fun i => j (by rw [map_mul, map_mul, b, ← e, smul_mul_assoc, mul_smul_comm, z])
    have : f s ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).2 a
    refine ⟨(f s)⁻¹ * f t, ?_⟩
    rw [← inv_smul_smul₀ this Z, ← b, d]
    ext k l
    by_cases k = l <;> simp [*]) (W.map f) (by rw [← AddMonoidHom.map_trace, w, map_zero])
  obtain ⟨s, η, a, b⟩ := gc_den ξ
  refine ⟨s, a, η, j (((lk A n g α β).2.2.1 _ f _ _ e η).symm.trans ?_)⟩
  rw [b, k.1.map_smul, x]
  ext k l
  simp [f]
theorem gc_rank (lk : LinearisedRelationProperties) {α β : Fin g → GL n A} (h : 1 ≤ g) (r : rel α β = 1) (c : ∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s) :
    Module.rank A (relationLinearisationMap lk α β).ker = ((2 * g - 1) * Fintype.card n ^ 2 + 1 : ℕ) := by
  have := (relationLinearisationMap lk α β).rank_range_add_rank_ker
  rw [le_antisymm (Submodule.rank_mono (s := (relationLinearisationMap lk α β).range) (t := (traceLinearMap n A A).ker) (by rintro _ ⟨ξ, rfl⟩; exact (lk A n g α β).2.1 ξ)) (gc_rank_le (W := (relationLinearisationMap lk α β).range) (gc_onto lk r c)), gc_tr, add_comm] at this
  refine (Cardinal.add_nat_inj _).1 (this.trans ?_)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← Nat.cast_add, add_assoc, Nat.add_sub_cancel' (Nat.pow_pos Fintype.card_pos), show 2 * (g + 1) - 1 = 2 * g + 1 from rfl]
  simp
  ring
end
end ProPGrothendieck.SurfaceGroupOuterActions.B

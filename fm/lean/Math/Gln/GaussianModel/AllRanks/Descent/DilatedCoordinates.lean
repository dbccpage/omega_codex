import Gln.GaussianModel.AllRanks.Descent.Periods
import Gln.GaussianModel.AllRanks.Line.PointAtInfinity
import Gln.GaussianModel.AllRanks.Line.GroupLaw

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology HaarGroup MeasureTheory

variable {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] {ι P I : Type} [Finite ι]

section
variable {G : HaarGroup} [Divisible G] [MulAction G P] [Points G P] {C : Curve Ω G P} [C.IsLine] {v : C.Var} {x : P}

def root (m : ℕ+) : G ≃ₜ* G := (Divisible.out (G := G) (m := m) (by simp)).choose.symm

theorem root_symm (m : ℕ+) (g : G) : (root m).symm g = g ^ (m : ℤ) := (Divisible.out (G := G) (m := m) (by simp)).choose_spec.2 g

@[simp] theorem root_one (g : G) : root 1 g = g := by simpa using (root_symm 1 (root 1 g)).symm

theorem exists_dilation (f : C.IsFull) (r : v.Rational x) (m : ℕ+) : ∃ ρ : v.Hom v (.ofEquiv (root m) 1 one_pos),
    ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.field A → ∀ g : G, v.val (g • x) (ρ.emb A) = v.val (root m g • x) A := by
  have mp := (Divisible.out (G := G) (m := m) (by simp)).choose_spec
  obtain ⟨ρ, -, val, -⟩ := v.exists_hom_of_surjective v _ (Level.surjective_ofEquiv (root m) 1 one_pos) (.refl _) (fun _ _ _ h => h) r r fun w => by
    obtain ⟨T, t, rfl, -⟩ := v.exists_frame w Set.countable_empty
    obtain ⟨U, ⟨_, a, b⟩, w, K⟩ := Curve.IsLine.dilate mp.1 mp.2 x T t.1
    exact ⟨U, (v.mem_frames_iff r).2 ⟨f _ a _ b, fun ψ => K ψ ▸ Curve.Ground.const_K t (r.div _)⟩, T, t.1, w.ge,
      by rw [root, scale_symm mp.1, w, one_mul], K⟩
  exact ⟨ρ, fun a g => by rw [← v.val_tr g x (ρ.field a), ρ.tr_eq trivial a, val (v.field_tr _ a), v.val_tr _ _ a]; rfl⟩

omit [Divisible G] in
include C in
variable (C x) in
theorem farAt_eq_cocompact : farAt G x = cocompact G := by
  ext s
  simp only [mem_farAt_iff, mem_cocompact, (C.smul_injective x).eq_iff]
  grind

omit [Divisible G] in
variable (v) in
theorem exists_not_const : ∃ A : Ω.Sub Unit, v.Subbundle₃ A ∧ ¬v.const A := by
  obtain ⟨T, m, w, -⟩ := v.exists_frame 2 Set.countable_empty
  obtain ⟨ψ, one⟩ := exists_profile_mass G zero_le_one
  refine ⟨_, v.subbundle_kernel m ψ, fun c => ?_⟩
  have := (v.const_iff.1 c).2
  norm_num [v.ht_K m, w, one, T.unit_pos.ne'] at this

theorem _root_.Maass.Descent.IsCoordinate.exists_dilate {j : SitedFieldEmbedding k₀ Ω} {φ} {A : ℤ → Ω.Sub ι} {b} (h : IsCoordinate v j φ x A b) (f : C.IsFull) (r : v.Rational x)
    (c : ∀ X : k₀.Sub ι, v.const (j X)) (m : ℕ+) :
    ∃ A', IsCoordinate v j φ x A' (fun g => b (root m g)) ∧ ∀ n (g : G), v.val (g • x) (A' n) = v.val (root m g • x) (A n) := by
  obtain ⟨ρ, val⟩ := exists_dilation f r m
  have fix {X : Ω.Sub ι} (c : v.const X) : ρ.emb X = X := by simpa only [v.val_const _ c, v.val_const _ (ρ.const c)] using val (v.const_le c) 1
  exact ⟨_, h.hom ρ (farAt_eq_cocompact C x ▸ (root m).toHomeomorph.map_cocompact.le) r (fun X => ⟨c X, fix (c X)⟩)
    fun A a => by simpa [fix (v.const_val r a)] using val a 1, fun n => val (h.bdl n).1⟩

end

variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V] [MeasureSpace V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] [MulAction (Shift V) P] [Points (Shift V) P] {C : Curve Ω (Shift V) P} [C.IsLine] {v : C.Var} {x : P}

theorem isCompact_periods {A : Ω.Sub ι} (a : v.field A) (n : ¬v.const A) : IsCompact {u : V | shift u ∈ periods v A} := by
  obtain ⟨K, c, h⟩ := mem_cocompact.1 (farAt_eq_cocompact C v.base ▸ eventually_notMem_periods a n v.rational_base)
  exact shift.isCompact_preimage.2 (c.of_isClosed_subset (isClosed_periods a) fun g m => by_contra fun n => h n m)

variable [Module ℚ V] [ContinuousConstSMul ℚ V] [Divisible (Shift V)]

omit [ContinuousConstSMul ℚ V] in
theorem root_shift (m : ℕ+) (u : V) : root m (shift u) = shift ((m : ℚ)⁻¹ • u) := by
  rw [← ContinuousMulEquiv.eq_symm_apply, root_symm]; simp [-zpow_natCast, ← Nat.cast_smul_eq_nsmul ℚ]

theorem exists_areCoordinates {j : SitedFieldEmbedding k₀ Ω} {φ} {A : I → ℤ → Ω.Sub Unit} {b : I → _} (h : ∀ i, IsCoordinate v j φ x (A i) (b i)) (f : C.IsFull) (r : v.Rational x)
    (c : ∀ {ι : Type} [Finite ι] (X : k₀.Sub ι), v.const (j X))
    (sep : ∀ K : Submodule ℚ V, IsClosed (K : Set V) → (∀ i, ∀ u ∈ K, shift u ∈ periods v (A i 0)) → K = ⊥) :
    ∃ A' : I × ℕ+ → _, AreCoordinates v j φ x A' (fun p g => b p.1 (root p.2 g)) ∧
      ∀ p n (g : Shift V), v.val (g • x) (A' p n) = v.val (root p.2 g • x) (A p.1 n) := by
  choose A' coord val using fun p : I × ℕ+ => (h p.1).exists_dilate f r c p.2
  have := noncompact_of_points (Shift V) P
  refine ⟨A', ⟨r, c, coord, Curve.Var.separates r (Set.forall_mem_range.2 fun p => ((coord p).bdl 0).1) fun g fix => ?_⟩, val⟩
  obtain ⟨u, rfl⟩ := shift.surjective g
  let K : Submodule ℚ V :=
    { carrier := {u | ∀ i (q : ℚ), shift (q • u) ∈ periods v (A i 0)}
      add_mem' a b i q := by simpa using mul_mem (a i q) (b i q)
      zero_mem' := by simp
      smul_mem' r _ a i q := by simpa [mul_smul] using a i (q * r) }
  rw [K.eq_bot_iff.1 (sep K ?_ fun i u m => by simpa using m i 1) u fun i q => ?_, shift_zero]
  · change IsClosed {u : V | ∀ i (q : ℚ), shift (q • u) ∈ periods v (A i 0)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun q => (isClosed_periods ((h i).bdl 0).1).preimage (f := fun u : V => shift (q • u)) (by fun_prop)
  let m : ℕ+ := ⟨q.den, q.pos⟩
  have a := ((h i).bdl 0).1
  have : root m (shift u) ∈ periods v (A i 0) := (mem_periods a).2 (eq_of_orbit (v.field_tr _ a) a x ((root m).surjective.forall.2 fun g => by
    rw [v.val_tr _ _ a, smul_smul, ← map_mul, ← val (i, m), ← val (i, m), mul_smul, ← v.val_tr (shift u) _ ((coord _).bdl 0).1, fix _ ⟨_, rfl⟩]))
  rw [root_shift] at this
  simpa [m, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← div_eq_mul_inv, Rat.num_div_den] using zpow_mem this q.num

end Grand.Descent

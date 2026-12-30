import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.ScalarModuloPower

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.A Submodule
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {F : Type} [Field F] {g : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* doubledSquareMatrix F⟦X⟧ g) (N : Subgroup Γ)
def leadingTermSpan (m : ℕ) : Submodule F (doubledSquareMatrix F g) := span F {B | ∃ u ∈ N, ∃ (c : F⟦X⟧) (A : _), bsC (ρ u) = 1 ∧ constantCoeff c = 1 ∧ ρ u = c • 1 + (X : F⟦X⟧) ^ m • A ∧ bsC A = B}
variable {ρ N}
theorem conj_mem_leadingTermSpan_of_mem_normalizer {e : Γ} (h : e ∈ Subgroup.normalizer (N : Set Γ)) (m) : ∀ B ∈ leadingTermSpan ρ N m, bsC (ρ e) * B * bsC (ρ e⁻¹) ∈ leadingTermSpan ρ N m := fun B b => by
  have i : ρ e * ρ e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine span_induction ?_ (by simp) (fun _ _ _ _ u v => by rw [mul_add, add_mul]; exact add_mem u v) (fun c _ _ u => by rw [mul_smul_comm, smul_mul_assoc]; exact smul_mem _ c u) b
  rintro _ ⟨u, a, c, A, a1, a2, a3, rfl⟩
  refine subset_span ⟨_, (Subgroup.mem_normalizer_iff.1 h u).1 a, c, ρ e * A * ρ e⁻¹, ?_, a2, ?_, by rw [map_mul, map_mul]⟩
  · rw [map_mul, map_mul, map_mul, map_mul, a1, mul_one, ← map_mul, i, map_one]
  · simp only [map_mul, a3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, i]
theorem lie_mem_leadingTermSpan (m l) : ∀ A ∈ leadingTermSpan ρ N m, ∀ B ∈ leadingTermSpan ρ N l, ⁅A, B⁆ ∈ leadingTermSpan ρ N (m + l) := fun A a B b => by
  refine span_induction₂ (p := fun A B _ _ => ⁅A, B⁆ ∈ leadingTermSpan ρ N (m + l)) ?_ (by simp) (by simp) (fun _ _ _ _ _ _ u v => by rw [add_lie]; exact add_mem u v)
    (fun _ _ _ _ _ _ u v => by rw [lie_add]; exact add_mem u v) (fun c _ _ _ _ u => by rw [smul_lie]; exact smul_mem _ c u) (fun c _ _ _ _ u => by rw [lie_smul]; exact smul_mem _ c u) a b
  rintro _ _ ⟨u, a, c, A, a1, -, a3, rfl⟩ ⟨v, b, d, B, b1, -, b3, rfl⟩
  have e : bsC (ρ (v * u)⁻¹) = 1 := mem_scalarModPowSubgroup_one.1 (inv_mem (mul_mem (mem_scalarModPowSubgroup_one.2 b1) (mem_scalarModPowSubgroup_one.2 a1)))
  refine subset_span ⟨u * v * (v * u)⁻¹, mul_mem (mul_mem a b) (inv_mem (mul_mem b a)), 1, (A * B - B * A) * ρ (v * u)⁻¹, by simp only [map_mul, e, a1, b1, mul_one], map_one _, ?_,
    by rw [map_mul, e, mul_one, map_sub, map_mul, map_mul]; rfl⟩
  rw [one_smul, ← smul_mul_assoc, ← map_one ρ, ← mul_inv_cancel (v * u), map_mul, map_mul ρ (v * u), ← add_mul]
  congr 1
  simp only [map_mul, a3, b3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  exact Matrix.ext fun i k => by simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
theorem exists_leadingTermSpan_generates_top [CharZero F] (ht : ∀ v : _ → ℤ, ∃ e ∈ Subgroup.normalizer (N : Set Γ), ∃ c : F, c ≠ 0 ∧ bsC (ρ e) = 1 + c • tv fun i => (v i : F))
    {u m} (a : u ∈ N) (o : m ≠ 0) (b : u ∈ scalarModPowSubgroup ρ m) (d : u ∉ scalarModPowSubgroup ρ (m + 1)) (n : ℕ) :
    ∃ m ≥ n + 1, ∀ S : Subalgebra F (doubledSquareMatrix F g), leadingTermSpan ρ N m ≤ S.toSubmodule → S = ⊤ ∧ S ≠ ⊥ := by
  obtain ⟨s1, s2, -, s4⟩ := SurfaceGroupOuterActions.sp_holds₃ F g fun _ => True
  obtain ⟨c, A, b1, b2⟩ := id b
  have ns : ¬ ∃ t : F, bsC A = t • 1 := fun h => d ((mem_scalarModPowSubgroup_succ_iff_scalar o b1 b2).2 h)
  obtain ⟨k, k1, -, k2⟩ := s4 (leadingTermSpan ρ N) (fun m A h => (span_le (p := ⟨⟨⟨{A | ∀ B ∈ leadingTermSpan ρ N m, ⁅A, B⁆ ∈ leadingTermSpan ρ N m}, fun u v B b => by rw [add_lie]; exact add_mem (u B b) (v B b)⟩, by simp⟩,
      fun c _ u B b => by rw [smul_lie]; exact smul_mem _ c (u B b)⟩)).2 (by
      rintro _ ⟨v, -, rfl⟩
      refine tv_mem_of_intCast_tv_mem _ (fun v B b => ?_) v
      obtain ⟨e, e1, c, e2, e3⟩ := ht v
      have q := (s1 fun i => (v i : F)).2.1
      generalize tv (fun i => (v i : F)) = T at *
      have e4 : bsC (ρ e⁻¹) = 1 - c • T := left_inv_eq_right_inv (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]) (by
        simp only [e3, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, q]; module)
      convert smul_mem _ (2 * c)⁻¹ (sub_mem (conj_mem_leadingTermSpan_of_mem_normalizer e1 m B b) (conj_mem_leadingTermSpan_of_mem_normalizer (inv_mem e1) m B b)) using 1
      rw [inv_inv, e3, e4, eq_inv_smul_iff₀ (mul_ne_zero two_ne_zero e2), Ring.lie_def]
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]; module) (s2 A h).1) lie_mem_leadingTermSpan m (Nat.pos_of_ne_zero o) (bsC A)
    (subset_span ⟨u, a, c, A, mem_scalarModPowSubgroup_one.1 (scalarModPowSubgroup_antitone (Nat.pos_of_ne_zero o) b), b1, b2, rfl⟩) (fun _ _ _ => ⟨trivial, trivial⟩) fun ⟨t, h⟩ => ns ⟨t, Matrix.ext fun i k => (h i k trivial).trans (by
      rw [scalar_apply, smul_one_eq_diagonal])⟩
  refine ⟨k * (n + 1), Nat.le_mul_of_pos_left _ k1, fun S h => ?_⟩
  have := mem_subalgebra_of_tv_mem S fun v => h (k2 _ n.succ_pos _ ((s1 v).1 fun _ _ => trivial))
  refine ⟨eq_top_iff.2 fun M _ => this M, fun e => ns ?_⟩
  obtain ⟨t, f⟩ := Algebra.mem_bot.1 (e ▸ this (bsC A))
  exact ⟨t, f ▸ Algebra.algebraMap_eq_smul_one t⟩
theorem exists_deep_nonscalar_and_span_eq_top [CharZero F] (ht : ∀ v : _ → ℤ, ∃ e ∈ Subgroup.normalizer (N : Set Γ), ∃ c : F, c ≠ 0 ∧ bsC (ρ e) = 1 + c • tv fun i => (v i : F))
    {u m} (a : u ∈ N) (o : m ≠ 0) (b : u ∈ scalarModPowSubgroup ρ m) (d : u ∉ scalarModPowSubgroup ρ (m + 1)) : (∀ n, ∃ m ≥ n, ∃ u ∈ N, u ∈ scalarModPowSubgroup ρ (m + 1) ∧ u ∉ scalarModPowSubgroup ρ (m + 2)) ∧
    ∀ (K : Type) [Field K] (f : F⟦X⟧ →+* K), f X ≠ 0 → span K ((fun u => (ρ u).map f) '' N) = ⊤ := by
  refine ⟨fun n => ?_, fun K _ f f0 => ?_⟩
  · obtain ⟨_ | m, l, h⟩ := exists_leadingTermSpan_generates_top ht a o b d n
    · omega
    by_contra! k
    refine (h ⊥ (span_le.2 ?_)).2 rfl
    rintro _ ⟨u, a, c, A, -, a2, a3, rfl⟩
    obtain ⟨t, e⟩ := (mem_scalarModPowSubgroup_succ_iff_scalar m.succ_ne_zero a2 a3).1 (k m (by omega) u a ⟨c, A, a2, a3⟩)
    exact e ▸ smul_mem _ t (Subalgebra.one_mem _)
  · obtain ⟨m, -, h⟩ := exists_leadingTermSpan_generates_top ht a o b d 0
    let T := Algebra.adjoin K (N.toSubmonoid.map (f.mapMatrix.toMonoidHom.comp ρ) : Set (doubledSquareMatrix K g))
    have sm : ∀ (c : F⟦X⟧) (A : doubledSquareMatrix F⟦X⟧ g), f.mapMatrix (c • A) = f c • f.mapMatrix A := fun c A => by ext; simp
    let S := T.toSubring.comap f.mapMatrix
    let P : Submodule F⟦X⟧ (doubledSquareMatrix F⟦X⟧ g) := ⟨S.toAddSubmonoid, fun c A h => show _ ∈ T from sm c A ▸ T.smul_mem h _⟩
    have t := (h ⟨(S.map bsC).toSubsemiring, fun t => ⟨(C t : F⟦X⟧) • 1, P.smul_mem _ S.one_mem, by rw [constantCoeffMatrix_smul, map_one, Algebra.algebraMap_eq_smul_one]; simp⟩⟩ (span_le.2 (by
      rintro _ ⟨u, a, c, A, -, -, a3, rfl⟩
      refine ⟨A, show f.mapMatrix A ∈ T from ?_, rfl⟩
      convert T.smul_mem (T.sub_mem (Algebra.subset_adjoin ⟨u, a, rfl⟩) (T.smul_mem T.one_mem (f c))) (f X ^ m)⁻¹ using 1
      rw [eq_inv_smul_iff₀ (pow_ne_zero _ f0), eq_sub_iff_add_eq', ← map_pow, ← sm, ← map_one f.mapMatrix, ← sm, ← map_add, ← a3]; rfl))).1
    have : ⊤ ≤ P := le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun M _ => by
      obtain ⟨A, a1, a2⟩ := t.ge (Algebra.mem_top (x := bsC M))
      obtain ⟨B, e⟩ := exists_eq_X_smul_of_bsC_eq_zero (A := M - A) (by rw [map_sub, sub_eq_zero]; exact a2.symm)
      exact mem_sup.2 ⟨A, a1, _, smul_mem_smul X_prime.not_isUnit mem_top, by rw [← e, add_sub_cancel]⟩
    have e := Algebra.adjoin_eq_span K (N.toSubmonoid.map (f.mapMatrix.toMonoidHom.comp ρ) : Set (doubledSquareMatrix K g))
    rw [Submonoid.closure_eq] at e
    refine e.symm.trans (eq_top_iff.2 fun M _ => matrix_eq_sum_single M ▸ sum_mem fun i _ => sum_mem fun k _ => ?_)
    show _ ∈ T
    simpa using T.smul_mem (show f.mapMatrix (single i k 1) ∈ T from this mem_top) (M i k)
end
theorem sa_of_span_basis_matrices_eq_top {O R K M I : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [Field K] [Fintype I] {θ : O →* R} {a : R →+* K} {κ : M → O → O} (x : I → O) (z : I → O → R)
    (h1 : ∀ k, IsContinuousCocycle₃ θ (z k)) (h3 : ∀ w, IsContinuousCocycle₃ θ w → a ∘ w - ∑ k, a (w (x k)) • a ∘ z k ∈ CoboundarySpan θ a) (h4 : ∀ u y, θ (κ u y) = θ y) (h5 : ∀ u w, IsContinuousCocycle₃ θ w → IsContinuousCocycle₃ θ (w ∘ κ u))
    (h6 : span K (Set.range fun u => of fun i k => a (z k (κ u (x i)))) = ⊤) : SpansCohomologyEndomorphisms θ a κ := fun f f1 f2 => by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h6.ge (mem_top (x := of fun i k => f (a ∘ z k) (x i))))
  let r : Module.End K (O → K) := f - c.sum fun u t => t • LinearMap.funLeft K K (κ u)
  have re : ∀ w, r w = f w - c.sum fun u t => t • w ∘ κ u := fun w => by simp [r, Finsupp.sum, LinearMap.sum_apply]; rfl
  let s : Module.End K (O → K) := 1 - ∑ k, (LinearMap.proj (x k)).smulRight (a ∘ z k)
  have se : ∀ w, s w = w - ∑ k, w (x k) • a ∘ z k := fun w => by simp [s, LinearMap.sum_apply]
  have k1 : CocycleSpan θ a ≤ (CoboundarySpan θ a).comap s := span_le.2 (by rintro _ ⟨w, h, rfl⟩; exact show s _ ∈ _ from se _ ▸ h3 w h)
  have k2 : CoboundarySpan θ a ≤ (CoboundarySpan θ a).comap r := span_le.2 (by
    rintro _ rfl
    exact show r _ ∈ _ from re _ ▸ sub_mem (f2 _ (subset_span rfl)) (sum_mem fun u _ => smul_mem _ _ (subset_span (funext fun y => by simp [h4]))))
  have k3 : ∀ k, r (a ∘ z k) ∈ CoboundarySpan θ a := fun k => by
    have := k1 (show r (a ∘ z k) ∈ _ from re _ ▸ sub_mem (f1 _ (subset_span ⟨_, h1 k, rfl⟩)) (sum_mem fun u _ => smul_mem _ _ (subset_span ⟨_, h5 u _ (h1 k), rfl⟩)))
    rwa [mem_comap, se, Finset.sum_eq_zero fun i _ => ?_, sub_zero] at this
    have := congrFun₂ e i k
    simp [Finsupp.sum, Matrix.sum_apply] at this
    simp [re, Finsupp.sum, this]
  refine ⟨c, fun w h => ?_⟩
  have := add_mem (k2 (k1 h)) (sum_mem fun k (_ : k ∈ Finset.univ) => smul_mem _ (w (x k)) (show _ ∈ (CoboundarySpan θ a).comap r from k3 k))
  rwa [mem_comap, se, sub_add_cancel, re] at this
end ProPGrothendieck.MarkedExtensions₂.B

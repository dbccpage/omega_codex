import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G ι : Type} [Fintype G] [Fintype ι] {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace Covers

theorem sheetTrace_mul_sheetTrace (f g : Series G n A) :
    sheetTrace (f * sheetTrace g) = sheetTrace f * sheetTrace g :=
  ext_sheet fun _ => by simp only [sheet_sheetTrace, map_mul, Finset.sum_mul]

def IsDual (e f : ι → Series G n A) : Prop := ∀ g, ∑ l, e l * sheetTrace (f l * g) = g

variable {e f : ι → Series G n A}

theorem isDual_iff [DecidableEq (G × Fin n)] :
    IsDual e f ↔ ∀ i j, ∑ l, sheet i (e l) * sheet j (f l) = if i = j then 1 else 0 := by
  refine ⟨fun h i j => ?_, fun h g => ext_sheet fun i => ?_⟩
  · simpa [sheet_sheetTrace] using congrArg (sheet i) (h (mk fun i => if i = j then 1 else 0))
  · simp only [map_sum, map_mul, sheet_sheetTrace, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, h]

theorem IsDual.symm (h : IsDual e f) : IsDual f e := by
  classical
  rw [isDual_iff] at h ⊢
  intro i j
  simpa only [mul_comm, eq_comm (a := i)] using h j i

theorem IsDual.sum_mul (h : IsDual e f) : ∑ l, e l * f l = 1 := by
  classical
  exact ext_sheet fun i => by simpa using isDual_iff.1 h i i

theorem IsDual.sheetTrace_mul (h : IsDual e f) (w g : Series G n A) :
    sheetTrace (w * g) = ∑ l, sheetTrace (w * e l) * sheetTrace (f l * g) := by
  conv_lhs => rw [← h g]
  simp only [Finset.mul_sum, map_sum, ← mul_assoc, sheetTrace_mul_sheetTrace]

theorem IsDual.map (h : IsDual e f) (φ : A →+* B) :
    IsDual (fun l => Series.map φ (e l)) fun l => Series.map φ (f l) := by
  classical
  refine isDual_iff.2 fun i j => ?_
  have := congrArg (Series.map φ) (h (monomialAt j 0))
  simp only [map_sum, map_mul, map_sheetTrace, map_monomialAt] at this
  simpa [sheet_sheetTrace, monomialAt] using congrArg (sheet i) this

variable (e f) in
def projection : Series G n A →ₗ[A] Series G n A :=
  ∑ l, LinearMap.mulLeft A (e l) ∘ₗ poly.toLinearMap ∘ₗ tracePoly ∘ₗ LinearMap.mulLeft A (f l)

theorem projection_apply (g : Series G n A) :
    projection e f g = ∑ l, e l * poly (tracePoly (f l * g)) := by simp [projection]

theorem projection_coord_mul (g : Series G n A) :
    projection e f (coord * g) = coord * projection e f g + ∑ l, residue (f l * g) • e l := by
  simp only [projection_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, tracePoly_coord_mul, map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
  ring

variable (e f) in
theorem exists_projection_eq_zero : ∃ m, ∀ g ∈ degreeLE G n A m, projection e f g = 0 := by
  obtain ⟨m, hm⟩ := exists_forall_mem_degreeLE f
  refine ⟨-1 - m, fun g hg => (projection_apply g).trans (Finset.sum_eq_zero fun l _ => ?_)⟩
  rw [tracePoly_eq_zero (degreeLE_mono (by omega) (mul_mem_degreeLE (hm l) hg)), map_zero, mul_zero]

variable (e f) in
theorem exists_sub_projection_mem :
    ∃ m, ∀ g, ∑ l, e l * sheetTrace (f l * g) - projection e f g ∈ degreeLE G n A m := by
  obtain ⟨m, hm⟩ := exists_forall_mem_degreeLE e
  refine ⟨m + -1, fun g => ?_⟩
  simp only [projection_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  exact sum_mem fun l _ => mul_mem_degreeLE (hm l) (sheetTrace_sub_mem _)

theorem isDual_of_commutator {ρ : Series G n A →ₗ[A] Series G n A} {m : ℤ}
    (h0 : ∀ g ∈ degreeLE G n A (-1), ρ g = 0) (hm : ∀ g, g - ρ g ∈ degreeLE G n A m)
    (h : ∀ g, ρ (coord * g) = coord * ρ g + ∑ l, residue (f l * g) • e l) :
    ρ = projection e f ∧ IsDual e f := by
  obtain rfl : ρ = projection e f := LinearMap.ext fun g => by
    obtain ⟨a, ha⟩ := exists_projection_eq_zero e f
    obtain ⟨b, hb⟩ := exists_mem_degreeLE g
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (b : ℤ) - j ≤ min a (-1) := ⟨b + a.natAbs + 1, by omega⟩
    obtain ⟨g, rfl⟩ := (isUnit_coord.pow j).dvd (a := g)
    have hg := degreeLE_mono hj (coord_pow_mul_mem_degreeLE.1 hb)
    clear hb hj
    induction j with
    | zero => simp [h0 g (degreeLE_mono inf_le_right hg), ha g (degreeLE_mono inf_le_left hg)]
    | succ j ih => rw [pow_succ', mul_assoc, h, projection_coord_mul, ih]
  refine ⟨rfl, fun g => sub_eq_zero.1 (Series.ext fun i j => ?_)⟩
  obtain ⟨a, ha⟩ := exists_sub_projection_mem e f
  obtain ⟨b, hb⟩ : ∃ b : ℕ, j < -(max a m - b) := ⟨(j + max a m).natAbs + 1, by omega⟩
  refine coord_pow_mul_mem_degreeLE.1 ?_ i j hb
  convert sub_mem (degreeLE_mono le_sup_left (ha (coord ^ b * g)))
    (degreeLE_mono le_sup_right (hm (coord ^ b * g))) using 1
  have hx (g : Series G n A) : sheetTrace (coord ^ b * g) = coord ^ b * sheetTrace g := by
    simpa using sheetTrace_poly_mul (X ^ b) g
  simp only [mul_left_comm (f _), hx, mul_left_comm (e _), ← Finset.mul_sum]
  ring

theorem fg_map_degreeLE {M : Type} [AddCommGroup M] [Module A M] (F : Series G n A →ₗ[A] M) {l : ℤ}
    (hF : ∀ g ∈ degreeLE G n A l, F g = 0) (m : ℤ) : ((degreeLE G n A m).map F).FG := by
  refine Submodule.fg_def.2 ⟨_, (Set.finite_univ.image2 (fun i j => F (monomialAt i j))
    (Set.finite_Ico (-m) (-l))), le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨i, -, j, hj, rfl⟩
    exact ⟨_, monomialAt_mem_degreeLE i hj.1, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [apply_eq_sum F hF hg]
    exact sum_mem fun i _ => sum_mem fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, trivial, j, by simpa using hj, rfl⟩)

theorem finite_of_degreeLE {M : Type} [AddCommGroup M] [Module A M] (F : Series G n A →ₗ[A] M) {l m : ℤ}
    (hF : ∀ g ∈ degreeLE G n A l, F g = 0) (h : ∀ y, ∃ g ∈ degreeLE G n A m, F g = y) :
    Module.Finite A M :=
  ⟨(Submodule.eq_top_iff' (p := (degreeLE G n A m).map F)).2 h ▸ fg_map_degreeLE F hF m⟩

def HasProjection (M : Submodule A (Series G n A)) : Prop :=
  ∃ (ρ : Series G n A →ₗ[A] Series G n A) (m : ℤ), LinearMap.IsProj M ρ ∧ ∀ g ∈ degreeLE G n A m, ρ g = 0

variable [Group G] {W : Cover G n A} {w h : Series G n A}

theorem dualizing_mul (hh : h ∈ W.dualizing) (hw : w ∈ W.ring) : h * w ∈ W.dualizing :=
  fun v hv => mul_assoc h w v ▸ hh _ (mul_mem hw hv)

theorem mul_dualizing (hw : w ∈ W.ring) (hh : h ∈ W.dualizing) : w * h ∈ W.dualizing :=
  mul_comm h w ▸ dualizing_mul hh hw

theorem smul_dualizing (γ : G) (hh : h ∈ W.dualizing) : γ • h ∈ W.dualizing := fun w hw => by
  rw [← residue_group_smul γ⁻¹, smul_mul', inv_smul_smul]
  exact hh _ (W.smul_mem _ _ hw)

theorem residue_dualizing (hh : h ∈ W.dualizing) : residue h = 0 := by simpa using hh 1 (one_mem _)

theorem sheetTrace_dualizing (hh : h ∈ W.dualizing) : sheetTrace h = poly (tracePoly h) :=
  sheetTrace_eq_poly fun j => residue_dualizing (mul_dualizing (pow_mem W.coord_mem j) hh)

theorem sheetTrace_mem (hh : h ∈ W.dualizing) : sheetTrace h ∈ W.ring :=
  sheetTrace_dualizing hh ▸ W.poly_mem _

theorem tracePoly_poly_mul (hh : h ∈ W.dualizing) (p : A[X]) : tracePoly (poly p * h) = p * tracePoly h := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, ← Algebra.smul_def, map_smul, smul_eq_C_mul]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | monomial j a ih =>
    rw [pow_succ', mul_left_comm, map_mul poly, aeval_X, mul_assoc, tracePoly_coord_mul, ih,
      residue_dualizing (mul_dualizing (W.poly_mem _) hh), map_zero]
    ring

variable (W)

theorem exists_isDual : ∃ (ι : Type) (_ : Fintype ι) (e f : ι → Series G n A), (∀ l, e l ∈ W.ring) ∧
    (∀ l, f l ∈ W.dualizing) ∧ IsDual e f ∧ ∀ g ∈ degreeLE G n A (-1), projection e f g = 0 := by
  obtain ⟨ρ, m, hρ, h0, hm⟩ := W.exists_projection
  have (i : G × Fin n) (j : ℤ) : ∃ f : Series G n A, ∀ g, residue (f * g) = coeff i (j + 1) (g - ρ g) :=
    exists_residue_mul_eq (m := min (-1) (-j - 2)) (coeff i (j + 1) ∘ₗ (.id - ρ)) fun g hg => by
      simp [h0 g (degreeLE_mono inf_le_left hg), hg i (j + 1) (by omega)]
  choose f hf using this
  obtain ⟨h1, h2⟩ := isDual_of_commutator (ι := (G × Fin n) × Finset.Ico (-(m + 1)) (- -1))
    (e := fun l => ρ (monomialAt l.1 l.2)) (f := fun l => f l.1 l.2) h0 hm fun g => by
      have := apply_eq_sum ρ h0 (f := coord * (g - ρ g)) (l := m + 1) fun i j hj => by
        rw [coeff_coord_mul, hm g i _ (by omega)]
      simp only [coeff_coord_mul, ← hf, RingHom.id_apply] at this
      rw [mul_sub, map_sub, hρ.map_id _ (W.ring.mul_mem W.coord_mem (hρ.map_mem g))] at this
      rw [← sub_eq_iff_eq_add', this, Fintype.sum_prod_type (α₁ := G × Fin n)]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm
  exact ⟨_, _, _, _, fun _ => hρ.map_mem _, fun l w hw => by simp [hf, hρ.map_id w hw], h2, h1 ▸ h0⟩

omit [Fintype G] in
theorem hasProjection_ring : HasProjection W.ring.toSubmodule :=
  let ⟨ρ, _, h, h0, _⟩ := W.exists_projection
  ⟨ρ, _, h, h0⟩

theorem hasProjection_dualizing : HasProjection W.dualizing := by
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  obtain ⟨m, hm⟩ := exists_projection_eq_zero f e
  refine ⟨_, m, ⟨fun g => ?_, fun g hg => ?_⟩, hm⟩ <;> rw [projection_apply]
  · exact sum_mem fun l _ => dualizing_mul (hf l) (W.poly_mem _)
  · simpa only [sheetTrace_dualizing (mul_dualizing (he _) hg)] using hd.symm g

end Covers

namespace Cover
open Covers
variable [Group G] (W : Cover G n A)

theorem mem_ring_iff {w : Series G n A} : w ∈ W.ring ↔ ∀ h ∈ W.dualizing, residue (h * w) = 0 := by
  refine ⟨fun hw h hh => hh w hw, fun hw => ?_⟩
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  rw [← hd w]
  refine sum_mem fun l _ => mul_mem (he l) (sheetTrace_mem fun v hv => ?_)
  rw [mul_right_comm]
  exact hw _ (dualizing_mul (hf l) hv)

theorem exists_dual_generators : ∃ (r : ℕ) (e f : Fin r → Series G n A), (∀ l, e l ∈ W.ring) ∧
    (∀ l, f l ∈ W.dualizing) ∧
    ∀ i j, open Classical in ∑ l, sheet i (e l) * sheet j (f l) = if i = j then 1 else 0 := by
  classical
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  let σ := (Fintype.equivFin ι).symm
  exact ⟨_, e ∘ σ, f ∘ σ, fun _ => he _, fun _ => hf _, fun i j =>
    (σ.sum_comp fun l => sheet i (e l) * sheet j (f l)).trans (isDual_iff.1 hd i j)⟩

theorem exists_trace_eq {h : Series G n A} (hh : h ∈ W.dualizing) :
    ∃ p : A[X], (Series.mk fun _ => ∑ i, sheet i h) = (poly p : Series G n A) :=
  ⟨_, sheetTrace_dualizing hh⟩

theorem exists_charpoly {w : Series G n A} (hw : w ∈ W.ring) : ∃ p : A[X][X], p.Monic ∧
    p.map (eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : A))) =
      ∏ i, (X - Polynomial.C (sheet i w)) := by
  classical
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (G × Fin n)
  · exact ⟨1, monic_one, by simp⟩
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  set ev := eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : A))
  let E := Matrix.of fun i l => sheet i (w * e l)
  let F := Matrix.of fun l i => sheet i (f l)
  let M := Matrix.of fun l m => tracePoly (f l * (w * e m))
  have h1 : E * F = .diagonal fun i => sheet i w := Matrix.ext fun i j => by
    simp [E, F, Matrix.mul_apply, mul_assoc, ← Finset.mul_sum, isDual_iff.1 hd, Matrix.diagonal_apply]
  have h2 : F * E = M.map ev := Matrix.ext fun l m =>
    (congrArg (sheet i₀) (sheetTrace_dualizing (dualizing_mul (hf l) (mul_mem hw (he m))))).trans
      (sheet_poly _ _)
  have h3 := Matrix.charpoly_mul_comm' E F
  rw [h1, h2, Matrix.charpoly_diagonal, Matrix.charpoly_map] at h3
  have : ∏ i, (X - Polynomial.C (sheet i w)) ∈ lifts ev := (mem_lifts _).2
    ⟨X ^ Fintype.card (G × Fin n) * M.charpoly /ₘ X ^ Fintype.card ι, by
      rw [map_divByMonic _ (monic_X_pow _), Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        map_X, ← h3, mul_divByMonic_cancel_left _ (monic_X_pow _)]⟩
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic this
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
  exact ⟨p, hm, hp⟩

theorem ring_le_dualizing : W.ring.toSubmodule ≤ W.dualizing := fun w hw => by
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  rw [← mul_one w, ← hd.sum_mul]
  exact mul_dualizing hw (sum_mem fun l _ => mul_dualizing (he l) (hf l))

theorem deriv_mem_dualizing {w : Series G n A} (hw : w ∈ W.ring) : deriv w ∈ W.dualizing := by
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  have key (g) (hg : g ∈ W.ring) :
      Series.deriv g - ∑ l, Series.deriv (e l) * sheetTrace (f l * g) ∈ W.ring := by
    nth_rw 1 [← hd g]
    simp only [map_sum, Series.deriv_mul, Finset.sum_add_distrib, add_sub_cancel_left,
      sheetTrace_dualizing (dualizing_mul (hf _) hg), deriv_poly]
    exact sum_mem fun l _ => mul_mem (he l) (W.poly_mem _)
  convert sum_mem (t := Finset.univ) fun m _ => dualizing_mul (hf m) (key _ (mul_mem (he m) hw))
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (f _), ← Finset.mul_sum, hd.symm _, Series.deriv_mul, mul_add,
    Finset.sum_add_distrib, add_sub_cancel_left]
  simp only [← mul_assoc, ← Finset.sum_mul, hd.sum_mul, one_mul]

end Cover

theorem Covers.finite_quotient [Group G] (W : Cover G n A) {N : Submodule A (Series G n A)}
    (hN : W.ring.toSubmodule ≤ N) : Module.Finite A (W.dualizing ⧸ N.comap W.dualizing.subtype) := by
  obtain ⟨σ, l, hσ, hl⟩ := hasProjection_dualizing W
  obtain ⟨ρ, m, hρ, -, hm⟩ := W.exists_projection
  refine finite_of_degreeLE (l := l) (m := m) (Submodule.mkQ _ ∘ₗ hσ.codRestrict)
    (fun g hg => by simp [hl g hg]) ?_
  rintro ⟨h, hh⟩
  refine ⟨_, hm h, (Submodule.Quotient.eq _).2 ?_⟩
  simpa [hσ.map_id h hh, hσ.map_id _ (W.ring_le_dualizing (hρ.map_mem h))] using hN (hρ.map_mem h)

open Covers in
theorem Cover.dualizing_le_fractions [Group G] (W : Cover G n A) :
    W.dualizing ≤ W.fractions.toSubmodule := fun h hh => by
  have := finite_quotient W le_rfl
  let N := W.ring.toSubmodule.comap W.dualizing.subtype
  let T : Module.End A (W.dualizing ⧸ N) :=
    N.mapQ N ((LinearMap.mulLeft A coord).restrict fun _ => mul_dualizing W.coord_mem)
      fun _ hw => W.ring.mul_mem W.coord_mem hw
  have key (p : A[X]) :
      aeval T p (N.mkQ ⟨h, hh⟩) = N.mkQ ⟨poly p * h, mul_dualizing (W.poly_mem p) hh⟩ := by
    induction p using Polynomial.induction_on with
    | C a => simp only [aeval_C, ← Algebra.smul_def]; rfl
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul]; rfl
    | monomial j a ih =>
      rw [pow_succ', mul_left_comm, map_mul (aeval T), aeval_X, Module.End.mul_apply, ih]
      simp only [map_mul poly X, aeval_X, mul_assoc]
      rfl
  obtain ⟨p, hp, h0⟩ := LinearMap.exists_monic_and_aeval_eq_zero A T
  exact ⟨p, hp, (Submodule.Quotient.mk_eq_zero N).1 ((key p).symm.trans (LinearMap.congr_fun h0 _))⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli

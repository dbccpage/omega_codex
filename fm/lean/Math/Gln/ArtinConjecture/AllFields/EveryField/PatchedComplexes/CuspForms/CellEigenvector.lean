import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.IwahoriFactorization
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.IwahoriCellEigenvector
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open Top.InductionDescent₂ (hs hs_left)
open GaloisLifts.Classicality₂.ClassicalControl (upU mem_upperUnipotent_iff₂ val_diag)
open GaloisLifts.TameLevel.TameControl (Pos)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)

theorem cell {G B : Type} [Group G] [Group B] (ι : B →* G) (χ : B →* ℂ) (J U : Subgroup G) (one : ∀ b, ι b ∈ J → χ b = 1) (meet : ∀ b, ι b ∈ U → ι b = 1)
    (fac : ∀ j ∈ J, ∃ b, ∃ u ∈ J ⊓ U, j = ι b * u) : ∃ f : G → ℂ, f 1 = 1 ∧ (∀ g, ∀ k ∈ J, f (g * k) = f g) ∧ (∀ b g, f (ι b * g) = χ b * f g) ∧
      ∀ t, Pos J U (ι t) → ∀ g, hs J (ι t) (fun x => f (g * x)) = χ t * f g := by
  obtain ⟨f, on, off⟩ : ∃ f : G → ℂ, (∀ b, ∀ j ∈ J, f (ι b * j) = χ b) ∧ ∀ g, (¬ ∃ b, ∃ j ∈ J, g = ι b * j) → f g = 0 := by
    refine ⟨fun g => if h : ∃ b, ∃ j ∈ J, g = ι b * j then χ h.choose else 0, fun b j m => ?_, fun _ h => dif_neg h⟩
    have h : ∃ c, ∃ k ∈ J, ι b * j = ι c * k := ⟨b, j, m, rfl⟩
    refine (dif_pos h).trans ?_
    obtain ⟨k, l, e⟩ := h.choose_spec
    generalize h.choose = c at e
    obtain ⟨c, rfl⟩ := mul_left_surjective b c
    rw [map_mul, mul_assoc, mul_right_inj] at e
    rw [map_mul, one c ((mul_mem_cancel_right l).1 (e ▸ m)), mul_one]
  have right (g k) (m : k ∈ J) : f (g * k) = f g := by
    by_cases h : ∃ b, ∃ j ∈ J, g = ι b * j
    · obtain ⟨b, j, l, rfl⟩ := h
      rw [mul_assoc, on b _ l, on b _ (mul_mem l m)]
    · rw [off g h, off _ fun ⟨b, j, l, e⟩ => h ⟨b, _, mul_mem l (inv_mem m), by simp [← mul_assoc, ← e]⟩]
  have left (c g) : f (ι c * g) = χ c * f g := by
    by_cases h : ∃ b, ∃ j ∈ J, g = ι b * j
    · obtain ⟨b, j, l, rfl⟩ := h
      rw [← mul_assoc, ← map_mul, on _ _ l, on _ _ l, map_mul]
    · rw [off g h, mul_zero, off _ fun ⟨b, j, l, e⟩ => h ⟨c⁻¹ * b, j, l, by simp [mul_assoc, ← e]⟩]
  have zero (g) (h : ∀ b, ∀ u ∈ J ⊓ U, g ≠ ι b * u) : f g = 0 := off g fun ⟨b, j, m, e⟩ => by
    obtain ⟨c, u, l, rfl⟩ := fac j m
    exact h (b * c) u l (by rw [e, map_mul, mul_assoc])
  refine ⟨f, by simpa using on 1 1 J.one_mem, right, left, fun t P g => ?_⟩
  obtain ⟨I, _, r, R, e⟩ := P.exists_reps
  by_cases h : ∃ b, ∃ j ∈ J, g = ι b * j; swap
  · rw [off g h, mul_zero, e _ fun x k m => by rw [← mul_assoc, right _ k m]]
    exact Finset.sum_eq_zero fun i _ => zero _ fun b u m k => h ⟨b * t⁻¹, _, mul_mem (P.con u m.1 m.2) (inv_mem (R.1 i).1), by simp [eq_mul_inv_of_mul_eq k, mul_assoc]⟩
  obtain ⟨b, j, m, rfl⟩ := h
  have inv (x k) (m : k ∈ J) : χ b * f (x * k) = χ b * f x := by rw [right x k m]
  obtain ⟨i, hi, un⟩ := R.2 1 (one_mem _)
  rw [on b j m]
  simp only [mul_assoc, left]
  rw [hs_left (F := fun x => χ b * f x) inv _ m, e _ inv, ← Finset.mul_sum, Fintype.sum_eq_single i, ← on t _ (inv_mem hi), mul_comm]
  · simp [mul_assoc]
  refine fun l ne => zero _ fun c u m k => ne (un l ?_)
  have q := P.quo U.one_mem (R.1 l).2
  have : ι t = ι c := by simpa [inv_mul_eq_one] using meet (t⁻¹ * c) (by simpa [k, mul_assoc] using mul_mem q (inv_mem m.2))
  beta_reduce
  rw [k]
  simpa [this] using m.1

variable {E : Type} [Field E] [NumberField E] {v : Pl E} {N : ℕ}

variable (N v) in
def borel₂ : Subgroup (GL (Fin N) (Fv E v) × (Fin N → (Fv E v)ˣ)) := .ofDiv {x | (Loc.diag x.2)⁻¹ * x.1 ∈ upU} ⟨1, by simp⟩ fun x a y b => by
  simpa [mul_assoc] using (GaloisLifts.TameLevel.TameControl.diag_conj_mem_upU_iff y.2 _).2 (upU.mul_mem a (upU.inv_mem b))

theorem mem_borel_iff₂ {x} : x ∈ borel₂ v N ↔ x.1.1.BlockTriangular id ∧ ∀ i, x.1.1 i i = x.2 i := by
  refine (mem_upperUnipotent_iff₂ (x := (Loc.diag x.2)⁻¹ * x.1)).trans ?_
  rw [← map_inv, Units.val_mul, val_diag]
  simp [Matrix.BlockTriangular, inv_mul_eq_div, div_eq_one_iff_eq]

theorem exists_cell {ξ : Fin N → (Fv E v)ˣ →* ℂ} (sm : ∀ i, ∀ᶠ u in nhds 1, ξ i u = 1) : ∃ r > 0, ∃ f : GL (Fin N) (Fv E v) → ℂ, f 1 = 1 ∧ (∀ g, ∀ k ∈ PrincipalCongruenceSubgroup₆ v N r, f (g * k) = f g) ∧
    (∀ (b : GL (Fin N) (Fv E v)) (d : Fin N → (Fv E v)ˣ), b.1.BlockTriangular id → (∀ i, b.1 i i = d i) → ∀ g, f (b * g) = (∏ i, ξ i (d i)) * f g) ∧
    ∀ t : Fin N → (Fv E v)ˣ, (Antitone fun i => ‖(t i).1‖) → ∀ g, hs (PrincipalCongruenceSubgroup₆ v N r) (Loc.diag t) (fun x => f (g * x)) = (∏ i, ξ i (t i)) * f g := by
  obtain ⟨r, hr, one⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun i => small_diag (sm i) i)).exists
  have dg (t) : (Loc.diag t, t) ∈ borel₂ v N := mem_borel_iff₂.2 ⟨Matrix.blockTriangular_diagonal _, Matrix.diagonal_apply_eq _⟩
  obtain ⟨ι, hι⟩ : ∃ ι : borel₂ v N →* GL (Fin N) (Fv E v), ∀ b, ι b = b.1.1 := ⟨(MonoidHom.fst _ _).comp (borel₂ v N).subtype, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : borel₂ v N →* ℂ, ∀ b, χ b = ∏ i, ξ i (b.1.2 i) := ⟨⟨⟨fun b => ∏ i, ξ i (b.1.2 i), by simp⟩, fun _ _ => by simp [Finset.prod_mul_distrib]⟩, fun _ => rfl⟩
  have C := cell ι χ (PrincipalCongruenceSubgroup₆ v N r) (lowerUnitriangular _ N)
  simp only [hι, hχ] at C
  refine ⟨r, hr, (C (fun b m => ?_) (fun b m => ?_) fun j m => ?_).imp fun f ⟨a, c, l, e⟩ =>
    ⟨a, c, fun b d h k => l ⟨(b, d), mem_borel_iff₂.2 ⟨h, k⟩⟩, fun t h => e ⟨_, dg t⟩ (pos hr h)⟩⟩
  · exact Finset.prod_eq_one fun i _ => one i _ ((diag_mem hr).2 fun i => by simpa [(mem_borel_iff₂.1 b.2).2] using (mem hr).1 m i i)
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(m.1 i j h).trans (Matrix.one_apply_ne h.ne).symm, (m.2 i).trans (Matrix.one_apply_eq i).symm, ((mem_borel_iff₂.1 b.2).1 h).trans (Matrix.one_apply_ne h.ne').symm]
  · obtain ⟨U, u, d, -, e⟩ := exists_upper_diag_lower_decomposition hr m
    exact ⟨⟨(U, 1) * _, mul_mem (mem_borel_iff₂.2 (mem_upperUnipotent_iff₂.1 u.2)) (dg d)⟩, e⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.IwahoriCellEigenvector

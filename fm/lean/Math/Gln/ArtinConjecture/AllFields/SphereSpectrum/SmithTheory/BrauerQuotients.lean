import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch Finset
variable {p : ℕ} {R M M₀ N N₀ P P₀ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup N] [Module R N] [AddCommGroup N₀] [Module R N₀] {σ : Module.End R M} {r : M →ₗ[R] M₀} {σ' : Module.End R N} {r' : N →ₗ[R] N₀}

namespace Calc

theorem pow_eqv {f : M → N} (e : ∀ x, f (σ x) = σ' (f x)) (i : ℕ) (x) : f ((σ ^ i) x) = (σ' ^ i) (f x) := by
  simpa only [Module.End.pow_apply] using Function.Semiconj.iterate_right e i x

theorem pow_fixed {x} (e : σ x = x) (i : ℕ) : (σ ^ i) x = x := by rw [Module.End.pow_apply, Function.iterate_fixed e]

theorem map_nm_of_equivariant {f : M →ₗ[R] N} (e : ∀ x, f (σ x) = σ' (f x)) (x) : f (nm p σ x) = nm p σ' (f x) := by simp [nm, pow_eqv e]

theorem map_norm_eq_zero_of_invariant (char : (p : R) = 0) (e : ∀ x, r (σ x) = r x) (x) : r (nm p σ x) = 0 := by
  rw [map_nm_of_equivariant (σ' := 1) e]; simp [nm, ← Nat.cast_smul_eq_nsmul R, char]

end Calc
open Calc

theorem IsSplit.isBrauerQuotient (h : IsSplit p σ r) : IsBrauerQuotient₃ p σ r := by
  obtain ⟨j, u, hj, hr, e⟩ := h.split
  refine ⟨h.char, h.pow, LinearMap.congr_fun h.inv, fun y => ⟨j y, LinearMap.congr_fun hj y, LinearMap.congr_fun hr y⟩, fun i x hx h0 => ?_⟩
  have e : ∑ k ∈ range p, (σ ^ k) (u ((σ ^ (p - k)) x)) = x := by simpa [h0] using LinearMap.congr_fun e x
  by_cases hi : Even i
  · have hx : σ x = x := by simpa [per, hi, sub_eq_zero] using hx
    exact ⟨u x, by simpa [per, Nat.even_add_one, hi, nm, pow_fixed hx] using e⟩
  · rw [per, if_neg hi] at hx
    have z : ∑ k ∈ range p, (σ ^ (p - k)) x = σ (nm p σ x) := by
      rw [nm, ← sum_range_reflect (σ ^ ·), LinearMap.sum_apply, map_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [show p - k = p - 1 - k + 1 by have := mem_range.1 hk; omega, pow_succ']; rfl
    refine ⟨∑ k ∈ range p, (∑ l ∈ range k, σ ^ l) (u ((σ ^ (p - k)) x)), ?_⟩
    have g (k : ℕ) (y) : (σ - 1) ((∑ l ∈ range k, σ ^ l) y) = (σ ^ k) y - y := LinearMap.congr_fun (mul_geom_sum σ k) y
    rw [per, if_pos (Nat.even_add_one.2 hi), map_sum]
    simp only [g, sum_sub_distrib, e, ← map_sum u, z, hx, map_zero, sub_zero]

theorem IsBrauerQuotient₃.congr (h : IsBrauerQuotient₃ p σ r) {f : M →ₗ[R] N} (e : ∀ x, f (σ x) = f x) {x y} (hx : σ x = x) (hy : σ y = y) (k : r x = r y) : f x = f y := by
  obtain ⟨w, hw⟩ := h.exact 0 (x - y) (by simp [per, hx, hy]) (by simp [k])
  rw [← sub_eq_zero, ← map_sub, ← hw]
  simpa [per] using map_norm_eq_zero_of_invariant h.char e w

theorem IsBrauerQuotient₃.induces (h : IsBrauerQuotient₃ p σ r) {f : M →ₗ[R] N} {f₀ : M₀ → N₀} (e : ∀ x, r' (f (σ x)) = r' (f x))
    (k : ∀ y, ∃ x, σ x = x ∧ r x = y ∧ r' (f x) = f₀ y) : Induces σ r r' f f₀ := fun x hx =>
  let ⟨_, a, b, c⟩ := k (r x)
  (h.congr (f := r' ∘ₗ f) e hx a b.symm).trans c

theorem IsSplit.exists_induces (h : IsSplit p σ r) (inv : ∀ y, r' (σ' y) = r' y) (f : M →ₗ[R] N) (e : ∀ x, f (σ x) = σ' (f x)) :
    ∃ f₀ : M₀ →ₗ[R] N₀, Induces σ r r' f f₀ :=
  let ⟨j, _, hj, hr, _⟩ := h.split
  ⟨r' ∘ₗ f ∘ₗ j, h.isBrauerQuotient.induces (by simp [e, inv]) fun y => ⟨j y, LinearMap.congr_fun hj y, LinearMap.congr_fun hr y, rfl⟩⟩

namespace Induces
variable {f g : M → N} {f₀ g₀ : M₀ → N₀}

protected theorem id : Induces σ r r id id := fun _ _ => rfl

theorem unique (a : Induces σ r r' f f₀) (b : Induces σ r r' f g₀) (h : IsBrauerQuotient₃ p σ r) : f₀ = g₀ := funext fun y => by
  obtain ⟨x, hx, rfl⟩ := h.surj y
  rw [← a x hx, b x hx]

theorem add (a : Induces σ r r' f f₀) (b : Induces σ r r' g g₀) : Induces σ r r' (fun x => f x + g x) fun x => f₀ x + g₀ x :=
  fun x hx => by simp [a x hx, b x hx]

theorem sub (a : Induces σ r r' f f₀) (b : Induces σ r r' g g₀) : Induces σ r r' (fun x => f x - g x) fun x => f₀ x - g₀ x :=
  fun x hx => by simp [a x hx, b x hx]

theorem smul (a : Induces σ r r' f f₀) (c : R) : Induces σ r r' (c • f ·) (c • f₀ ·) := fun x hx => by simp [a x hx]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → M → N} {f₀ : ι → M₀ → N₀} (a : ∀ i ∈ s, Induces σ r r' (f i) (f₀ i)) :
    Induces σ r r' (∑ i ∈ s, f i ·) (∑ i ∈ s, f₀ i ·) := fun x hx => (map_sum ..).trans (sum_congr rfl fun i hi => a i hi x hx)

theorem comp {r'' : P → P₀} {g : N → P} {g₀} (b : Induces σ' r' r'' g g₀) (a : Induces σ r r' f f₀) (e : ∀ x, f (σ x) = σ' (f x)) :
    Induces σ r r'' (g ∘ f) (g₀ ∘ f₀) := fun x hx => (b (f x) (by rw [← e, hx])).trans (congrArg g₀ (a x hx))

end Induces

variable [DifferentialGrading M] [DifferentialGrading M₀] [DifferentialGrading N] [DifferentialGrading N₀] {f g : M → N} {f₀ g₀ : M₀ → N₀} {e : ℤ}

theorem IsPerm.exists_graded (h : IsPerm p σ r) : ∃ (j : M₀ →ₗ[R] M) (u : Module.End R M), Deg 0 j ∧ Deg 0 u ∧ (∀ y, σ (j y) = j y ∧ r (j y) = y) ∧
    ∀ x, j (r x) + ∑ k ∈ range p, (σ ^ k) (u ((σ ^ (p - k)) x)) = x := by
  obtain ⟨j, u, hj, hr, e⟩ := h.split
  obtain ⟨J, hJ⟩ := h.isDifferentialGraded0.exists_glue fun n => h.isDifferentialGraded₅.part n ∘ₗ j
  obtain ⟨U, hU⟩ := h.isDifferentialGraded₅.exists_glue fun n => h.isDifferentialGraded₅.part n ∘ₗ u
  have a (n x) : h.isDifferentialGraded₅.part n (σ x) = σ (h.isDifferentialGraded₅.part n x) := by simp [h.hom.deg.map_part h.isDifferentialGraded₅ h.isDifferentialGraded₅]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at hj hr
  refine ⟨J, U, fun n x hx => by simp [hJ n x hx, IsDifferentialGraded.part_mem], fun n x hx => by simp [hU n x hx, IsDifferentialGraded.part_mem],
    h.isDifferentialGraded0.induct (fun n x hx => ?_) (by simp +contextual), h.isDifferentialGraded₅.induct (fun n x hx => ?_) fun x y a b => ?_⟩
  · simp [hJ n x hx, ← a, hj, h.deg.map_part h.isDifferentialGraded₅ h.isDifferentialGraded0, hr, h.isDifferentialGraded0.part_self hx]
  · have m (k : ℕ) : (σ ^ k) x ∈ DifferentialGrading.X n := by rw [← h.isDifferentialGraded₅.part_self hx, ← pow_eqv (a n)]; exact IsDifferentialGraded.part_mem _ _ _
    simpa [hJ n (r x) (by simpa using h.deg hx), hU n _ (m _), pow_eqv (a n), h.isDifferentialGraded₅.part_self hx] using
      congrArg (h.isDifferentialGraded₅.part n) (LinearMap.congr_fun e x)
  · simp only [map_add, sum_add_distrib]
    rw [add_add_add_comm, a, b]

theorem Induces.deg (a : Induces σ r r' f f₀) (h : IsPerm p σ r) (h' : Deg 0 r') (k : Deg e f) : Deg e f₀ := fun n y hy => by
  obtain ⟨j, -, dj, -, hj, -⟩ := h.exists_graded
  simpa [a _ (hj y).1, (hj y).2] using h' (k (dj hy))

theorem Induces.isHom (a : Induces σ r r' f f₀) (h : IsPerm p σ r) (h' : IsPerm p σ' r') (eqv : ∀ x, f (σ x) = σ' (f x)) (k : IsHom e f) :
    IsHom e f₀ := by
  refine ⟨a.deg h h'.deg k.deg, fun y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.isBrauerQuotient.surj y
  rw [← a x hx, ← h.comm x hx, ← h'.comm _ (by rw [← eqv, hx]), ← a _ (by rw [← h.hom.comm, hx]), k.comm]

theorem Induces.htpy (a : Induces σ r r' f f₀) (b : Induces σ r r' g g₀) (h : IsPerm p σ r) (h' : IsPerm p σ' r') (H : M →ₗ[R] N)
    (deg : Deg (e + 1) H) (eqv : ∀ x, H (σ x) = σ' (H x)) (k : ∀ x, f x - g x = d (H x) + H (d x)) : Htpy R e f₀ g₀ := by
  obtain ⟨H₀, c⟩ := h.exists_induces h'.isBrauerQuotient.inv H eqv
  refine ⟨H₀, c.deg h h'.deg deg, fun y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.isBrauerQuotient.surj y
  rw [← a x hx, ← b x hx, ← c x hx, ← h.comm x hx, ← h'.comm _ (by rw [← eqv, hx]), ← c _ (by rw [← h.hom.comm, hx]), ← map_sub, k, map_add]

end ArtinAllFields.SphereSpectrum.SmithTheory

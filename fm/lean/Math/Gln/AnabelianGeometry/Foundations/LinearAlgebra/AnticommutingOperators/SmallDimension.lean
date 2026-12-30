import Mathlib

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingSmallDimension

open Module

section I

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem inv2 (h2 : (2 : K) ≠ 0) (σ τ : V →ₗ[K] V) (hσ : ∀ x, σ (σ x) = x)
    (hτ : Function.Injective τ) (hστ : ∀ x, σ (τ x) = -τ (σ x)) :
    finrank K V = 2 * finrank K (LinearMap.ker (σ - 1)) := by
  have hrange : LinearMap.range (σ - 1) = LinearMap.ker (σ + 1) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      simp [hσ]
    · intro hx
      have hx' : σ x = -x := by
        have : σ x + x = 0 := by simpa using hx
        exact eq_neg_of_add_eq_zero_left this
      refine ⟨-(2 : K)⁻¹ • x, ?_⟩
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_smul, hx']
      rw [show -x - x = (-(2:K)) • x by rw [neg_smul, two_smul]; abel, smul_smul]
      rw [show (-(2:K)⁻¹) * -(2:K) = 1 by rw [neg_mul_neg, inv_mul_cancel₀ h2], one_smul]
  have hrn := LinearMap.finrank_range_add_finrank_ker (σ - 1)
  rw [hrange] at hrn
  have h1 : ∀ x ∈ LinearMap.ker (σ - 1), τ x ∈ LinearMap.ker (σ + 1) := by
    intro x hx
    have hx' : σ x = x := by
      have : σ x - x = 0 := by simpa using hx
      exact sub_eq_zero.mp this
    simp [hστ, hx']
  have h2' : ∀ x ∈ LinearMap.ker (σ + 1), τ x ∈ LinearMap.ker (σ - 1) := by
    intro x hx
    have hx' : σ x = -x := by
      have : σ x + x = 0 := by simpa using hx
      exact eq_neg_of_add_eq_zero_left this
    simp [hστ, hx']
  have i1 : Function.Injective (τ.restrict h1) := by
    intro x y hxy
    apply Subtype.ext
    apply hτ
    have := congrArg Subtype.val hxy
    simpa using this
  have i2 : Function.Injective (τ.restrict h2') := by
    intro x y hxy
    apply Subtype.ext
    apply hτ
    have := congrArg Subtype.val hxy
    simpa using this
  have l1 := LinearMap.finrank_le_finrank_of_injective i1
  have l2 := LinearMap.finrank_le_finrank_of_injective i2
  omega

end I


section C

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

noncomputable def cj (a : Module.End K M) (m : K) : Module.End K M →ₗ[K] Module.End K M :=
  m⁻¹ • (LinearMap.mulLeft K a ∘ₗ LinearMap.mulRight K a)

theorem scaledTwoSidedMul_apply (a X : Module.End K M) (m : K) : cj a m X = m⁻¹ • (a * (X * a)) := by
  simp [cj]

theorem aa {a : Module.End K M} {m : K} (ha : a * a = m • 1) (Y : Module.End K M) :
    a * (a * Y) = m • Y := by
  rw [← mul_assoc, ha, smul_mul_assoc, one_mul]

theorem cj_involutive {a : Module.End K M} {m : K} (hm : m ≠ 0) (ha : a * a = m • 1) (X : Module.End K M) :
    cj a m (cj a m X) = X := by
  rw [scaledTwoSidedMul_apply, scaledTwoSidedMul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [mul_assoc]
  rw [ha, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, aa ha, smul_smul, smul_smul]
  rw [show m⁻¹ * m⁻¹ * m * m = 1 by field_simp, one_smul]

theorem mem_ker_cj_sub_one_iff_commute {a : Module.End K M} {m : K} (hm : m ≠ 0) (ha : a * a = m • 1) (X : Module.End K M) :
    X ∈ LinearMap.ker (cj a m - 1) ↔ a * X = X * a := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, scaledTwoSidedMul_apply]
  constructor
  · intro h
    calc a * X = a * (m⁻¹ • (a * (X * a))) := by rw [h]
      _ = X * a := by rw [mul_smul_comm, aa ha, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · intro h
    rw [← h, aa ha, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem cj_mul_of_anticommute {a b : Module.End K M} {m : K} (hab : a * b = -(b * a)) (X : Module.End K M) :
    cj a m (b * X) = -(b * cj a m X) := by
  rw [scaledTwoSidedMul_apply, scaledTwoSidedMul_apply, mul_smul_comm, ← smul_neg]
  congr 1
  rw [mul_assoc, ← mul_assoc a b, hab, neg_mul, mul_assoc]

theorem inj_of_sq {b : Module.End K M} {n : K} (hn : n ≠ 0) (hb : b * b = n • 1) :
    Function.Injective (LinearMap.mulLeft K b) := by
  intro X Y h
  have h' : b * (b * X) = b * (b * Y) := by simp only [LinearMap.mulLeft_apply] at h; rw [h]
  rw [aa hb, aa hb] at h'
  exact smul_right_injective _ hn h'

theorem count (h2 : (2 : K) ≠ 0) (a b : Module.End K M) (m n : K) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a * a = m • 1) (hb : b * b = n • 1) (hab : a * b = -(b * a)) :
    finrank K (Module.End K M) =
      4 * finrank K (Subalgebra.toSubmodule (Subalgebra.centralizer K ({a, b} : Set (Module.End K M)))) := by
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have s1 := inv2 h2 (cj a m) (LinearMap.mulLeft K b) (cj_involutive hm ha) (inj_of_sq hn hb)
    (fun X => by simpa using cj_mul_of_anticommute (m := m) hab X)
  set P := LinearMap.ker (cj a m - 1) with hP
  have hPσ : ∀ X ∈ P, cj b n X ∈ P := by
    intro X hX
    rw [mem_ker_cj_sub_one_iff_commute hm ha] at hX ⊢
    have hXY : ∀ Y, a * (X * Y) = X * (a * Y) := fun Y => by rw [← mul_assoc, hX, mul_assoc]
    have abY : ∀ Y, a * (b * Y) = -(b * (a * Y)) := fun Y => by
      rw [← mul_assoc, hab, neg_mul, mul_assoc]
    rw [scaledTwoSidedMul_apply, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_assoc, abY, hXY, hab, mul_neg, neg_neg]
  have hPτ : ∀ X ∈ P, LinearMap.mulLeft K a X ∈ P := by
    intro X hX
    rw [mem_ker_cj_sub_one_iff_commute hm ha] at hX ⊢
    simp only [LinearMap.mulLeft_apply]
    rw [mul_assoc, hX]
  have s2 := inv2 h2 ((cj b n).restrict hPσ) ((LinearMap.mulLeft K a).restrict hPτ)
    (fun X => Subtype.ext (cj_involutive hn hb X.1))
    (fun X Y h => Subtype.ext (inj_of_sq hm ha (congrArg Subtype.val h)))
    (fun X => Subtype.ext (by simpa using cj_mul_of_anticommute (m := n) hba X.1))
  have e : finrank K (LinearMap.ker ((cj b n).restrict hPσ - 1)) =
      finrank K (Subalgebra.toSubmodule (Subalgebra.centralizer K ({a, b} : Set (Module.End K M)))) := by
    have hinj : Function.Injective P.subtype := Subtype.val_injective
    have hEq : Submodule.map P.subtype (LinearMap.ker ((cj b n).restrict hPσ - 1)) =
        Subalgebra.toSubmodule (Subalgebra.centralizer K ({a, b} : Set (Module.End K M))) := by
      ext X
      simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨Y, hY, rfl⟩
        show a * Y.1 = Y.1 * a ∧ b * Y.1 = Y.1 * b
        have hY1 := (mem_ker_cj_sub_one_iff_commute hm ha Y.1).mp Y.2
        have hY2 : cj b n Y.1 = Y.1 := by
          have := congrArg Subtype.val (LinearMap.mem_ker.mp hY)
          simpa [sub_eq_zero] using this
        refine ⟨hY1, ?_⟩
        calc b * Y.1 = b * cj b n Y.1 := by rw [hY2]
          _ = Y.1 * b := by rw [scaledTwoSidedMul_apply, mul_smul_comm, aa hb, smul_smul, inv_mul_cancel₀ hn, one_smul]
      · rintro ⟨h1, h2⟩
        have hXP : X ∈ P := (mem_ker_cj_sub_one_iff_commute hm ha X).mpr h1
        refine ⟨⟨X, hXP⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        have h3 := (mem_ker_cj_sub_one_iff_commute hn hb X).mpr h2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h3
        simp [h3]
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective P.subtype hinj _), hEq]
  rw [s1, s2, e]; ring

end C

section S

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

theorem small (h2 : (2 : K) ≠ 0) (a b : Module.End K M) (m n : K) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a * a = m • 1) (hb : b * b = n • 1) (hab : a * b = -(b * a))
    (hpos : 0 < finrank K M) (h3 : finrank K M ≤ 3) :
    finrank K M = 2 ∧ ∀ X : Module.End K M, a * X = X * a → b * X = X * b → ∃ c : K, X = c • 1 := by
  have hc := count h2 a b m n hm hn ha hb hab
  rw [Module.finrank_linearMap] at hc
  have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos hpos
  set W := Subalgebra.toSubmodule (Subalgebra.centralizer K ({a, b} : Set (Module.End K M))) with hW
  have h1W : (1 : Module.End K M) ∈ W := (Subalgebra.centralizer K _).one_mem
  have hne : (⟨1, h1W⟩ : W) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp at this
  have hq : 0 < finrank K W := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩
  have hd : finrank K M = 2 := by
    interval_cases h : finrank K M <;> omega
  have hq1 : finrank K W = 1 := by rw [hd] at hc; omega
  refine ⟨hd, fun X hXa hXb => ?_⟩
  have hXW : X ∈ W := by
    simp only [W, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨hXa, hXb⟩
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hq1 ⟨X, hXW⟩
  exact ⟨c, by have := congrArg Subtype.val hc'; simpa using this.symm⟩

end S

end AnticommutingSmallDimension
end PadicSections.G.LocalCurveModels

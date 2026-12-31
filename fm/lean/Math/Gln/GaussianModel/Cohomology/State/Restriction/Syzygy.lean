import Gln.GaussianModel.Cohomology.State.Restriction.Graded
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section
namespace GaussianCohomology.State.Restrict
open Angles MvPolynomial TensorProduct Function Matrix Module
variable {k R : Type} [Field k] [Ring R] [Algebra k R] {r D N : ℕ} {m s t L : ℤ}

variable (k r) in
structure Complexes where
  K : Resolution k r (r + 1)
  [empty : IsEmpty (K.ι 0)]
  [nonempty : Nonempty (K.ι 1)]
  twist {n : ℕ} (a : K.ι (n + 1)) : K.twist a + n = r + 1
  koszul (n u) : u ᵥ* K.d n = 0 → (n = 0 → ∀ a, constantCoeff (u a) = 0) → ∃ w, w ᵥ* K.d (n + 1) = u
  {D : ℕ}
  F : Resolution k r D
  b : F.ι 0
  one (a) : a = b
  exact (n u) : u ᵥ* F.d n = 0 → ∃ w, w ᵥ* F.d (n + 1) = u

attribute [instance] Complexes.empty Complexes.nonempty

theorem rdim_freeDeg_eq_mul_coeff [Norm R] [Neumann R] (U : Type) [AddCommGroup U] [Module R U] [Module k U] [IsScalarTower k R U] [Module.Finite R U] (m t : ℕ) :
    rdim R ((freeDeg k R r U m).deg t) = rdim R U * (PowerSeries.X ^ m * (PowerSeries.invOneSubPow ℝ (r + 1)).1).coeff t := by
  refine (linearMapRealRank_of_injective (Flat.lTensor_preserves_injective_linearMap _ (forms k r _).injective_subtype)).trans ?_
  rw [rdim_tensor_eq_mul_finrank, PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with h
  · rw [← Nat.cast_sub h, finrank_forms]; simp
  · rw [forms_neg (by omega)]; simp

namespace Grading
variable {Z : WindowAlgebraModule k R (Poly k r)} (g : Grading Z) {C : Complexes k r}

structure Nice (C : Complexes k r) (s L m : ℤ) (N : ℕ) : Prop where
  bot {t : ℤ} : t < m → g.deg t = ⊥
  koszul (n : ℕ) (t : ℤ) : t + (r + 1 : ℕ) ≤ L → m + n ≤ t + r ∨ N ≤ n → g.Exact C.K n t
  flat (n : ℕ) (t : ℤ) : t + C.D ≤ L → s ≤ t → g.Exact C.F n t

def cover (m : ℤ) : free k R r (g.deg m) →ₗ[R] Z :=
  AlgebraTensorModule.lift ⟨⟨fun z => LinearMap.applyₗ' k z.1 ∘ₗ Z.act, fun _ _ => LinearMap.ext (by simp)⟩, fun _ _ => LinearMap.ext (by simp)⟩

theorem isHom_cover : (free k R r (g.deg m)).IsHom Z (g.cover m) := fun _ z =>
  z.inductionOn (fun u _ => (congrArg (Z.act · u) (mul_comm ..)).trans (Z.act_mul ..)) fun _ _ a b => by simp only [map_add, a, b]

namespace Nice
variable {g}

theorem generated (h : g.Nice C s L m N) (l : t < L) (c : m ≤ t ∨ N = 0) {U : Submodule R Z} (x : ∀ z ∈ g.deg t, ∀ i, Z.act (X i) z ∈ U) : g.deg (t + 1) ≤ U := fun z e => by
  obtain ⟨w, m, e⟩ := h.koszul 0 (t - r) (by omega) (by omega) (fun _ => z) (fun a => by have := C.twist a; convert e using 2; omega) (Subsingleton.elim ..)
  obtain ⟨b⟩ := C.nonempty
  rw [← show _ = z from congrFun e b, Z.mat_apply]
  refine sum_mem fun a _ => ?_
  have p := C.twist a; have q := C.twist b
  have : forms k r (1 : ℕ) ≤ (U.restrictScalars k).comap (LinearMap.applyₗ' k (w a) ∘ₗ Z.act) := by
    rw [forms_nat, homogeneousSubmodule_one_eq_span_X, Submodule.span_le, Set.range_subset_iff]
    exact x _ (by convert m a using 2; omega)
  exact this (by rw [show ((1 : ℕ) : ℤ) = C.K.twist b - C.K.twist a by omega]; exact C.K.homogeneous _ a b)

theorem eq_bot (h : g.Nice C s L m 0) (l : t ≤ L) : g.deg t = ⊥ := by
  obtain c | c := lt_or_ge t (m - 1)
  · exact h.bot (by omega)
  induction t, c using Int.leInduction with
  | base => exact h.bot (by omega)
  | succ t _ ih => exact eq_bot_iff.2 (h.generated l (.inr rfl) (by simp [ih (by omega)]))

theorem covers (h : g.Nice C s L m N) : (freeDeg k R r (g.deg m) m).Covers g (g.cover m) L := by
  refine ⟨g.isHom_cover, fun {t} l => le_antisymm (Submodule.map_le_iff_le_comap.2 fun z e => ?_) ?_⟩
  · exact free_induction e (fun u _ p => g.act_mem p u.2 (by ring)) fun _ _ => add_mem
  obtain c | c := lt_or_ge t m
  · simp [h.bot c]
  induction t, c using Int.leInduction with
  | base => exact fun z e => ⟨⟨z, e⟩ ⊗ₜ 1, tmul_mem _ (by rw [sub_self]; exact isWeightedHomogeneous_one ..), Z.act_one z⟩
  | succ t c ih =>
    refine h.generated l (.inl c) fun z e i => ?_
    obtain ⟨y, a, rfl⟩ := ih (by omega) e
    exact ⟨_, act_mem _ (isWeightedHomogeneous_X k _ i) a rfl, g.isHom_cover ..⟩

theorem ker [RegularRing R] [Projective R Z] (h : g.Nice C s L m (N + 1)) : ((freeDeg k R r (g.deg m) m).ker g.isHom_cover).Nice C s L (m + 1) N := by
  have bot {t} (l : t < m + 1) : ((freeDeg k R r (g.deg m) m).ker g.isHom_cover).deg t = ⊥ := eq_bot_iff.2 fun z e => by
    obtain ⟨u, rfl⟩ : ∃ u, u ⊗ₜ 1 = z := by
      refine free_induction e.1 (fun u p e => ?_) fun _ _ ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, by rw [add_tmul, a, b]⟩
      obtain l | rfl := (Int.lt_add_one_iff.1 l).lt_or_eq
      · rw [forms_neg (by omega)] at e; exact ⟨0, by simp [show p = 0 from e]⟩
      · rw [sub_self, ← Nat.cast_zero, forms_nat, homogeneousSubmodule_zero] at e
        obtain ⟨c, rfl⟩ := e
        exact ⟨c • u, smul_tmul ..⟩
    simp [show u = 0 from Subtype.ext ((Z.act_one _).symm.trans e.2)]
  refine ⟨bot, fun n t l c => ?_, fun n t l c => h.covers.exact l (free_exact fun u _ => C.exact n u) (h.flat _ t l c)⟩
  by_cases q : t + r < m
  · exact exact_of_bot fun a => bot (by have := C.twist a; omega)
  refine h.covers.exact l (free_exact fun u e z => C.koszul n u z fun _ a => ?_) (h.koszul _ t l (by omega))
  exact IsWeightedHomogeneous.coeff_eq_zero (e a) 0 (by have := C.twist a; rw [map_zero]; omega)

end Nice
end Grading
end GaussianCohomology.State.Restrict

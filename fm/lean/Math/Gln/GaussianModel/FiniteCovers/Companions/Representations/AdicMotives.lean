import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Mathlib.NumberTheory.Padics.Complex

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Matrix

variable {ℓ d : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) {H : Subgroup GalQ} {u : GalQ → ℂ}

theorem irreducible_map {G K K' : Type} [Field K] [Field K'] (e : K ≃+* K') {ρ : G → Matrix (Fin d) (Fin d) K} (h : SlidingFunctions.IsIrreducible ρ) :
    SlidingFunctions.IsIrreducible fun g => (ρ g).map e := by
  refine ⟨h.1, fun V s => ?_⟩
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have onto : Function.Surjective (along e.toRingHom (X := Fin d)) := e.surjective.comp_left
  refine (h.2 (V.comap (along e.toRingHom)) fun g x m => ?_).imp (fun k => ?_) fun k => Submodule.comap_injective_of_surjective onto k
  · exact (congrArg (· ∈ V) (funext (e.toRingHom.map_mulVec (ρ g) x))).mpr (s g _ m)
  · rw [← V.map_comap_eq_of_surjective onto, k, Submodule.map_bot]

theorem continuous_of_adic (h : u ∈ adic (j.toRingHom.comp (algebraMap ℚ_[ℓ] _))) : Continuous fun σ => j.symm (u σ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨x, c, rfl⟩ := m; exact ((continuous_algebraMap ℚ_[ℓ] _).comp c).congr fun _ => (j.symm_apply_apply _).symm
  | algebraMap c => exact continuous_const (y := j.symm c)
  | add _ _ _ _ a b => exact (a.add b).congr (by simp)
  | mul _ _ _ _ a b => exact (a.mul b).congr (by simp)

theorem exists_continuous (c : IsChar H u) (h : u ∈ adic (j.toRingHom.comp (algebraMap ℚ_[ℓ] _))) (e : dim u = d) :
    ∃ r : H →ₜ* GL (Fin d) (PadicAlgCl ℓ), IsSemisimple (fun σ => (r σ).1) ∧ (IsIrr H u → SlidingFunctions.IsIrreducible fun σ => (r σ).1) ∧
      (∀ σ : H, σ.1 ∈ kernel u → r σ = 1) ∧ ∀ σ, ((r σ).1.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots = eigen u σ := by
  obtain ⟨n, ρ, rfl, tight, irr⟩ : ∃ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) ℂ), char ρ = u ∧ Tight ρ ∧ (IsIrr H u → SlidingFunctions.IsIrreducible ρ) := by
    by_cases i : IsIrr H u
    · exact let ⟨n, ρ, i, e⟩ := i; ⟨n, ρ, e, isSemisimple_iff.1 i.semisimple, fun _ => i⟩
    · exact let ⟨n, ρ, t, e⟩ := c.exists_tight; ⟨n, ρ, e, t, (absurd · i)⟩
  obtain rfl : n = d := by simpa using e
  let r := j.symm.toRingHom.mapMatrix.toMonoidHom.comp ρ
  have t : Tight r := (tight_map ρ _).2 tight
  have tr : char r = fun σ => j.symm (char ρ σ) := char_eq (by simp +contextual [char_of_notMem]) (by simp [r, trace])
  have cont : Continuous r := continuous_matrix fun a b =>
    ((continuous_of_mem_translates (tight_iff.1 t (.single b a 1)) (tr ▸ continuous_of_adic j h)).comp continuous_subtype_val).congr fun _ => by simp [trace_mul_single]
  refine ⟨⟨r.toHomUnits, Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩⟩, isSemisimple_iff.2 t, fun i => irreducible_map j.symm (irr i),
    fun σ m => Units.ext ?_, fun σ => ?_⟩
  · exact (congrArg j.symm.toRingHom.mapMatrix ((mem_kernel_char (isSemisimple_iff.2 tight)).1 m)).trans (map_one _)
  · rw [eigen_char, ← charpoly_map]; congr 2; ext; exact j.apply_symm_apply _

end FiniteCoverTheory.FrobeniusIntegralMatrices.Reps

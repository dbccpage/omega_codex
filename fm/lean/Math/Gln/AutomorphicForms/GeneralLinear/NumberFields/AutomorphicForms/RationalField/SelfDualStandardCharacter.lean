import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Mathlib.RingTheory.DedekindDomain.Different

open NumberField IsDedekindDomain GaussianFoundations.Ideles RankTwoForms.Statement Automorphic Automorphic.Tate
open scoped Classical FourierTransform

namespace GeneralLinearForms.NoTransfers
variable {F : Type} [Field F] [NumberField F]

theorem trace_int {z : Adele F} (h : ∀ u ∈ cube F 0, psi (u * z) = 1) {c : F} (m : z + algebraMap F _ c ∈ integral F) (a : 𝓞 F) :
    ∃ n : ℤ, Algebra.trace ℚ F (a * c) = n := by
  have : 𝐞 (tr (mixedEmbedding F a * mixedEmbedding F c)) = 1 := by
    let u := withArch 0 (algebraMap F (Adele F) a)
    have i : u ∈ integral F := algebraMap_mem_integral a
    rw [← psi_withArch, show withArch (mixedEmbedding F a * mixedEmbedding F c) 0 = algebraMap F _ (a * c) - u * (z + algebraMap F _ c) + u * z by
      apply Adele.ext <;> simp [u, mul_add], AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, psi_algebraMap, h u ⟨by simp [u], i⟩,
      psi_finite (by simp [u]) (mul_mem i m), div_one, one_mul]
  rw [← map_mul, tr_embedding, fourierChar_eq_one] at this
  exact this.imp fun n e => by exact_mod_cast e

theorem s_dual : St_dual := fun F _ _ w s x => by
  have := w.isPrime
  have nd := not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 (s w rfl).1)
  obtain ⟨d, hd, dw⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 nd)
  simp only [RamanujanBound.Change.localAdditiveCharacter₂_eq_one, map_one, one_mul]
  refine ⟨fun p => ?_, fun l u m => psi_adeleAt (by grw [norm_mul, l, m, one_mul])⟩
  obtain ⟨c, m⟩ := exists_add_integral (adeleAt w x)
  have t := trace_int (fun u m => mul_adeleAt u x ▸ p _ (m.2 w)) m
  have hc : c ∈ Submodule.traceDual (𝓞 ℚ) ℚ (1 : Submodule (𝓞 F) F) := Submodule.mem_traceDual.2 fun a ha => by
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 ha
    obtain ⟨n, e⟩ := t a
    exact ⟨n, by rw [map_intCast, Algebra.traceForm_apply, mul_comm, ← e]⟩
  have hd' : (d : F) ∈ IsLocalization.coeSubmodule F (differentIdeal (𝓞 ℚ) (𝓞 F)) := ⟨d, hd, rfl⟩
  rw [coeSubmodule_differentIdeal (𝓞 ℚ) ℚ, Submodule.mem_div_iff_forall_mul_mem] at hd'
  obtain ⟨b, e⟩ := Submodule.mem_one.1 (hd' c hc)
  have i : algebraMap F (Adele F) d * adeleAt w x ∈ integral F := by
    have := sub_mem (mul_mem (algebraMap_mem_integral d) m) (algebraMap_mem_integral b)
    rwa [show (b : F) = d * c from e, map_mul, mul_add, add_sub_cancel_right] at this
  have j := mem_integral.1 i w
  have o : 1 ≤ ‖algebraMap F (w.adicCompletion F) d‖ := not_lt.1 (mt (norm_int_lt_iff w d).1 dw)
  rw [map_mul, ev_algebraMap, norm_mul] at j
  simp only [ev_adeleAt] at j
  exact (le_mul_of_one_le_left (norm_nonneg _) o).trans j

end GeneralLinearForms.NoTransfers

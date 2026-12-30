import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.TraceAlongChain

noncomputable section

namespace PadicSections
namespace G
namespace HenselNilpotentIteration

open Polynomial

private lemma nil_of_mem {B : Type} [CommRing B] {I : Ideal B} {n : ℕ} (hn : I ^ n = ⊥)
    {x : B} (hx : x ∈ I) : x ^ n = 0 := by
  have := Ideal.pow_mem_pow hx n
  rw [hn] at this
  simpa using this

private lemma iter_mem {B : Type} [CommRing B] (I : Ideal B) (F : B[X]) (a : B)
    (ha : F.eval a ∈ I) (k : ℕ) : F.newtonMap^[k] a - a ∈ I := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, newtonMap_apply]
    have h1 : F.eval (F.newtonMap^[k] a) - F.eval a ∈ I := by
      obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (F.newtonMap^[k] a) a F
      rw [hc]; exact I.mul_mem_right _ ih
    have h2 : F.eval (F.newtonMap^[k] a) ∈ I := by
      simpa using I.add_mem h1 ha
    have h3 : aeval (F.newtonMap^[k] a) F ∈ I := by
      simpa [coe_aeval_eq_eval] using h2
    have : F.newtonMap^[k] a - Ring.inverse (aeval (F.newtonMap^[k] a) (derivative F)) *
        aeval (F.newtonMap^[k] a) F - a =
        (F.newtonMap^[k] a - a) - Ring.inverse (aeval (F.newtonMap^[k] a) (derivative F)) *
        aeval (F.newtonMap^[k] a) F := by ring
    rw [this]
    exact I.sub_mem ih (I.mul_mem_left _ h3)

theorem hensn_holds : PadicSections.G.StableImageTrace.HenselNilpotentIdeal := by
  intro B _ I hI F a ha hu
  obtain ⟨n, hn⟩ := hI
  have hnil : IsNilpotent (aeval a F) := ⟨n, by simpa [coe_aeval_eq_eval] using nil_of_mem hn ha⟩
  have hu' : IsUnit (aeval a (derivative F)) := by simpa [coe_aeval_eq_eval] using hu
  refine ⟨F.newtonMap^[n] a, ⟨iter_mem I F a ha n, ?_⟩, ?_⟩
  · have hd := aeval_pow_two_pow_dvd_aeval_iterate_newtonMap hnil hu' n
    have h0 : (aeval a F) ^ (2 ^ n) = 0 :=
      pow_eq_zero_of_le (n.lt_two_pow_self).le (by simpa [coe_aeval_eq_eval] using nil_of_mem hn ha)
    rw [h0, zero_dvd_iff] at hd
    simpa [coe_aeval_eq_eval] using hd
  · rintro y ⟨hy1, hy2⟩
    obtain ⟨r, -, hr⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hnil hu'
    have hb : IsNilpotent (a - F.newtonMap^[n] a) ∧ aeval (F.newtonMap^[n] a) F = 0 := by
      refine ⟨⟨n, nil_of_mem hn ?_⟩, ?_⟩
      · simpa using I.neg_mem (iter_mem I F a ha n)
      · have hd := aeval_pow_two_pow_dvd_aeval_iterate_newtonMap hnil hu' n
        have h0 : (aeval a F) ^ (2 ^ n) = 0 :=
          pow_eq_zero_of_le (n.lt_two_pow_self).le (by simpa [coe_aeval_eq_eval] using nil_of_mem hn ha)
        rw [h0, zero_dvd_iff] at hd
        exact hd
    have hy : IsNilpotent (a - y) ∧ aeval y F = 0 := by
      refine ⟨⟨n, nil_of_mem hn ?_⟩, by simpa [coe_aeval_eq_eval] using hy2⟩
      simpa using I.neg_mem hy1
    rw [hr y hy, hr _ hb]

end HenselNilpotentIteration
end G
end PadicSections

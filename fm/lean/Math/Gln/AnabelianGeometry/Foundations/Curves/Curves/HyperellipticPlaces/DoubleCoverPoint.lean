import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem exists_place_at_double_cover_point {K F : Type u} [Field K] [Field F] [Algebra K F] {u z : F} {h : K[X]}
    (hz : z ^ 2 = aeval u h)
    (hind : ∀ p q : K[X], aeval u p + aeval u q * z = 0 → p = 0 ∧ q = 0)
    (c d : K) (hcd : d ^ 2 = h.eval c) :
    ∃ V : B.HPlace K F, V.1.valuation (u - algebraMap K F c) < 1 ∧
      V.1.valuation (z - algebraMap K F d) < 1 := by
  let S : Subring F :=
    { carrier := {w | ∃ p q : K[X], w = aeval u p + aeval u q * z}
      mul_mem' := by
        rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
        refine ⟨p * p' + q * q' * h, p * q' + q * p', ?_⟩
        simp only [map_add, map_mul]
        linear_combination (aeval u q * aeval u q') * hz
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
        exact ⟨p + p', q + q', by simp only [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨p, q, rfl⟩
        exact ⟨-p, -q, by simp only [map_neg]; ring⟩ }
  have huS : u - algebraMap K F c ∈ S := ⟨X - C c, 0, by simp⟩
  have hzS : z - algebraMap K F d ∈ S :=
    ⟨-C d, 1, by simp only [map_neg, aeval_C, map_one, one_mul]; ring⟩
  let I : Ideal S := Ideal.span {⟨_, huS⟩, ⟨_, hzS⟩}
  have hI : I ≠ ⊤ := by
    intro hT
    have h1 : (1 : S) ∈ I := hT ▸ Submodule.mem_top
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 h1
    obtain ⟨p0, p1, hα⟩ := α.2
    obtain ⟨q0, q1, hβ⟩ := β.2
    have hF : (α : F) * (u - algebraMap K F c) + (β : F) * (z - algebraMap K F d) = 1 := by
      have := congrArg Subtype.val hαβ
      simpa using this
    rw [hα, hβ] at hF
    obtain ⟨hA, hB⟩ := hind (p0 * (X - C c) - C d * q0 + q1 * h - 1)
      (p1 * (X - C c) + q0 - C d * q1) (by
        simp only [map_add, map_sub, map_mul, map_one, aeval_X, aeval_C]
        linear_combination hF - (aeval u q1) * hz)
    have eA := congrArg (eval c) hA
    have eB := congrArg (eval c) hB
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero] at eA eB
    have h10 : (1 : K) = 0 := by
      linear_combination -eA - d * eB - (eval c q1) * hcd
    exact one_ne_zero h10
  obtain ⟨V, hSV, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have mu : u - algebraMap K F c ∈ V.nonunits :=
    @hsub (u - algebraMap K F c) ⟨⟨_, huS⟩, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  have mz : z - algebraMap K F d ∈ V.nonunits :=
    @hsub (z - algebraMap K F d)
      ⟨⟨_, hzS⟩, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  have hK : ∀ k : K, algebraMap K F k ∈ V := fun k => hSV ⟨C k, 0, by simp⟩
  have hne : V ≠ ⊤ := by
    rintro rfl
    have h0 : u - algebraMap K F c ≠ 0 := by
      intro h0
      exact X_sub_C_ne_zero c (hind (X - C c) 0 (by simp [h0])).1
    exact ((ValuationSubring.mem_nonunits_iff_or _).1 mu).elim h0
      (fun hn => hn (ValuationSubring.mem_top _))
  exact ⟨⟨V, hK, hne⟩, (V.mem_nonunits_iff).1 mu,
    (V.mem_nonunits_iff).1 mz⟩

end K
end PadicSections

end

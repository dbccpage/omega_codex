import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors

namespace PadicSections
namespace G

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem moebius_sub_one {g : L} {a b : k} (hb : g - algebraMap k L b ≠ 0) :
    (g - algebraMap k L a) * (g - algebraMap k L b)⁻¹ - algebraMap k L 1 =
      algebraMap k L (b - a) * (g - algebraMap k L b)⁻¹ := by
  rw [map_one, map_sub]
  field_simp
  ring

theorem moebius_sub_const_eq {g : L} {a b c : k} (hb : g - algebraMap k L b ≠ 0) (hbc : b ≠ c) :
    (g - algebraMap k L a) * (g - algebraMap k L b)⁻¹ - algebraMap k L ((a - c) / (b - c)) =
      algebraMap k L ((b - a) / (b - c)) *
        ((g - algebraMap k L c) * (g - algebraMap k L b)⁻¹) := by
  have h1 : algebraMap k L b - algebraMap k L c ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 hbc)
  rw [map_div₀, map_div₀, map_sub, map_sub, map_sub]
  field_simp
  ring

theorem moebius_inverse_sub_const_eq {x g' : L} {t0 t1 tc la : k} (h1c : t1 ≠ tc)
    (hA : x - algebraMap k L t1 ≠ 0)
    (hg : g' = algebraMap k L la * ((x - algebraMap k L t0) * (x - algebraMap k L t1)⁻¹)) :
    g' - algebraMap k L (la - la * (t1 - t0) / (t1 - tc)) =
      algebraMap k L (la * (t1 - t0) / (t1 - tc)) *
        ((x - algebraMap k L tc) * (x - algebraMap k L t1)⁻¹) := by
  have h2 : algebraMap k L t1 - algebraMap k L tc ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 h1c)
  subst hg
  rw [map_sub, map_div₀, map_mul, map_sub, map_sub]
  field_simp
  ring

theorem not_isNonconstantFunction_of_moebius {g u : L} {a b : k} (hab : a ≠ b) (hb : g - algebraMap k L b ≠ 0)
    (hu : u = (g - algebraMap k L a) * (g - algebraMap k L b)⁻¹) (hk : ¬ IsNonconstantFunction k u) :
    ¬ IsNonconstantFunction k g := by
  unfold IsNonconstantFunction at *
  push Not at *
  obtain ⟨ka, hka⟩ := hk
  subst hu
  have e : g - algebraMap k L a = algebraMap k L ka * (g - algebraMap k L b) := by
    rw [hka]; field_simp
  by_cases h1 : ka = 1
  · subst h1
    rw [map_one, one_mul] at e
    exact absurd ((algebraMap k L).injective (by linear_combination -e)) hab
  · have h2 : (1 : L) - algebraMap k L ka ≠ 0 := by
      rw [← map_one (algebraMap k L), ← map_sub]
      exact (map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm h1))
    refine ⟨(a - ka * b) / (1 - ka), ?_⟩
    rw [map_div₀, map_sub, map_sub, map_mul, map_one]
    field_simp
    linear_combination -e
end

end G
end PadicSections

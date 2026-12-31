import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity

noncomputable section

open Classical

namespace PadicSections.G.ThetaMultiplierRationality

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_of_int (L : IntermediateField K Ω) [IsAlgClosed L] {a : Ω} (ha : IsIntegral L a) :
    a ∈ L := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible ha)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L a h1
  rw [← hc]; exact c.2

theorem mem_of_pow (L : IntermediateField K Ω) [IsAlgClosed L] {a : Ω} {n : ℕ} (hn : 0 < n)
    (ha : a ^ n ∈ L) : a ∈ L := by
  apply mem_of_int L
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨a ^ n, ha⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

theorem k0_le {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hU : IsUniversalDomain p K k Ω) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) : k0 K k Ω ≤ L := by
  have : IsAlgClosed L := hL.1
  rintro a ⟨t, rfl⟩
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have ht : IsIntegral K t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have h2 : IsIntegral K ((IsScalarTower.toAlgHom K k Ω) t) := ht.map _
  exact mem_of_int L (h2.tower_top)

variable {T : ThetaVarietyData K Ω}

theorem isRationalPoint_mono {L L' : IntermediateField K Ω} (hLL : L ≤ L') {X : T.M} (h : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L' X := fun σ hσ => h σ (fun c hc => hσ c (hLL hc))

theorem isRationalPoint_add {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X + Y) := fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem isRationalPoint_neg {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L (-X) :=
  fun σ hσ => by rw [smul_neg, hX σ hσ]

theorem isRationalPoint_nsmul {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℕ) :
    T.IsFixedOverSubfield L (n • X) := fun σ hσ => by rw [smul_comm, hX σ hσ]

theorem isRationalPoint_sub {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X - Y) := by rw [sub_eq_add_neg]; exact isRationalPoint_add hX (isRationalPoint_neg hY)

theorem lam_mem {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {y A : T.M} (hy : y ∈ T.Λ) (hyL : T.IsFixedOverSubfield L y) (hA : T.IsFixedOverSubfield L A) :
    T.cx y * T.χx y A ∈ L := by
  have : IsAlgClosed L := hL.1
  obtain ⟨A1, hA1, hne⟩ := hT.o11 {A} {1, -1} (by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact fun h' => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h')
    · intro h'
      have : (p : ℤ) ∣ 1 := by simpa using h'
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this))
  have hA1L : T.IsFixedOverSubfield L A1 := isRationalPoint_mono (k0_le hU L hL) hA1
  have n1 := hne A (by simp) 1 (by simp)
  have n2 := hne A (by simp) (-1) (by simp)
  simp only [one_smul, neg_smul, one_smul] at n1 n2
  have hZ1 : T.IsFixedOverSubfield L (A + A1) := isRationalPoint_add hA hA1L
  have hZ2 : T.IsFixedOverSubfield L (A + -A1) := isRationalPoint_add hA (isRationalPoint_neg hA1L)
  have m1 := (hT.o6a L hL _ hZ1).1
  have m2 := (hT.o6a L hL _ hZ2).1
  have m3 := (hT.o6a L hL _ (isRationalPoint_add hZ1 hyL)).1
  have m4 := (hT.o6a L hL _ (isRationalPoint_add hZ2 hyL)).1
  have key : (T.cx y * T.χx y A) ^ 2 =
      T.ϑ (A + A1 + y) / T.ϑ (A + A1) * (T.ϑ (A + -A1 + y) / T.ϑ (A + -A1)) := by
    rw [theta_add hT hy, theta_add hT hy, chi_add_right T hy, chi_add_right T hy]
    have e : T.χx y (-A1) = (T.χx y A1)⁻¹ := by
      have e0 : T.χx y 0 = 1 := by simpa using chi_nsmul_right T hy 0 A1
      rw [show -A1 = 0 - A1 by simp, chi_sub_right T hy, e0, one_div]
    rw [e]
    have := chi_ne_zero T y A1
    field_simp
  apply mem_of_pow L (n := 2) (by norm_num)
  rw [key]
  exact L.mul_mem (L.div_mem m3 m1) (L.div_mem m4 m2)

end PadicSections.G.ThetaMultiplierRationality

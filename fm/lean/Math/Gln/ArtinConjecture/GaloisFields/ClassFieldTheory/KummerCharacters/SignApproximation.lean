import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.RealInequality
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem sign_approx {F : Fld} (hF : FiniteDimensional ℚ F) (I : Finset (Qb →+* ℂ))
    (hI : ∀ φ ∈ I, ∀ φ' ∈ I, ((∀ x ∈ F, φ x = φ' x) ∨ ∀ x ∈ F, φ x = star (φ' x)) → φ = φ')
    (hre : ∀ φ ∈ I, ∀ x ∈ F, (φ x).im = 0)
    (s : (Qb →+* ℂ) → ℚ) (hs : ∀ φ ∈ I, s φ = 1 ∨ s φ = -1)
    {a1 m : Qb} (ha1 : a1 ∈ F) (hm : m ∈ F) (m0 : m ≠ 0) :
    ∃ y ∈ F, IsIntegral ℤ y ∧ ∀ φ ∈ I, 0 < (s φ : ℝ) * (φ (a1 + m * y)).re := by
  have : NumberField F := { to_finiteDimensional := hF }
  let ψ : I → (F →+* ℂ) := fun i => (i.1).comp (algebraMap F Qb)
  let w : I → NumberField.InfinitePlace F := fun i => NumberField.InfinitePlace.mk (ψ i)
  let v : I → AbsoluteValue F ℝ := fun i => (w i).1
  have hv : ∀ i x, v i x = ‖i.1 (x : Qb)‖ := fun i x => rfl
  have nt : ∀ i, (v i).IsNontrivial := fun i => (w i).isNontrivial
  have pw : Pairwise fun i j => ¬ (v i).IsEquiv (v j) := by
    intro i j hij heq
    have e : w i = w j := NumberField.InfinitePlace.eq_iff_isEquiv.2 heq
    apply hij; apply Subtype.ext
    rcases NumberField.InfinitePlace.mk_eq_iff.1 e with h | h
    · exact hI _ i.2 _ j.2 (Or.inl fun x hx => RingHom.congr_fun h ⟨x, hx⟩)
    · refine hI _ i.2 _ j.2 (Or.inr fun x hx => ?_)
      have := RingHom.congr_fun h ⟨x, hx⟩
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at this
      change (starRingEnd ℂ) (i.1 x) = j.1 x at this
      rw [← this, starRingEnd_apply, star_star]
  have hrr : ∀ i : I, (i.1 m).re ≠ 0 := fun i h =>
    (map_ne_zero i.1).2 m0 (Complex.ext h (hre _ i.2 m hm))
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ i : I, (|(i.1 m).re| + ‖i.1 a1‖) / (i.1 m).re ^ 2)
  let t : I → F := fun i => (((R : ℚ) * s i.1 : ℚ) : F) * ⟨m, hm⟩
  let U : Set ((i : I) → WithAbs (v i)) := ⋂ i, {z | ‖z i - WithAbs.toAbs (v i) (t i)‖ < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const
  have hz : (fun i => WithAbs.toAbs (v i) (t i)) ∈ U := Set.mem_iInter.2 fun i => by simp
  obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi nt pw).exists_mem_open hU ⟨_, hz⟩
  have hx' : ∀ i : I, ‖i.1 (x : Qb) - ((R : ℂ) * (s i.1 : ℂ)) * i.1 m‖ < 1 := by
    intro i
    have h1 := Set.mem_iInter.1 hx i
    have e : ‖(algebraMap F ((i : I) → WithAbs (v i)) x) i - WithAbs.toAbs (v i) (t i)‖ = v i (x - t i) := rfl
    rw [Set.mem_ofPred_eq, e, hv] at h1
    convert h1 using 2
    simp [t, map_sub, map_mul]
  obtain ⟨d, d0, hd⟩ := int_mul (x : Qb)
  refine ⟨(d : Qb) * ((d : Qb) * x), mul_mem (intCast_mem F d) (mul_mem (intCast_mem F d) x.2),
    (IsIntegral.of_finite ℤ (d : ℤ) |>.algebraMap).mul hd, fun φ hφ => ?_⟩
  let i : I := ⟨φ, hφ⟩
  have hmi : (φ m).im = 0 := hre φ hφ m hm
  have hsum : (|(φ m).re| + ‖φ a1‖) / (φ m).re ^ 2 ≤ ∑ j : I, (|(j.1 m).re| + ‖j.1 a1‖) / (j.1 m).re ^ 2 :=
    Finset.single_le_sum (f := fun j : I => (|(j.1 m).re| + ‖j.1 a1‖) / (j.1 m).re ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have hX : |(φ x).re - R * (s φ : ℝ) * (φ m).re| < 1 := by
    have := hx' i
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)) this
    simp [Complex.mul_re, hmi]
    rfl
  have hA : (|(φ m).re| + |(φ a1).re|) / (φ m).re ^ 2 < R := by
    refine lt_of_le_of_lt (le_trans ?_ hsum) hR
    gcongr
    exact Complex.abs_re_le_norm _
  have hd2 : (1 : ℝ) ≤ (d : ℝ) * d := by
    have : (1 : ℤ) ≤ d * d := by nlinarith [Int.one_le_abs d0, abs_mul_abs_self d]
    exact_mod_cast this
  have key := real_key (φ a1).re (φ m).re (φ x).re R (s φ) ((d : ℝ) * d)
    (by rcases hs φ hφ with h | h <;> simp [h]) (hrr i) hX hA hd2
  convert key using 2
  simp [Complex.mul_re, hmi]
  ring

end ArtinGaloisProofs.KummerLocalPowers

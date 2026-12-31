import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

theorem sa_roots_finite {k : Type} [Field k] (C : ℕ) (w : kˣ) (hC : 0 < C) :
    {y : kˣ | y ^ C = w}.Finite := by
  classical
  have h : ((↑) : kˣ → k) '' {y : kˣ | y ^ C = w} ⊆
      ((Polynomial.nthRoots C (w : k)).toFinset : Set k) := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_nthRoots hC, ← Units.val_pow_eq_pow_val, hy]
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset h) Units.val_injective.injOn

theorem sa_level {k : Type} [Field k] (x : Hat k) (C : ℕ) (w : kˣ) (hC : 0 < C)
    (h : ∀ M : ℕ+, ∃ z : kˣ, x.1 M ^ C = w * z ^ (M : ℕ)) (M : ℕ+) :
    ∃ y : kˣ, y ^ C = w ∧ ∃ z : kˣ, x.1 M = y * z ^ (M : ℕ) := by
  set N : ℕ+ := M * ⟨C, hC⟩ with hNdef
  have hN : ((N : ℕ+) : ℕ) = (M : ℕ) * C := PNat.mul_coe _ _
  obtain ⟨z, hz⟩ := h N
  obtain ⟨z', hz'⟩ := x.2 M N (dvd_mul_right M _)
  rw [hN] at hz
  refine ⟨x.1 N * (z ^ (M : ℕ))⁻¹, ?_, z * z'⁻¹, ?_⟩
  · rw [mul_pow, hz, inv_pow, ← pow_mul, mul_inv_cancel_right]
  · rw [hz', mul_pow, inv_pow]
    group

theorem sa_root : RootStatement₂ := by
  intro k _ x C w hC h
  have : Finite {y : kˣ | y ^ C = w} := (sa_roots_finite C w hC).to_subtype
  choose f hf using fun j : ℕ => sa_level x C w hC h ⟨j.factorial, Nat.factorial_pos j⟩
  let g : ℕ → {y : kˣ | y ^ C = w} := fun j => ⟨f j, (hf j).1⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber g
  refine ⟨y.1, y.2, fun M => ?_⟩
  obtain ⟨j, hj, hjM⟩ := (Set.infinite_coe_iff.mp hy).exists_gt (M : ℕ)
  have hfj : f j = y.1 := congrArg Subtype.val (show g j = y from hj)
  have hd : (M : ℕ) ∣ j.factorial := Nat.dvd_factorial M.pos hjM.le
  obtain ⟨q, hq⟩ := hd
  obtain ⟨z, e1⟩ := (hf j).2
  obtain ⟨z', e2⟩ := x.2 M ⟨j.factorial, Nat.factorial_pos j⟩
    (PNat.dvd_iff.mpr ⟨q, by simpa using hq⟩)
  simp only [PNat.mk_coe] at e1
  rw [hfj, show z ^ j.factorial = z ^ ((M : ℕ) * q) by rw [hq]] at e1
  have e3 : x.1 M = x.1 ⟨j.factorial, Nat.factorial_pos j⟩ * (z' ^ (M : ℕ))⁻¹ := by
    rw [e2]; group
  refine ⟨z ^ q * z'⁻¹, ?_⟩
  rw [e3, e1, mul_pow, inv_pow, mul_comm (M : ℕ) q, pow_mul, mul_assoc]

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma

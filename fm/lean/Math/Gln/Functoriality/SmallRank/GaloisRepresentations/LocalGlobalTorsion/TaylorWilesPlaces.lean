import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def matrixConjRingHom {n : ℕ} {S : Type} [CommRing S] (X : GL (Fin n) S) :
    Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n) S where
  toFun m := X.val * m * (X⁻¹).val
  map_one' := by simp
  map_mul' a b := by
    have : (X⁻¹).val * X.val = 1 := by simp
    calc X.val * (a * b) * (X⁻¹).val = X.val * a * 1 * b * (X⁻¹).val := by simp [mul_assoc]
      _ = _ := by rw [← this]; simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]

theorem matrixConjRingHom_inj {n : ℕ} {S : Type} [CommRing S] (X : GL (Fin n) S) : Function.Injective (matrixConjRingHom X) := by
  intro a b h
  have h2 : (X⁻¹).val * (X.val * a * (X⁻¹).val) * X.val = (X⁻¹).val * (X.val * b * (X⁻¹).val) * X.val :=
    congrArg (fun m => (X⁻¹).val * m * X.val) h
  simpa [mul_assoc] using h2

theorem pt_facts {k : Fld} [NumberField k] {w : TameTaylorWilesSystems.Pl k} {P : Ideal Zb} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {φ : G}
    {r : Rep 4 (Ol l)} {χ : Fin 4 → TameTaylorWilesSystems.Fv w → Ql l} {c : Fin 4 → Ql l} {α : Fin 4 → OE E}
    (hS : TameTaylorWilesSystems.PSg w P r ϖ χ c) (hφ : φ ∈ loc k P) (hrc : TameTaylorWilesSystems.rc w P φ = ϖ) (hc : ∀ i, ‖c i - α i‖ < 1) :
    ∃ c' : Fin 4 → Ol l, (∀ i, residue _ (c' i) = rs E (α i)) ∧
      (∀ m, ((r φ).val ^ m).trace = ∑ i, c' i ^ m) ∧
      ((r φ).val - c' 0 • 1) * ((r φ).val - c' 1 • 1) * ((r φ).val - c' 2 • 1) * ((r φ).val - c' 3 • 1) = 0 ∧
      ∀ g ∈ Ine P ⊓ Gal k, Valued.v (TameTaylorWilesSystems.rc w P g) = 1 → ∀ v0 v1 : Ol l, (v0 : Ql l) = χ 0 (TameTaylorWilesSystems.rc w P g) →
        (v1 : Ql l) = χ 1 (TameTaylorWilesSystems.rc w P g) → (r g).val * (r φ).val = (r φ).val * (r g).val ∧
        ((r g).val - v0 • 1) * ((r φ).val - c' 1 • 1) * ((r φ).val - c' 2 • 1) * ((r φ).val - c' 3 • 1) = 0 ∧
        ((r φ).val - c' 0 • 1) * ((r g).val - v1 • 1) * ((r φ).val - c' 2 • 1) * ((r φ).val - c' 3 • 1) = 0 := by
  obtain ⟨X, hI, hF⟩ := hS
  obtain ⟨ht, hd, hz⟩ := hF φ hφ hrc
  have hm : ∀ i, c i ∈ Ol l := fun i => UnitarySimilitudeShimura.Cl.mem_Ol.2 (by
    have e : c i = (c i - α i) + α i := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc i).le (nle _)))
  let c' : Fin 4 → Ol l := fun i => ⟨c i, hm i⟩
  let κ : Matrix (Fin 4) (Fin 4) (Ol l) →+* Matrix (Fin 4) (Fin 4) (Ql l) :=
    (matrixConjRingHom X).comp (Ol l).subtype.mapMatrix
  have κi : Function.Injective κ := (matrixConjRingHom_inj X).comp (Matrix.map_injective Subtype.val_injective)
  have κr : ∀ g, κ (r g).val = (cj X (gen r) g).val := fun g => rfl
  have κs : ∀ (a : Ol l) (m : Matrix (Fin 4) (Fin 4) (Ol l)), κ (m - a • 1) = κ m - (a : Ql l) • 1 := fun a m => by
    rw [map_sub]
    congr 1
    have : (Ol l).subtype.mapMatrix (a • (1 : Matrix (Fin 4) (Fin 4) (Ol l))) = (a : Ql l) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    show X.val * _ * (X⁻¹).val = _
    rw [this]
    simp
  set M' := (cj X (gen r) φ).val with hM'
  have ts : ∀ a : Ql l, (M' - a • (1 : Matrix (Fin 4) (Fin 4) (Ql l))).BlockTriangular id := tri_sub ht
  have ds : ∀ i, (M' - c i • (1 : Matrix (Fin 4) (Fin 4) (Ql l))) i i = 0 := fun i => by
    simp [Matrix.sub_apply, hd]
  refine ⟨c', fun i => TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.res_eq (hc i), fun m => Subtype.ext ?_, κi ?_, fun g hg hv v0 v1 e0 e1 => ?_⟩
  · have h1 : (κ ((r φ).val ^ m)).trace = ∑ i, c i ^ m := by
      rw [map_pow, κr, tr_pow ht]
      exact Finset.sum_congr rfl fun i _ => by rw [hd]
    have h2 : (κ ((r φ).val ^ m)).trace = (((r φ).val ^ m).trace : Ol l) := by
      show (X.val * (Ol l).subtype.mapMatrix ((r φ).val ^ m) * (X⁻¹).val).trace = _
      rw [Matrix.trace_mul_cycle, show (X⁻¹).val * X.val = 1 by simp, one_mul]
      simp [Matrix.trace]
    rw [← h2, h1]
    simp [c']
  · rw [map_mul, map_mul, map_mul, κs, κs, κs, κs, κr, map_zero]
    exact prod_four_triangular_eq_zero (ts _) (ts _) (ts _) (ts _) (ds _) (ds _) (ds _) (ds _)
  · have hN := hI g hg
    set N' := (cj X (gen r) g).val with hN'
    have tN : ∀ a : Ql l, (N' - a • (1 : Matrix (Fin 4) (Fin 4) (Ql l))).BlockTriangular id := fun a =>
      tri_sub (by rw [hN]; exact Matrix.blockTriangular_diagonal _) a
    refine ⟨κi ?_, κi ?_, κi ?_⟩
    · rw [map_mul, map_mul, κr, κr, ← hN', ← hM', hN]
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : χ a (TameTaylorWilesSystems.rc w P g) = χ b (TameTaylorWilesSystems.rc w P g)
      · rw [h, mul_comm]
      · rw [hz a b ⟨_, hv, h⟩]; simp
    · rw [map_mul, map_mul, map_mul, κs, κs, κs, κs, κr, κr, map_zero]
      refine prod_four_triangular_eq_zero (tN _) (ts _) (ts _) (ts _) ?_ (ds _) (ds _) (ds _)
      have d0 : N' 0 0 = χ 0 (TameTaylorWilesSystems.rc w P g) := by rw [hN]; simp
      simp only [Matrix.sub_apply, e0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact sub_eq_zero.2 d0
    · rw [map_mul, map_mul, map_mul, κs, κs, κs, κs, κr, κr, map_zero]
      refine prod_four_triangular_eq_zero (ts _) (tN _) (ts _) (ts _) (ds _) ?_ (ds _) (ds _)
      have d1 : N' 1 1 = χ 1 (TameTaylorWilesSystems.rc w P g) := by rw [hN]; simp
      simp only [Matrix.sub_apply, e1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact sub_eq_zero.2 d1

end MonoidAlgebraMatrixRelations
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section sym
variable {S : Type} [CommRing S]
def sym1 (c : Fin 4 → S) : S := c 0 + c 1 + c 2 + c 3
def sym2 (c : Fin 4 → S) : S := c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 1 * c 2 + c 1 * c 3 + c 2 * c 3
def sym3 (c : Fin 4 → S) : S := c 0 * c 1 * c 2 + c 0 * c 1 * c 3 + c 0 * c 2 * c 3 + c 1 * c 2 * c 3
def sym4 (c : Fin 4 → S) : S := c 0 * c 1 * c 2 * c 3

theorem sym_ev (c : Fin 4 → S) (a : S) :
    a ^ 4 - sym1 c * a ^ 3 + sym2 c * a ^ 2 - sym3 c * a + sym4 c = ∏ m, (a - c m) := by
  rw [Fin.prod_univ_four]; simp only [sym1, sym2, sym3, sym4]; ring

theorem quartic_derivative_ne_zero_of_injective {K : Type} [Field K] {c : Fin 4 → K} (h : Function.Injective c) (i : Fin 4) :
    4 * c i ^ 3 - 3 * sym1 c * c i ^ 2 + 2 * sym2 c * c i - sym3 c ≠ 0 := by
  have n : ∀ a b : Fin 4, a ≠ b → c a - c b ≠ 0 := fun a b e => sub_ne_zero.2 (h.ne e)
  fin_cases i
  · have : 4 * c 0 ^ 3 - 3 * sym1 c * c 0 ^ 2 + 2 * sym2 c * c 0 - sym3 c = (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) := by
      simp only [sym1, sym2, sym3]; ring
    show 4 * c 0 ^ 3 - 3 * sym1 c * c 0 ^ 2 + 2 * sym2 c * c 0 - sym3 c ≠ 0
    rw [this]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · have : 4 * c 1 ^ 3 - 3 * sym1 c * c 1 ^ 2 + 2 * sym2 c * c 1 - sym3 c = (c 1 - c 0) * (c 1 - c 2) * (c 1 - c 3) := by
      simp only [sym1, sym2, sym3]; ring
    show 4 * c 1 ^ 3 - 3 * sym1 c * c 1 ^ 2 + 2 * sym2 c * c 1 - sym3 c ≠ 0
    rw [this]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · have : 4 * c 2 ^ 3 - 3 * sym1 c * c 2 ^ 2 + 2 * sym2 c * c 2 - sym3 c = (c 2 - c 0) * (c 2 - c 1) * (c 2 - c 3) := by
      simp only [sym1, sym2, sym3]; ring
    show 4 * c 2 ^ 3 - 3 * sym1 c * c 2 ^ 2 + 2 * sym2 c * c 2 - sym3 c ≠ 0
    rw [this]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · have : 4 * c 3 ^ 3 - 3 * sym1 c * c 3 ^ 2 + 2 * sym2 c * c 3 - sym3 c = (c 3 - c 0) * (c 3 - c 1) * (c 3 - c 2) := by
      simp only [sym1, sym2, sym3]; ring
    show 4 * c 3 ^ 3 - 3 * sym1 c * c 3 ^ 2 + 2 * sym2 c * c 3 - sym3 c ≠ 0
    rw [this]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))

def new2 {A : Type} [CommRing A] (P : Fin 4 → A) (i2 : A) : A := (P 0 * P 0 - P 1) * i2
def newtonEsymmThree {A : Type} [CommRing A] (P : Fin 4 → A) (i2 i3 : A) : A :=
  (new2 P i2 * P 0 - P 0 * P 1 + P 2) * i3
def newtonEsymmFour {A : Type} [CommRing A] (P : Fin 4 → A) (i2 i3 : A) : A :=
  (newtonEsymmThree P i2 i3 * P 0 - new2 P i2 * P 1 + P 0 * P 2 - P 3) * (i2 * i2)

theorem newton {A : Type} [CommRing A] (ψ : A →+* S) (P : Fin 4 → A) (i2 i3 : A) (h2 : 2 * i2 = 1)
    (h3 : 3 * i3 = 1) (c : Fin 4 → S) (hP : ∀ n : Fin 4, ψ (P n) = ∑ m, c m ^ (n.val + 1)) :
    ψ (P 0) = sym1 c ∧ ψ (new2 P i2) = sym2 c ∧ ψ (newtonEsymmThree P i2 i3) = sym3 c ∧ ψ (newtonEsymmFour P i2 i3) = sym4 c := by
  have k2 : 2 * ψ i2 = 1 := by rw [← map_one ψ, ← h2, map_mul, map_ofNat]
  have k3 : 3 * ψ i3 = 1 := by rw [← map_one ψ, ← h3, map_mul, map_ofNat]
  have q0 : ψ (P 0) = c 0 + c 1 + c 2 + c 3 := by simpa [Fin.sum_univ_four] using hP 0
  have q1 : ψ (P 1) = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := by simpa [Fin.sum_univ_four] using hP 1
  have q2 : ψ (P 2) = c 0 ^ 3 + c 1 ^ 3 + c 2 ^ 3 + c 3 ^ 3 := by simpa [Fin.sum_univ_four] using hP 2
  have q3 : ψ (P 3) = c 0 ^ 4 + c 1 ^ 4 + c 2 ^ 4 + c 3 ^ 4 := by simpa [Fin.sum_univ_four] using hP 3
  have e2 : ψ (new2 P i2) = sym2 c := by
    simp only [new2, map_mul, map_sub, q0, q1, sym2]
    linear_combination (c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 1 * c 2 + c 1 * c 3 + c 2 * c 3) * k2
  have e3 : ψ (newtonEsymmThree P i2 i3) = sym3 c := by
    simp only [newtonEsymmThree, map_mul, map_sub, map_add, e2, q0, q1, q2, sym2, sym3]
    linear_combination (c 0 * c 1 * c 2 + c 0 * c 1 * c 3 + c 0 * c 2 * c 3 + c 1 * c 2 * c 3) * k3
  refine ⟨q0, e2, e3, ?_⟩
  simp only [newtonEsymmFour, map_mul, map_sub, map_add, e2, e3, q0, q1, q2, q3, sym2, sym3, sym4]
  linear_combination (c 0 * c 1 * c 2 * c 3) * (2 * ψ i2 + 1) * k2
end sym

theorem unit_nat (C : CompleteNoetherianLocalAlgebra E) {n : ℕ} (hn : ¬ l ∣ n) : IsUnit (n : C.R) := by
  have := AutomorphicRepresentationsGL.LB.char_kl (l := l)
  by_contra h
  have h1 : (n : C.R) ∈ maximalIdeal C.R := h
  rw [← ker_residueMap, RingHom.mem_ker, map_natCast] at h1
  exact hn ((CharP.cast_eq_zero_iff (kl l) l n).1 h1)

theorem poly_ev {J : Type} (a : Fin 4 → J → Ql l) (w : J → Fin 4 → Ol l) (h : ∀ n j, a n j = w j n)
    (R : MvPolynomial (Fin 4) (OE E)) (j : J) :
    ((evalPt E (w j) R : Ol l) : Ql l) = MvPolynomial.aeval a R j := by
  have : ((Ol l).subtype.comp (evalPt E (w j))) =
      (Pi.evalRingHom (fun _ : J => Ql l) j).comp (MvPolynomial.aeval a : _ →ₐ[OE E] _).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun o => ?_) (fun n => ?_)
    · simp [evalPt, coefficientRingInclusion]
      rfl
    · simp [evalPt, h]
  exact congrArg (fun f => f R) this

theorem hensel4 (fd : FiniteDimensional ℚ_[l] E) {J : Type} [Finite J] [Nonempty J] (hl : 4 < l)
    (c : J → Fin 4 → Ol l) (α : Fin 4 → OE E) (hα : Function.Injective fun i => rs E (α i))
    (hc : ∀ j i, residue _ (c j i) = rs E (α i)) (i : Fin 4) :
    ∃ R : MvPolynomial (Fin 4) (OE E), ∀ j, evalPt E (fun n : Fin 4 => ∑ m, c j m ^ (n.val + 1)) R = c j i := by
  let a : Fin 4 → J → Ql l := fun n j => ((∑ m, c j m ^ (n.val + 1) : Ol l) : Ql l)
  let B : Subalgebra (OE E) (J → Ql l) := Algebra.adjoin (OE E) (Set.range a)
  have hle : ∀ x : Ol l, ‖(x : Ql l)‖ ≤ 1 := fun x => UnitarySimilitudeShimura.Cl.mem_Ol.1 x.2
  have hfg : B.toSubmodule.FG := fg_adjoin_of_finite (Set.finite_range a) (by
    rintro _ ⟨n, rfl⟩
    exact TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.pi_int fun p => hle _)
  have : Module.Finite (OE E) B := .of_fg hfg
  have hres : ∀ b ∈ B, ∃ o : OE E, ∀ p, ‖b p - o‖ < 1 := fun b hb => TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.res_mem (by
    rintro _ ⟨n, rfl⟩
    refine ⟨∑ m, α m ^ (n.val + 1), fun p => TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.res_eq' ?_⟩
    simp [hc]) hb
  obtain ⟨C, jm, inj, hr, h1, hm⟩ := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.exists_completeNoetherianLocal_subring fd B hres
  obtain ⟨p₀⟩ := ‹Nonempty J›
  have hP : ∀ n, ∃ x : C.R, jm x = a n := fun n => by
    have : a n ∈ jm.range := hr ▸ Algebra.subset_adjoin ⟨n, rfl⟩
    exact this
  choose P hP using hP
  let co := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.coord jm h1
  have coP : ∀ p n, co p (P n) = ∑ m, c p m ^ (n.val + 1) := fun p n => Subtype.ext (by
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.coord_coe, hP])
  have sectionRestrict : ∀ p x, residue _ (co p x) = rr C x := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.coord_res jm h1 hm
  obtain ⟨i2, h2⟩ := (unit_nat C (n := 2) (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)).exists_right_inv
  obtain ⟨i3, h3⟩ := (unit_nat C (n := 3) (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)).exists_right_inv
  have h2' : 2 * i2 = 1 := by simpa using h2
  have h3' : 3 * i3 = 1 := by simpa using h3
  let ᾱ : Fin 4 → kl l := fun m => rs E (α m)
  have rrP : ∀ n : Fin 4, rr C (P n) = ∑ m, ᾱ m ^ (n.val + 1) := fun n => by
    rw [← sectionRestrict p₀, coP]
    simp [hc, ᾱ]
  obtain ⟨a1, a2, a3, a4⟩ := newton (rr C) P i2 i3 h2' h3' ᾱ rrP
  let f : C.R[X] := X ^ 4 - Polynomial.C (P 0) * X ^ 3 + Polynomial.C (new2 P i2) * X ^ 2
    - Polynomial.C (newtonEsymmThree P i2 i3) * X + Polynomial.C (newtonEsymmFour P i2 i3)
  have fm : f.Monic := by
    simp only [f]
    monicity!
  have fe : ∀ x, f.eval x = x ^ 4 - P 0 * x ^ 3 + new2 P i2 * x ^ 2 - newtonEsymmThree P i2 i3 * x + newtonEsymmFour P i2 i3 := fun x => by
    simp [f]
  have fd' : ∀ x, f.derivative.eval x = 4 * x ^ 3 - 3 * P 0 * x ^ 2 + 2 * new2 P i2 * x - newtonEsymmThree P i2 i3 := fun x => by
    simp [f]
    ring
  have r0 : rr C (algebraMap _ _ (α i)) = ᾱ i := residueMap_algebraMap₃ C _
  have m1 : f.eval (algebraMap _ _ (α i)) ∈ maximalIdeal C.R := by
    rw [← ker_residueMap, RingHom.mem_ker, fe]
    simp only [map_add, map_sub, map_mul, map_pow, a1, a2, a3, a4, r0]
    rw [sym_ev, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]
  have m2 : IsUnit (f.derivative.eval (algebraMap _ _ (α i))) := by
    by_contra h
    have h1 : f.derivative.eval (algebraMap _ _ (α i)) ∈ maximalIdeal C.R := h
    rw [← ker_residueMap, RingHom.mem_ker, fd'] at h1
    simp only [map_add, map_sub, map_mul, map_pow, a1, a2, a3, r0, map_ofNat] at h1
    exact quartic_derivative_ne_zero_of_injective hα i h1
  have := C.complete
  obtain ⟨y, hy, hy'⟩ := HenselianRing.is_henselian (I := maximalIdeal C.R) f fm _
    m1 (m2.map (Ideal.Quotient.mk _))
  have ry : rr C y = ᾱ i := by
    have : rr C (y - algebraMap _ _ (α i)) = 0 := by
      rw [← RingHom.mem_ker, ker_residueMap]; exact hy'
    rw [map_sub, sub_eq_zero, r0] at this
    exact this
  have ycoord : ∀ p, co p y = c p i := fun p => by
    obtain ⟨b1, b2, b3, b4⟩ := newton (co p) P i2 i3 h2' h3' (c p) (coP p)
    have e0 : co p (f.eval y) = 0 := by rw [show f.eval y = 0 from hy, map_zero]
    rw [fe] at e0
    simp only [map_add, map_sub, map_mul, map_pow, b1, b2, b3, b4] at e0
    rw [sym_ev, Finset.prod_eq_zero_iff] at e0
    obtain ⟨m, -, hm'⟩ := e0
    have e1 := sub_eq_zero.1 hm'
    have : m = i := hα (by
      show ᾱ m = ᾱ i
      rw [← ry, ← sectionRestrict p, e1, hc])
    rw [e1, this]
  have mem : (fun p => ((c p i : Ol l) : Ql l)) ∈ B := by
    rw [← hr]
    exact ⟨y, funext fun p => by rw [← ycoord p]; rfl⟩
  rw [show B = Algebra.adjoin (OE E) (Set.range a) from rfl, Algebra.adjoin_range_eq_range_aeval] at mem
  obtain ⟨R, hR⟩ := mem
  refine ⟨R, fun j => Subtype.ext ?_⟩
  rw [poly_ev a (fun j n => ∑ m, c j m ^ (n.val + 1)) (fun _ _ => rfl)]
  exact congrFun hR j

end MonoidAlgebraMatrixRelations
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations

theorem frob_inv {k : Fld} [NumberField k] {w : TameTaylorWilesSystems.Pl k} {P : Ideal Zb} {φ : G} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ}
    (h : TameTaylorWilesSystems.Ov w P) (hu : TameTaylorWilesSystems.Unif ϖ) (hrc : TameTaylorWilesSystems.rc w P φ = ϖ) : IsFrob k P φ⁻¹ := by
  have hW : φ ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h).W := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne h (by rw [hrc]; exact ϖ.ne_zero)
  have hv := TameTaylorWilesSystems.ParahoricReciprocityLemmas.val_rc h hW
  rw [TameTaylorWilesSystems.Unif] at hu
  rw [hrc, hu] at hv
  have h0 := (WithZero.exp_injective hv).symm
  refine ((WeilDeligneTheory.weil.ker (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt h) _ (inv_mem hW)).2).1 ?_
  rw [TameTaylorWilesSystems.ParahoricReciprocityLemmas.deg_inv h hW, h0]
  rfl

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem triv_open {k : Fld} {T : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 T.R} (hfin : Finite T.R)
    (hc : Cont (Gal k) (maximalIdeal T.R) ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ u ∈ Gal k, u ∈ Gal N → ρ u = 1 := by
  have : IsArtinianRing T.R := inferInstance
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
  obtain ⟨U, hU, h⟩ := hc n
  obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  refine ⟨K, fd, fun u h1 h2 => Units.ext ?_⟩
  ext i j
  have h0 := h u (hK h2) h1 i j
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, Matrix.sub_apply] at h0
  exact sub_eq_zero.1 h0

theorem rels {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {Y J : Type} {y : Y → T.R} {r : J → Rep 4 (Ol l)}
    {vl : J → Y → Ol l} {ρ : Rep 2 T.R} (fd : FiniteDimensional ℚ_[l] E) (hr : ∀ j, IsHom H (r j))
    (hρ : IsHom H ρ) (hq : Quo H T y r vl ρ) {φ : G} (hφ : φ ∈ H) (d : Fin 4 → MvPolynomial Y (OE E))
    (c : J → Fin 4 → Ol l) (hc : ∀ j i, evalPt E (vl j) (d i) = c j i) :
    ((∀ j, ((r j φ).val - c j 0 • 1) * ((r j φ).val - c j 1 • 1) * ((r j φ).val - c j 2 • 1) *
        ((r j φ).val - c j 3 • 1) = 0) →
      ((ρ φ).val - mvPolynomialEvalCNL T y (d 0) • 1) * ((ρ φ).val - mvPolynomialEvalCNL T y (d 1) • 1) *
        ((ρ φ).val - mvPolynomialEvalCNL T y (d 2) • 1) * ((ρ φ).val - mvPolynomialEvalCNL T y (d 3) • 1) = 0) ∧
    ∀ g ∈ H, ∀ Q0 Q1 : MvPolynomial Y (OE E),
      (∀ j, (r j g).val * (r j φ).val = (r j φ).val * (r j g).val ∧
        ((r j g).val - evalPt E (vl j) Q0 • 1) * ((r j φ).val - c j 1 • 1) * ((r j φ).val - c j 2 • 1) *
          ((r j φ).val - c j 3 • 1) = 0 ∧
        ((r j φ).val - c j 0 • 1) * ((r j g).val - evalPt E (vl j) Q1 • 1) * ((r j φ).val - c j 2 • 1) *
          ((r j φ).val - c j 3 • 1) = 0) →
      (ρ g).val * (ρ φ).val = (ρ φ).val * (ρ g).val ∧
        ((ρ g).val - mvPolynomialEvalCNL T y Q0 • 1) * ((ρ φ).val - mvPolynomialEvalCNL T y (d 1) • 1) *
          ((ρ φ).val - mvPolynomialEvalCNL T y (d 2) • 1) * ((ρ φ).val - mvPolynomialEvalCNL T y (d 3) • 1) = 0 ∧
        ((ρ φ).val - mvPolynomialEvalCNL T y (d 0) • 1) * ((ρ g).val - mvPolynomialEvalCNL T y Q1 • 1) *
          ((ρ φ).val - mvPolynomialEvalCNL T y (d 2) • 1) * ((ρ φ).val - mvPolynomialEvalCNL T y (d 3) • 1) = 0 := by
  let L := fun j => liftM (evalPt E (vl j)) (r j) (hr j)
  let LT := liftM (mvPolynomialEvalCNL T y) ρ hρ
  let of : H → MonoidAlgebra (MvPolynomial Y (OE E)) H := fun g => MonoidAlgebra.single g 1
  let sc : MvPolynomial Y (OE E) → MonoidAlgebra (MvPolynomial Y (OE E)) H := fun Q => MonoidAlgebra.single 1 Q
  have Lo : ∀ j (g : H), L j (of g) = (r j g).val := fun j g => liftM_of _ _ _ g
  have To : ∀ g : H, LT (of g) = (ρ g).val := fun g => liftM_of _ _ _ g
  have Ls : ∀ j Q, L j (sc Q) = evalPt E (vl j) Q • 1 := fun j Q => liftM_sc _ _ _ Q
  have Ts : ∀ Q, LT (sc Q) = mvPolynomialEvalCNL T y Q • 1 := fun Q => liftM_sc _ _ _ Q
  have tr4 : ∀ a0 a1 a2 a3 : MonoidAlgebra (MvPolynomial Y (OE E)) H,
      (∀ j, L j a0 * L j a1 * L j a2 * L j a3 = 0) → LT a0 * LT a1 * LT a2 * LT a3 = 0 := fun a0 a1 a2 a3 h => by
    have := liftM_eq_zero_of_forall_point fd hr hρ hq (a0 * a1 * a2 * a3) (fun j => by
      have := h j
      simpa only [L, map_mul] using this)
    simpa only [LT, map_mul] using this
  let f := of ⟨φ, hφ⟩
  have Lf : ∀ j, L j f = (r j φ).val := fun j => Lo j _
  have Tf : LT f = (ρ φ).val := To _
  refine ⟨fun h => ?_, fun g hg Q0 Q1 h => ⟨?_, ?_, ?_⟩⟩
  · have := tr4 (f - sc (d 0)) (f - sc (d 1)) (f - sc (d 2)) (f - sc (d 3)) (fun j => by
      simp only [map_sub, Lf, Ls, hc]; exact h j)
    simpa only [map_sub, Tf, Ts] using this
  · have := liftM_eq_zero_of_forall_point fd hr hρ hq (of ⟨g, hg⟩ * f - f * of ⟨g, hg⟩) (fun j => by
      have e : L j (of ⟨g, hg⟩ * f - f * of ⟨g, hg⟩) = 0 := by
        rw [map_sub, map_mul, map_mul, Lf, Lo, sub_eq_zero]; exact (h j).1
      exact e)
    have e : LT (of ⟨g, hg⟩ * f - f * of ⟨g, hg⟩) = 0 := this
    rw [map_sub, map_mul, map_mul, Tf, To, sub_eq_zero] at e
    exact e
  · have := tr4 (of ⟨g, hg⟩ - sc Q0) (f - sc (d 1)) (f - sc (d 2)) (f - sc (d 3)) (fun j => by
      simp only [map_sub, Lf, Ls, Lo, hc]; exact (h j).2.1)
    simpa only [map_sub, Tf, Ts, To] using this
  · have := tr4 (f - sc (d 0)) (of ⟨g, hg⟩ - sc Q1) (f - sc (d 2)) (f - sc (d 3)) (fun j => by
      simp only [map_sub, Lf, Ls, Lo, hc]; exact (h j).2.2)
    simpa only [map_sub, Tf, Ts, To] using this

end MonoidAlgebraMatrixRelations

open MonoidAlgebraMatrixRelations in
theorem tWof_of_quoOf (hq : QuoOf) : InertiaCharacterCoordinates := by
  intro l _ E k _ T X J x t r val ρ₁ ρ₂ w P φ ϖ α D hstd hfam hblk hcont hov hlP hunif hφ hrc hinj hpt htr hdet
  obtain ⟨hk, fd, hfin, hl⟩ := id hstd
  let y : X ⊕ Gal k → T.R := Sum.elim x fun g : Gal k => t g
  let vl : J → X ⊕ Gal k → Ol l := fun j => Sum.elim (val j) fun g : Gal k => (r j g).val.trace
  have hf' : Fam (Gal k) T 4 y t r vl := fam_ext hfam
  have hquo : Quo (Gal k) T y r vl ρ₁ := (hq l E k T 4 _ J y t r vl ρ₁ ρ₂ hstd hf' hblk).1
  have hrep : ∀ j, IsHom (Gal k) (r j) := fun j => (hfam.rep j).1
  have hρ := hblk.h₁
  have hRc := TameTaylorWilesSystems.ParahoricReciprocityLemmas.rc' k w P hov
  have hpt' : ∀ j, ∃ c' : Fin 4 → Ol l, (∀ i, residue _ (c' i) = rs E (α i)) ∧
      (∀ m, ((r j φ).val ^ m).trace = ∑ i, c' i ^ m) ∧
      ((r j φ).val - c' 0 • 1) * ((r j φ).val - c' 1 • 1) * ((r j φ).val - c' 2 • 1) * ((r j φ).val - c' 3 • 1) = 0 ∧
      ∀ g ∈ Ine P ⊓ Gal k, (r j g).val * (r j φ).val = (r j φ).val * (r j g).val ∧
        ((r j g).val - val j (D 0 g) • 1) * ((r j φ).val - c' 1 • 1) * ((r j φ).val - c' 2 • 1) *
          ((r j φ).val - c' 3 • 1) = 0 ∧
        ((r j φ).val - c' 0 • 1) * ((r j g).val - val j (D 1 g) • 1) * ((r j φ).val - c' 2 • 1) *
          ((r j φ).val - c' 3 • 1) = 0 := fun j => by
    obtain ⟨χ, c, hS, hc, hχ⟩ := hpt j
    obtain ⟨c', a1, a2, a3, a4⟩ := pt_facts hS hφ hrc hc
    exact ⟨c', a1, a2, a3, fun g hg => a4 g hg (hRc.1 g hg) _ _ (hχ g hg).1.symm (hχ g hg).2.symm⟩
  choose c hres htrc hCH hI using hpt'
  have := hfam.fin
  have hJ : Nonempty J := by
    by_contra h
    have e := liftM_eq_zero_of_forall_point fd hrep hρ hquo 1 (fun j => (h ⟨j⟩).elim)
    rw [map_one] at e
    exact one_ne_zero e
  have hφG : φ ∈ Gal k := hφ.2
  let emb : Fin 4 → X ⊕ Gal k := fun n => Sum.inr ⟨φ ^ (n.val + 1), pow_mem hφG _⟩
  choose R hR using fun i => hensel4 fd hl c α hinj hres i
  let d : Fin 4 → MvPolynomial (X ⊕ Gal k) (OE E) := fun i => MvPolynomial.rename emb (R i)
  have hd : ∀ j i, evalPt E (vl j) (d i) = c j i := fun j i => by
    rw [← hR i j]
    show MvPolynomial.eval₂ _ _ (MvPolynomial.rename emb (R i)) = MvPolynomial.eval₂ _ _ (R i)
    rw [MvPolynomial.eval₂_rename]
    congr 1
    funext n
    show (r j (φ ^ (n.val + 1))).val.trace = _
    rw [(hrep j).pow hφG, Units.val_pow_eq_pow_val, htrc]
  have rrQ : ∀ j Q, rr T (mvPolynomialEvalCNL T y Q) = residue _ (evalPt E (vl j) Q) := fun j Q => by
    have : (rr T).comp (mvPolynomialEvalCNL T y) = (residue (Ol l)).comp (evalPt E (vl j)) := by
      refine MvPolynomial.ringHom_ext (fun o => ?_) (fun a => ?_)
      · simp only [mvPolynomialEvalCNL, evalPt, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, residueMap_algebraMap₃]
        rfl
      · simp only [mvPolynomialEvalCNL, evalPt, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        obtain ⟨o, h1, h2⟩ := hf'.mx j a
        rw [(residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
    exact congrArg (fun f => f Q) this
  have hb : ∀ i, rr T (mvPolynomialEvalCNL T y (d i)) = rs E (α i) := fun i => by
    obtain ⟨j⟩ := hJ
    rw [rrQ j, hd, hres]
  obtain ⟨h1, h2⟩ := rels fd hrep hρ hquo hφG d c hd
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := finish_T T (ρ₁ φ).val (fun i => mvPolynomialEvalCNL T y (d i)) α hinj hb htr hdet (h1 hCH)
  have eX : ∀ j a, evalPt E (vl j) (MvPolynomial.X a) = vl j a := fun j a => MvPolynomial.eval₂_X _ _ _
  have tX : ∀ a, mvPolynomialEvalCNL T y (MvPolynomial.X a) = y a := fun a => MvPolynomial.eval₂_X _ _ _
  have hG := fun g (hg : g ∈ Ine P ⊓ Gal k) => h2 g hg.2 (MvPolynomial.X (Sum.inl (D 0 g))) (MvPolynomial.X (Sum.inl (D 1 g)))
    (fun j => by rw [eX, eX]; exact hI j g hg)
  refine ⟨e, e1, e2, fun g hg => e3 _ ?_, fun g hg => ?_, e5⟩
  · obtain ⟨N, fN, hN⟩ := triv_open hfin hcont
    obtain ⟨m, σ, u, hσ, hu, hu', rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hk hov.1 (frob_inv hov hunif hrc) N fN g hg
    have hs := (hG σ hσ).1
    have p1 : φ⁻¹ ∈ Gal k := inv_mem hφG
    rw [hρ _ (mul_mem hσ.2 (pow_mem p1 m)) _ hu.2, hρ _ hσ.2 _ (pow_mem p1 m), hρ.pow p1,
      hN u hu.2 hu', mul_one, AutomorphyLiftingStatement.IsHom.inv hρ hφG]
    have c1 : Commute (ρ₁ σ) (ρ₁ φ) := Units.ext hs
    have c2 : Commute ((ρ₁ φ)⁻¹ ^ m) (ρ₁ φ) := ((Commute.refl _).inv_left).pow_left m
    exact congrArg Units.val (c1.mul_left c2).eq
  · obtain ⟨a, b, c'⟩ := hG g hg
    have := e4 _ _ _ a b c'
    rw [tX, tX] at this
    exact this

end LocalGlobalTorsion.T

end
end

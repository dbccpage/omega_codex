import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
open Polynomial Filter
variable {T U k k' : Type} [CommRing T] [CommRing U] [Field k] [Field k'] {d : ℕ} {𝔭 𝔯 : Ideal U} {x : U →+* k} {z t : k}

def Van (x : U →+* k) (𝔭 : Ideal U) (z : k) : Prop := ∃ u ∉ 𝔭, ∃ a ∈ 𝔭, x u * z = x a
def IsUnitAtPrime (x : U →+* k) (𝔭 : Ideal U) (z : k) : Prop := ∃ u ∉ 𝔭, ∃ a ∉ 𝔭, x u * z = x a
def Whole (y : T →+* k) (z : k) : Prop := y.IsIntegralElem z ∧ ∃ a b, y b ≠ 0 ∧ y b * z = y a

theorem Van.map {f : T →+* U} : Van (x.comp f) (𝔭.comap f) z → Van x 𝔭 z := fun ⟨u, i, a, j, e⟩ => ⟨f u, i, f a, j, e⟩

theorem IsUnitAtPrime.not_van (h : IsUnitAtPrime x 𝔭 z) (q : 𝔯.IsPrime) (ke : RingHom.ker x ≤ 𝔯) (l : 𝔯 ≤ 𝔭) : ¬ Van x 𝔯 z := fun ⟨v, i, b, j, e⟩ => by
  obtain ⟨u, -, a, n, f⟩ := h
  have : v * a - u * b ∈ 𝔯 := ke (by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← e, ← f]; ring)
  exact q.mul_notMem i (mt (@l a) n) (by simpa using add_mem this (𝔯.mul_mem_left u j))

theorem Whole.defAt {f : T →+* U} (h : Whole (x.comp f) z) (r : RegAt (RingHom.ker x) 𝔭) : ∃ u ∉ 𝔭, ∃ a, x u * z = x a := by
  obtain ⟨i, a, b, n, e⟩ := h
  obtain ⟨c, u, m, E⟩ := RankInduction₂.ThetaCoefficients.exists_denom (RingHom.ker_isPrime x) r f _ (fun _ => id) i e n
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul] at E
  simp only [RingHom.comp_apply] at e n
  exact ⟨u, m, c, mul_left_cancel₀ n (by linear_combination x u * e - E)⟩

theorem Whole.un {f : T →+* U} (h : Whole (x.comp f) z) (r : RegAt (RingHom.ker x) 𝔭) (n : ¬ Van x 𝔭 z) : IsUnitAtPrime x 𝔭 z :=
  let ⟨u, m, a, e⟩ := h.defAt r; ⟨u, m, a, fun i => n ⟨u, m, a, i, e⟩, e⟩

theorem exists_num (q : 𝔭.IsPrime) (χ : k[X]) (h : ∀ i, ∃ u ∉ 𝔭, ∃ a, x u * χ.coeff i = x a) : ∃ u ∉ 𝔭, ∃ Q : U[X], Q.map x = C (x u) * χ := by
  rw [χ.as_sum_support]
  refine Finset.sum_induction _ (fun χ => ∃ u ∉ 𝔭, ∃ Q : U[X], Q.map x = C (x u) * χ) ?_ ⟨1, q.one_notMem, 0, by simp⟩ fun i _ => ?_
  · rintro _ _ ⟨u, m, Q, e⟩ ⟨u', m', Q', e'⟩
    exact ⟨_, q.mul_notMem m m', C u' * Q + C u * Q', by simp [e, e']; ring⟩
  · obtain ⟨u, m, a, e⟩ := h i
    exact ⟨u, m, monomial i a, by simp [e]⟩

variable [Algebra U k]

theorem charpoly_integral {M : Matrix (Fin d) (Fin d) k} (h : IsIntegral U M) (i) : IsIntegral U (M.charpoly.coeff i) := by
  obtain ⟨Q, mo, z⟩ := h
  have (q : k[X]) : M.charmatrix ∣ Matrix.scalar _ q - (C : k →+* k[X]).mapMatrix (aeval M q) := by
    refine q.induction_on' (fun p q a b => by simpa only [_root_.map_add, add_sub_add_comm] using a.add b) fun i a => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comm]
    simp only [_root_.map_mul, _root_.map_pow, aeval_X, aeval_C]
    rw [show (C : k →+* k[X]).mapMatrix (algebraMap k (Matrix (Fin d) (Fin d) k) a) = Matrix.scalar _ (C a) from Matrix.diagonal_map C_0, ← sub_mul]
    exact ((Matrix.scalar_commute X (.all _) _).sub_dvd_pow_sub_pow i).mul_right _
  have := map_dvd Matrix.detMonoidHom (this (Q.map (algebraMap U k)))
  rw [aeval_map_algebraMap, aeval_def, z] at this
  exact isIntegral_coeff_of_dvd (Q ^ d) _ (mo.pow d) M.charpoly_monic (by simpa [Matrix.charpoly] using this) i

variable (q : 𝔭.IsPrime) (ke : RingHom.ker (algebraMap U k) ≤ 𝔭) (ch : ∀ s : ℕ, (s : U) ∈ 𝔭 → s = 0)
include q ke ch

theorem van_eval {Q : k[X]} (h : ∃ᶠ s : ℕ in atTop, Van (algebraMap U k) 𝔭 (Q.eval (s : k))) (a) : Van (algebraMap U k) 𝔭 (Q.eval (algebraMap U k a)) := by
  have : CharZero k := charZero_of_inj_zero fun s z => ch s (ke (by simpa))
  let N : Submodule ℚ k :=
    { carrier := Van (algebraMap U k) 𝔭
      zero_mem' := ⟨1, q.one_notMem, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨u, i, a, j, e⟩ ⟨u', i', a', j', e'⟩ => ⟨_, q.mul_notMem i i', _, add_mem (𝔭.mul_mem_left u' j) (𝔭.mul_mem_left u j'), by
        simp only [map_add, map_mul, ← e, ← e']; ring⟩
      smul_mem' := fun c z ⟨u, i, a, j, e⟩ => ⟨_, q.mul_notMem (mt (ch _) c.den_nz) i, _, 𝔭.mul_mem_left c.num j, by
        simp only [map_mul, ← e, map_natCast, map_intCast, Rat.smul_def, Rat.cast_def]; field_simp⟩ }
  have co (i) : Q.coeff i ∈ N := by_contra fun n => by
    obtain ⟨μ, ne, z⟩ := N.exists_le_ker_of_notMem n
    have : ∑ j ∈ Q.support, monomial j (μ (Q.coeff j)) = 0 := eq_zero_of_infinite_isRoot _ <|
      ((Nat.frequently_atTop_iff_infinite.1 h).image Nat.cast_injective.injOn).mono <| Set.image_subset_iff.2 fun s m => by
        refine Eq.trans ?_ (z m : μ _ = 0)
        rw [eval_finsetSum, eval_eq_sum, sum_def, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_monomial, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul]
    replace this := congrArg (coeff · i) this
    by_cases e : Q.coeff i = 0
    · exact n (e ▸ N.zero_mem)
    · exact ne (by simpa [coeff_monomial, e] using this)
  rw [eval_eq_sum]
  exact N.sum_mem fun i _ => let ⟨u, m, b, j, e⟩ := co i; ⟨u, m, b * a ^ i, 𝔭.mul_mem_right _ j, by simp only [map_mul, map_pow, ← e, mul_assoc]⟩

theorem van_line {M M' : Matrix (Fin d) (Fin d) k} (h : ∃ᶠ s : ℕ in atTop, Van (algebraMap U k) 𝔭 (M + s • M').det) (a : U) :
    Van (algebraMap U k) 𝔭 (M + a • M').det := by
  have e (s : k) : (M.map C + (X : k[X]) • M'.map C).det.eval s = (M + s • M').det := by
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext; simp [-X_mul_C]
  simpa only [e, algebraMap_smul] using van_eval q ke ch (Q := (M.map C + (X : k[X]) • M'.map C).det) (by simpa only [e, Nat.cast_smul_eq_nsmul] using h) a

theorem van_span (G : AddSubgroup (Matrix (Fin d) (Fin d) k)) (h : ∀ M ∈ G, Van (algebraMap U k) 𝔭 M.det) {M} (m : M ∈ Submodule.span U (G : Set (Matrix (Fin d) (Fin d) k))) :
    Van (algebraMap U k) 𝔭 M.det := by
  suffices ∀ M₀, (∀ g ∈ G, Van (algebraMap U k) 𝔭 (M₀ + g).det) → ∀ g ∈ G, Van (algebraMap U k) 𝔭 (M₀ + M + g).det by
    simpa using this 0 (by simpa) 0 G.zero_mem
  induction m using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ i j => exact fun M₀ h => add_assoc M₀ x y ▸ j _ (i _ h)
  | smul_mem a x m =>
    intro M₀ h g i
    rw [add_right_comm]
    exact van_line q ke ch (.of_forall fun s => add_assoc M₀ _ _ ▸ h _ (add_mem i (G.nsmul_mem m s))) a

end ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator

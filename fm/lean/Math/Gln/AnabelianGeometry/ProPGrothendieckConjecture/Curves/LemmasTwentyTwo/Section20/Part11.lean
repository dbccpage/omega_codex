import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem v3_holds : V3 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc xL dx oy u uL ur
  have sm := oy.1.1
  have p1 := a5_p vc
  have ml : ∀ {a b}, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun h k => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h k
  have lg : ∀ a ∈ fx (Qb p) T.af ⊤, v (D a / a) ≤ 1 := fun a m => by rw [map_div₀]; exact div_le_one_of_le₀ (by simpa [dx] using (sm.2.2.2.2 a m).2) (v.nonneg _)
  have qu : ∀ {y y' : T.KK}, y ≠ 0 → y' ≠ 0 → p * D (y / y') / (y / y') = p * D y / y - p * D y' / y' := fun a b => by rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have rg : ∀ y ≠ 0, y ^ p ∈ fx (Qb p) T.af ⊤ → ReducesToRegularForm v D (fx _ T.af ⊤) (D (y ^ p) / y ^ p) := fun y y0 m => ⟨div_mem (sm.2.2.2.2 _ m).1 m, fun W s a b => by
    obtain ⟨g, gL, G, mG, η, e, G1, o⟩ := kummerNormalForm_holds p _ v D _ Y.odd na vc x ζ sm z _ m (pow_ne_zero _ y0)
    have g0 : g ≠ 0 := ne_zero_pow hp.out.ne_zero (left_ne_zero_of_mul (e ▸ pow_ne_zero _ y0))
    replace e : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
    have k : ∀ c, v c < 1 → c / D s ∈ W := fun c l => a.2.1 _ (by rwa [map_div₀, (val_eq_one_and_val_deriv_eq_one_of_Un Y.odd na vc sm dx a b).2, div_one])
    rw [logDeriv_pow_prime_eq y0, eq_add_of_sub_eq (qu y0 g0).symm, add_div, ← logDeriv_pow_prime_eq (div_ne_zero y0 g0), show D ((y / g) ^ p) = algebraMap _ _ (η ^ p) * D G by simp [e, Algebra.smul_def], mul_div_assoc, mul_div_assoc (p : T.KK)]
    refine add_mem (o.elim (fun o => ?_) fun o => ?_) (k _ (ml p1 (lg g gL)))
    · have l : v (algebraMap _ _ (η ^ p)) < 1 := by rw [vc, norm_pow, o]; exact pow_lt_one₀ (norm_nonneg _) (g2_nz z).1 hp.out.ne_zero
      exact k _ (ml l (by rw [map_div₀, abv_eq_one_of_abv_sub_one_lt_one na (u := _ ^ p) (by rw [e, add_sub_cancel_left, Algebra.smul_def]; exact ml l G1), div_one]; exact (sm.2.2.2.2 G mG).2.trans (by simpa [dx] using G1)))
    rw [mul_div_assoc]
    exact mul_mem (a.2.2.1 _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) o.2.1)) (((y_A1 p Y T v D x auxiliaryFullCondition na vc xL dx ⊤ oy.1 ζ η G _ z mG G1 e).1 o.1 o.2.1 o.2.2).2 W s a b)⟩
  obtain ⟨y, yL, iv⟩ := ((y_A5 p Y T v D x auxiliaryFullCondition na vc xL dx oy).2 ⊤ fun _ _ => trivial).2.1
  have y0 : ∀ i, y i ≠ 0 := fun i o => by simpa [Pi.single_apply, o, not_le.2 one_pos] using iv (Pi.single i 1) i
  have := mt (logarithmicFormsLemma_holds p _ v D _ Y.odd na vc x _ (Fin.cons u fun i => y i ^ p) sm dx (Fin.cases uL yL)) ((y_D1 p Y T v D x auxiliaryFullCondition na vc xL dx ⊤ oy.1 _ rfl).1 _ (Fin.cases ur fun i => rg _ (y0 i) (yL i)))
  push Not at this
  obtain ⟨c, l, i, n⟩ := this
  simp only [Fin.sum_univ_succ (n := _ + 1), Fin.cons_zero, Fin.cons_succ, logDeriv_pow_prime_eq (y0 _)] at l
  have zi : ∀ a : ℤ, v a ≤ 1 := fun a => (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one na)
  obtain ⟨a, b, q⟩ := (Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd.2 fun o : (p : ℤ) ∣ c 0 => n (Fin.cases o (fun j => by
    obtain ⟨d, e⟩ := o
    have k := CurveTowers.T.K.absoluteValue_sub_lt_of_lt₂ na l (ml (ml p1 (zi d)) (lg u uL))
    rw [e, Int.cast_mul, Int.cast_natCast, add_sub_cancel_left] at k
    have := iv (fun j => (c j.succ : Qb p)) j
    simp only [Algebra.smul_def, map_intCast] at this
    replace this := this.trans_lt k
    rwa [← map_intCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_intCast_lt_one_iff] at this) i)
  obtain ⟨w, -, wL, e⟩ := zsmul_mem (sum_mem (S := AddSubgroup.ofSub {ξ | ∃ y ≠ 0, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ p * D y / y = ξ} ⟨0, 1, one_ne_zero, by simp [one_mem], by simp⟩ (by
    rintro _ ⟨y, a, b, rfl⟩ _ ⟨y', a', b', rfl⟩
    exact ⟨_, div_ne_zero a a', div_pow y y' p ▸ div_mem b b', (qu a a').trans (sub_eq_add_neg _ _)⟩)) (t := .univ) (f := fun j => c j.succ • (p * D (y j) / y j)) fun j _ => zsmul_mem (by exact ⟨_, y0 j, yL j, rfl⟩) _) (-b)
  refine ⟨w, wL, ?_⟩
  replace q := congrArg (Int.cast : _ → T.KK) q
  convert CurveTowers.T.K.absoluteValue_sub_lt_of_lt₂ na (ml l (zi (-b))) (ml (ml p1 (zi a)) (lg u uL)) using 2
  simp only [e, zsmul_eq_mul]
  push_cast at q ⊢
  linear_combination D u / u * q
end ProPGrothendieck.CurveTowers.V

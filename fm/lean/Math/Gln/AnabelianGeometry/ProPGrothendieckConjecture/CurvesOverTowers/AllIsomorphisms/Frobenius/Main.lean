import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Frobenius.ResidueAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.ReducedCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem eq_zero_of_coprime_nsmul_eq_zero {M : Type} [AddCommGroup M] {P Q : ℕ} (h : P.Coprime Q) {z : M} (a : P • z = 0) (b : Q • z = 0) : z = 0 := by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h
  rw [← one_zsmul z, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, a, b, smul_zero, smul_zero, add_zero]
theorem frobeniusOnFaithfulPart_holds : FrobeniusOnFaithfulPart := by
  intro p hp X p2 A U q n χ o k v hq nd hχ le hU om o1 vx c₀ ek
  have pp := hp.out
  have n0 : n ≠ 0 := fun e => nd (by simp [e])
  have N1 : 1 < n * p := pp.one_lt.trans_le (Nat.le_mul_of_pos_left p n0.bot_lt)
  have qp : q ≠ p := fun e => nd (e ▸ dvd_mul_left _ _)
  obtain ⟨ρ, hρ⟩ := s5_rho (q := q) hχ le hU
  have ae : ∀ x : s5D U q, aeval (ρ ⟨o, om⟩) (cyclotomic (n * p) ℤ) x = 0 ↔ aeval (cj RatModInt₂ o) (cyclotomic (n * p) ℤ) x.1 = 0 := fun x =>
    Subtype.ext_iff.trans (iff_of_eq (congrArg (· = 0) (s5_int (s5D U q).subtype.toAddMonoidHom (hρ ⟨o, om⟩) _ x)))
  have cnt := ncard_torsion_ker_cyclotomic_eq_pow_totient (ρ ⟨o, om⟩) hq nd N1 (ncard_torsion_fixed_pow_eq_pow hχ le hU (levelsRanksParameters_holds p X p2 A).1 ek hq nd (o := ⟨o, om⟩) o1 hρ)
  refine ⟨?_, fun g j nm ch fr hu => ?_⟩
  · rw [← cnt, s5_im]
    exact congrArg _ (Set.ext fun h => ⟨fun a => ⟨a.1.1, Subtype.ext a.2, (ae ⟨h, a.1.1⟩).2 a.1.2⟩, fun ⟨a, b, c⟩ => ⟨⟨a, (ae ⟨h, a⟩).1 c⟩, congrArg Subtype.val b⟩⟩)
  obtain ⟨r, rd⟩ := (wildInertiaAndTameGroup_holds p p2 1).2.2.1
  obtain ⟨ξ, xi⟩ := mu_xi (Qb p)
  have s4 := fun i (x : s5D U q) => sheetPlaces_property_holds p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ i x.1 rd xi x.2
  obtain ⟨dv, fi⟩ := finiteKernelForAllCurves_of_hypothesis u3_of p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ c₀ rd xi ek
  choose sp h1 h2 using fun i x => (s4 i x).1
  have ad : ∀ i x y, sp i (x + y) = sp i x + sp i y := fun i x y => (h2 i _ _ (((s4 i x).2 _ (h1 i x)).1 _ _ y.2 (h1 i y))).symm
  let S i : s5D U q →+ DivisorClassGroup₂ p := .mk' (sp i) (ad i)
  have un : U.NormalisesGroupAndCusps g := ⟨fun s => by
    have := congrFun ch (g * s * g⁻¹)
    rw [mu_ap] at this
    rw [hU, hU, nm.1, ← this]; simp [mul_assoc], fun V => le.2 ▸ nm.2 V⟩
  have cm {u : X.Au} {h : X.Au → RatModInt₂} (m : u ∈ A.J) (d : IsPrimaryTorsionCharacter U q h) : cj RatModInt₂ g (cj RatModInt₂ u h) = cj RatModInt₂ u (cj RatModInt₂ g h) := by
    have c := (inv_mul_mul_mem_group_iff_of_normalizes nm _).2 (inv_mem m)
    have z : χ 1 = 0 := by simpa using hχ.1 1 (one_mem _) 1 (one_mem _)
    have : g⁻¹ * u⁻¹ * g * u ∈ U.J := (hU _).2 ⟨mul_mem c m, by rw [hχ.1 _ c _ m, ← mu_ap g u⁻¹ χ, ch, ← hχ.1 _ (inv_mem m) _ m, inv_mul_cancel, z]⟩
    conv_rhs => rw [← mu_in d.1 this]
    simp [← mu_mul, mul_assoc]
  let T : Module.End ℤ (X.Au → RatModInt₂) := p ^ (4 * j) • cj RatModInt₂ g - p ^ (2 * j) • 1
  have Th h : T h = p ^ (4 * j) • cj RatModInt₂ g h - p ^ (2 * j) • h := rfl
  have dT {h} (d : IsPrimaryTorsionCharacter U q h) : IsPrimaryTorsionCharacter U q (T h) := (s5D U q).sub_mem (nsmul_mem (show _ ∈ s5D U q from isPrimaryTorsionCharacter_conjAction d un) _) (nsmul_mem (show _ ∈ s5D U q from d) _)
  have co {h} (d : IsPrimaryTorsionCharacter U q h) (a : ℕ) : cj RatModInt₂ (o ^ a) (T h) = T (cj RatModInt₂ (o ^ a) h) := by rw [Th, Th, map_sub, map_nsmul, map_nsmul, cm (pow_mem om a) d]
  have aT {h} (d : IsPrimaryTorsionCharacter U q h) (f : ℤ[X]) : aeval (cj RatModInt₂ o) f (T h) = T (aeval (cj RatModInt₂ o) f h) := by
    induction f using Polynomial.induction_on' with
    | add f f' x y => simp only [map_add, LinearMap.add_apply, x, y]
    | monomial e z => simp only [aeval_monomial, mu_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, co d e]
  have key {h} (d : IsFaithfulTorsionCharacter U q (n * p) o h) : IsFaithfulTorsionCharacter U q (n * p) o (T h) ∧ ∀ i (a : ℕ), IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o ^ a) (T h)) 0 := by
    refine ⟨⟨dT d.1, by rw [aT d.1, d.2, map_zero]⟩, fun i a => ?_⟩
    have d' := isPrimaryTorsionCharacter_conjAction d.1 (normalizes_kernel_level_of_isInertiaFixingCharacter le hU (isInertiaFixingCharacter_of_mem_group hχ (pow_mem om a)))
    rw [co d.1]
    generalize cj RatModInt₂ (o ^ a) h = h' at d'
    obtain ⟨u, uu, ut, uy, uV, uρ⟩ := hu i
    obtain ⟨H, hx⟩ := s2_mk p2 hχ le hU (vx i).1 rd
    have uA := le.1.1 uu
    have G : ufG A (v i) χ (u * g) (4 * j) := ⟨normalizes_mul₂ (normalizes_of_mem_group uA) nm, by rw [mu_mul, ch, mu_in hχ uA], by rw [map_mul, mu_res uA, one_mul]; exact fr, ut, uy, uV, by rw [map_mul, mu_res uA, one_mul]; exact uρ⟩
    have t := primaryTorsionCharacter_conj_pow_four_class hx G hq qp d' (h1 i ⟨h', d'⟩)
    rw [mu_mul, mu_in (isPrimaryTorsionCharacter_conjAction d' un).1 uu] at t
    have e : (⟨T h', dT d'⟩ : s5D U q) = p ^ (4 * j) • ⟨cj RatModInt₂ g h', isPrimaryTorsionCharacter_conjAction d' un⟩ - p ^ (2 * j) • ⟨h', d'⟩ := Subtype.ext (Th h')
    have e2 : p ^ (2 * j) • sp i ⟨h', d'⟩ = S i (p ^ (4 * j) • ⟨cj RatModInt₂ g h', isPrimaryTorsionCharacter_conjAction d' un⟩) := h2 i _ _ t
    have z : S i ⟨T h', dT d'⟩ = 0 := by
      rw [e, map_sub, ← e2, map_nsmul]; exact sub_self _
    exact z ▸ h1 i ⟨T h', dT d'⟩
  have dk (e : ℕ) : ∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ y, IsFaithfulTorsionCharacter U q (n * p) o y ∧ q ^ e • y = h := by
    induction e with
    | zero => exact fun h d => ⟨h, d, by simp⟩
    | succ e ih =>
      intro h d
      obtain ⟨y, dy, rfl⟩ := ih h d
      obtain ⟨z, dz, rfl⟩ := dv y dy
      exact ⟨z, dz, by rw [pow_succ, mul_smul]⟩
  have ev := (eventually_all_finite (l := atTop) fi (p := fun x (e : ℕ) => q ^ e • x = 0)).2 fun x m => by
    obtain ⟨e, he⟩ := m.1.1.2
    filter_upwards [eventually_ge_atTop e] with b hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [pow_add, mul_smul, he, smul_zero]
  obtain ⟨e, he⟩ := ev.exists
  intro h d
  have T0 : T h = 0 := by
    obtain ⟨y, dy, rfl⟩ := dk e h d
    rw [map_nsmul]
    exact he _ (key dy)
  obtain ⟨e', he'⟩ := (mu_sub (show IsPrimaryTorsionCharacter U q (p ^ (2 * j) • cj RatModInt₂ g h) from nsmul_mem (show _ ∈ s5D U q from isPrimaryTorsionCharacter_conjAction d.1 un) _) d.1).2
  refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero (((Nat.coprime_primes pp hq).2 qp.symm).pow (2 * j) e') ?_ he')
  rw [smul_sub, smul_smul, ← pow_add, ← T0, Th]
  congr 3; ring
end ProPGrothendieck.CurvesOverTowers

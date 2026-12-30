import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.AllCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.InertiaAction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.PrincipalMultiples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.Extension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem finiteKernelProperty_of (s3 : U3) : FiniteKernelProperty := by
  intro p pp X hp A U q n χ o k v hq hn hχ L hU ho o1 hv g i k' u' u hu hg ac hu' kil
  have wi := wildInertiaAndTameGroup_holds
  have a0 := a0_holds
  have s4 := sheetPlaces_property_holds
  have f4 := f4_holds
  have a3 := a3_of a0_holds a2_holds
  have N0 : n * p ≠ 0 := fun e => hn (e ▸ dvd_zero q)
  have : NeZero (n * p) := ⟨N0⟩
  have : Fact q.Prime := ⟨hq⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul N0)
  obtain ⟨r, hr⟩ := (wi p hp 1).2.2.1
  obtain ⟨ξ, hξ⟩ := exists_injective_addChar_Qz (Qb p)
  obtain ⟨τ, hτ, -⟩ := (a0 p hp).1 1 1 0 (by simp)
  simp only [pow_zero, pow_one, one_pow, one_mul, Nat.cast_one] at hτ
  obtain ⟨τp, c, an⟩ := a3 p hp q hq (fun e => hn (e ▸ dvd_mul_left _ _)) τ hτ
  have zp (a : ℤ) : χ (o ^ a) = a := by rw [Hm_map_zpow hχ ho, o1, zsmul_one]
  obtain ⟨j, pj, aj⟩ := exists_not_dvd_Ac hχ (hv i).1 (zpow_mem ho n) (by rw [zp, nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm p, ZMod.natCast_self]) (by
    rw [zp, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n0 (lt_mul_of_one_lt_right n0 pp.out.one_lt))
  obtain ⟨⟨H, pe, aH⟩, fin⟩ := f4 p q n j (DivisorClassGroup₂ p) τ c pp.out hq hn pj τp an
  set S := LinearMap.funLeft ℤ (DivisorClassGroup₂ p) (· + (1 : ℤ))
  have qH : q • H = 0 := by simpa using (aH (C (q : ℤ))).2 (by simp)
  obtain ⟨h, dh, sh⟩ := s3 p X hp A U q n χ o k v hq hn hχ L hU ho o1 hv r ξ (fun _ a => H a.1) 1 hr hξ (by ext _ a; simpa using congrFun qH a.1)
  have s4 := fun h => s4 p X hp A U q n χ o k v hq hn hχ L hU ho o1 hv r ξ i h hr hξ
  obtain ⟨P, hP⟩ := exists_addSubgroup_mem_iff_Dd U q
  obtain ⟨R, hR⟩ := exists_addSubgroup_graph P (IsReducedClassOfCharacter U (v i) r ξ) (fun h m => (s4 h ((hP h).1 m)).1) fun h m h' m' c c' a b => ((s4 h ((hP h).1 m)).2 c a).1 h' c' ((hP h').1 m') b
  simp only [hP] at hR
  have dd {g x} (a : IsInertiaFixingCharacter A χ g) (d : IsPrimaryTorsionCharacter U q x) := Dd_cj₂ (Nm_ker_of_Ig L hU a) d
  have mv {x c g j} (m : (x, c) ∈ R) (a : IsInertiaFixingCharacter A χ g) (b : (v i).ShiftsReductionBy g j) : (cj RatModInt₂ g x, (τ ^ j) c) ∈ R := (hR _ _).2 ⟨dd a ((hR _ _).1 m).1, ((s4 x ((hR _ _).1 m).1).2 c ((hR _ _).1 m).2).2 g j τ a b hτ⟩
  have un {x c c'} (m : (x, c) ∈ R) (m' : (x, c') ∈ R) : c = c' := (s4 x ((hR _ _).1 m).1).1.unique ((hR _ _).1 m).2 ((hR _ _).1 m').2
  have eq {x a b} (d : IsPrimaryTorsionCharacter U q x) (m : a⁻¹ * b ∈ U.J) : cj RatModInt₂ b x = cj RatModInt₂ a x := by rw [← mul_inv_cancel_left a b, conjAction_mul₃, conjAction_eq_self_of_mem_group d.1 m]
  let R' : AddSubgroup ((X.Au → RatModInt₂) × (ℤ → DivisorClassGroup₂ p)) := ⨅ a : ℤ, R.comap ((cj RatModInt₂ (o ^ a)).toAddMonoidHom.prodMap (Pi.evalAddMonoidHom _ a))
  have hR' x F : (x, F) ∈ R' ↔ ∀ a : ℤ, (cj RatModInt₂ (o ^ a) x, F a) ∈ R := AddSubgroup.mem_iInf
  have d' {x F} (m : (x, F) ∈ R') : IsPrimaryTorsionCharacter U q x := by
    have := ((hR _ _).1 ((hR' _ _).1 m (0 : ℕ))).1
    rwa [zpow_natCast, conjAction_pow] at this
  have so x F (m : (x, F) ∈ R') : (cj RatModInt₂ o x, S F) ∈ R' := (hR' _ _).2 fun a => by rw [← conjAction_mul₃, ← zpow_add_one]; exact (hR' _ _).1 m (a + 1)
  have su {x F w} (m : (x, F) ∈ R') (j : w ∈ A.J) : (cj RatModInt₂ w x, aeval S (Polynomial.X ^ (χ w).val : ℤ[X]) F) ∈ R' := by
    have := aeval_prod_mem_of_stable_relation so m (Polynomial.X ^ (χ w).val)
    rwa [aeval_X_pow (cj RatModInt₂ o), ← conjAction_pow, ← zpow_natCast, eq (a := w) (d' m) ((hU _).2 ⟨mul_mem (inv_mem j) (zpow_mem ho _), by rw [hχ.1 _ (inv_mem j) _ (zpow_mem ho _), Hm_map_inv hχ j, zp]; simp⟩)] at this
  have sg {x F} (m : (x, F) ∈ R') : (cj RatModInt₂ g x, aeval S (Polynomial.X ^ (χ u).val : ℤ[X]) F) ∈ R' := (hR' _ _).2 fun a => by
    have := mv ((hR' _ _).1 (su m hu) a) (Ig_mul₂ (Ig_of_mem_J hχ (inv_mem hu)) hg) ac
    have oa := zpow_mem ho a
    have j := (inv_conj_mem_J_iff_of_Nm hg.1 _).2 (mul_mem hu oa)
    have e : χ (g⁻¹ * (u * o ^ a) * g) = χ (u * o ^ a) := congrFun hg.2.2 _
    rw [← conjAction_mul₃, ← conjAction_mul₃, pow_zero, ← eq (b := o ^ a * g) (d' m), conjAction_mul₃] at this
    · exact this
    · rw [show (u⁻¹ * g * o ^ a * u)⁻¹ * (o ^ a * g) = (o ^ a * u)⁻¹ * (g⁻¹ * (u * o ^ a) * g) by group]
      exact (hU _).2 ⟨mul_mem (inv_mem (mul_mem oa hu)) j, by rw [hχ.1 _ (inv_mem (mul_mem oa hu)) _ j, e, Hm_map_inv hχ (mul_mem oa hu), hχ.1 _ oa _ hu, hχ.1 _ hu _ oa]; abel⟩
  have hH : (h, H) ∈ R' := (hR' _ _).2 fun a => by
    have ex (a : ℤ) : ∃ c, (cj RatModInt₂ (o ^ a) h, c) ∈ R := have d := dd (Ig_of_mem_J hχ (zpow_mem ho a)) dh; (s4 _ d).1.exists.imp fun c e => (hR _ _).2 ⟨d, e⟩
    have st (a : ℤ) {c} (m : (cj RatModInt₂ (o ^ a) h, c) ∈ R) : (cj RatModInt₂ (o ^ (a + n)) h, (τ ^ j) c) ∈ R := by
      rw [add_comm, zpow_add, conjAction_mul₃]; exact mv m (Ig_of_mem_J hχ (zpow_mem ho _)) aj
    have inj : Function.Injective (τ ^ j : Module.End ℤ (DivisorClassGroup₂ p)) := ((Module.End.isUnit_iff _).1 ((IsUnit.of_pow_eq_one τp pp.out.ne_zero).pow j)).1
    have N1 : (0 : ℤ) < n := Nat.cast_pos.2 n0
    rw [← Int.emod_add_mul_ediv a n]
    induction a / n using Int.induction_on with
    | zero =>
      obtain ⟨b, e⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a N1.ne')
      have lt := Int.emod_lt_of_pos a N1
      rw [mul_zero, add_zero, e, zpow_natCast]
      exact (hR _ _).2 ⟨dd (Ig_of_mem_J hχ (pow_mem ho _)) dh, sh i ⟨b, by omega⟩⟩
    | succ m b => rw [mul_add, mul_one, ← add_assoc, pe]; exact st _ b
    | pred m b =>
      obtain ⟨c, e⟩ := ex (a % n + n * (-m - 1))
      rw [show a % n + n * (-m : ℤ) = a % n + n * (-m - 1) + n by ring, pe] at b
      exact inj (un (st _ e) b) ▸ e
  obtain ⟨f, hf⟩ := cyclotomic.dvd_X_pow_sub_one (n * p) ℤ
  have h1 := aeval_prod_mem_of_stable_relation so hH f
  have k0 := kil _ ⟨d' h1, by
    rw [← Module.End.mul_apply, ← map_mul, ← hf, map_sub, aeval_X_pow, map_one, LinearMap.sub_apply, ← conjAction_pow, ← zpow_natCast, conjAction_eq_self_of_mem_group dh.1 ((hU _).2 ⟨zpow_mem ho _, by rw [zp, Int.cast_natCast, ZMod.natCast_self]⟩)]
    exact sub_self _⟩
  have ls (l : List (Fin k')) {x F} (m : (x, F) ∈ R') : ((l.map fun j => cj RatModInt₂ g - cj RatModInt₂ (u' j)).prod x, aeval S (l.map fun j => Polynomial.X ^ (χ u).val - Polynomial.X ^ (χ (u' j)).val : List ℤ[X]).prod F) ∈ R' := by
    induction l with
    | nil => simpa using m
    | cons a l b =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, map_sub]
      exact sub_mem (sg b) (su b (hu' a))
  have h2 := ls (List.finRange k') h1
  rw [← List.ofFn_eq_map, k0, ← Fin.prod_univ_def, ← Module.End.mul_apply, ← map_mul] at h2
  have h3 := (aH _).1 (funext fun a => un ((hR' _ _).1 h2 a) ((hR' _ _).1 (zero_mem R') a))
  have sp : (Polynomial.X ^ (n * p) - 1 : (ZMod q)[X]).Separable := X_pow_sub_one_separable_iff.2 (mt (ZMod.natCast_eq_zero_iff _ _).1 hn)
  have hf' := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) hf
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_mul, map_cyclotomic_int, Polynomial.map_prod] at hf' h3
  obtain ⟨a, e⟩ := fin k' _ _ ((hf' ▸ sp).isCoprime.dvd_of_dvd_mul_right h3)
  exact ⟨a, by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 e⟩
end ProPGrothendieck.CurvesOverTowers

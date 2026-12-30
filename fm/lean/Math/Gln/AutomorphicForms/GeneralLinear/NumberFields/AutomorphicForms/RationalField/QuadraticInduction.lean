import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent
namespace IndLaw
variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem jac_up (D : ℤ) (w : Pl F) : jac D w = jac D (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  have := ((numberFieldPlaces_aux_holds k F).2.2 w).2
  rw [q, q] at this
  rw [jac, jac, ← jacobiSym.pow_left]
  congr 1
  exact_mod_cast this

theorem under_under (w : Pl F) : (w.under (𝓞 k)).under (𝓞 ℚ) = w.under (𝓞 ℚ) := HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

theorem deg_mul (w : Pl F) : w.asIdeal.inertiaDeg (𝓞 ℚ) = (w.under (𝓞 k)).asIdeal.inertiaDeg (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 k) := by
  have a := ((numberFieldPlaces_aux_holds k F).2.2 w).2
  rw [((numberFieldPlaces_aux_holds ℚ k).2.2 _).2, ((numberFieldPlaces_aux_holds ℚ F).2.2 w).2, under_under, ← pow_mul] at a
  have o : 1 < q (w.under (𝓞 ℚ)) := lt_of_lt_of_le (by norm_num) ((numberFieldPlaces_residueCard_holds ℚ).1 _)
  exact (pow_right_strictMono₀ o).injective a

theorem jac_unit {D : ℤ} (hD : D ≠ 0) : ∀ᶠ p : Pl ℚ in cofinite, jac D p = 1 ∨ jac D p = -1 := by
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement ℚ (D.natAbs : 𝓞 ℚ) (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨e, he⟩ := rational_places_aux_one
  refine S.eventually_cofinite_notMem.mono fun v n => ?_
  obtain ⟨p, rfl⟩ := e.surjective v
  rw [hS, ((he p).2 _).1, ← p.2.coprime_iff_not_dvd] at n
  exact jacobiSym.eq_one_or_neg_one (by rwa [(he p).1, Int.gcd_natCast_natCast])

theorem ind_law {D : ℤ} {α : Sys k} {β : Sys F} (hD : D ≠ 0) (law : Law k F D) (li : Lift α β) :
    ∀ᶠ p : Pl ℚ in cofinite, (jac D p = 1 ∧ inductionToRat β p = 2 • inductionToRat α p) ∨ (jac D p = -1 ∧ tr (inductionToRat β) p = 0) := by
  choose A _ hA using (degs k).fib
  choose B _ hB using (degs F).fib
  filter_upwards [jac_unit hD, (degs F).down _ li] with p j li
  refine j.imp (fun j => ⟨j, ?_⟩) fun j => ⟨j, ?_⟩
  · rw [inductionToRat_eq_sum_nthRoots hA, inductionToRat_eq_sum_nthRoots hB, Finset.smul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun w : Pl F => w.under (𝓞 k)) fun w hw => (hA p _).2 ((under_under w).trans ((hB p w).1 hw))]
    refine Finset.sum_congr rfl fun v hv => ?_
    replace hv := (hA p v).1 hv
    have jv : jac D v = 1 := by rw [jac_up (k := ℚ), hv, j, one_pow]
    have sp : Splits F v := by
      rintro w rfl
      exact (law.2 w (by omega)).imp_right (·.2 jv)
    obtain ⟨T, hT, s, -⟩ := s_GodementJacquet_St_fib k F v
    rw [Finset.sum_congr rfl fun w hw => by rw [(sp w ((hT w).1 hw)).1, (sp w ((hT w).1 hw)).2], law.1, Finset.sum_const, smul_eq_mul, mul_one, mul_one] at s
    have e : (B p).filter (·.under (𝓞 k) = v) = T := Finset.ext fun w => by
      rw [Finset.mem_filter, hT, hB]
      exact ⟨And.right, fun h => ⟨by rw [← under_under (k := k), h, hv], h⟩⟩
    rw [e, ← s, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain rfl := (hT w).1 hw
    have f := (sp w rfl).2
    rw [li w ((under_under w).symm.trans hv) f, deg_mul (k := k) w, f, mul_one]
  · rw [trace_inductionToRat hB, degreeOnePlaceSum]
    refine Finset.sum_eq_zero fun w hw => ite_eq_right fun h => ?_
    obtain ⟨a, b⟩ := mul_eq_one.1 ((deg_mul (k := k) w).symm.trans h)
    have jv : jac D (w.under (𝓞 k)) = -1 := by rw [jac_up (k := ℚ), under_under, (hB p w).1 hw, j, a, pow_one]
    have := (law.2 w (by omega)).2.1 b
    omega

end IndLaw

theorem s_indLaw : St_indLaw := fun _ _ _ _ _ _ _ => IndLaw.ind_law

end GeneralLinearForms.NoTransfers

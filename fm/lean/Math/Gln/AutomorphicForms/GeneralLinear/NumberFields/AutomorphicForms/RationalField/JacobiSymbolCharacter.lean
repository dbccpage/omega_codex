import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

theorem exists_jacobi {m : ℕ} (hm : m ≠ 0) : ∃ χ : DirichletCharacter ℂ m, ∀ n : ℕ, χ n = jacobiSym n m := by
  have : NeZero m := ⟨hm⟩
  have key (n : ℕ) : jacobiSym ((n : ZMod m).val) m = jacobiSym n m := by
    rw [ZMod.val_natCast, jacobiSym.mod_left n, Int.natCast_mod]
  refine ⟨⟨⟨⟨fun x => jacobiSym x.val m, ?_⟩, fun x y => ?_⟩, fun x hx => ?_⟩, fun n => congrArg Int.cast (key n)⟩
  · simpa using congrArg (Int.cast (R := ℂ)) (key 1)
  · have := key (x.val * y.val)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_mul, jacobiSym.mul_left] at this
    exact (congrArg Int.cast this).trans (Int.cast_mul _ _)
  · rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
    exact Int.cast_eq_zero.2 (jacobiSym.eq_zero_iff_not_coprime.2 hx)

theorem s_eta : St_eta := fun k K _ _ _ _ _ D u D2 ⟨rk, law⟩ hu => by
  have m0 : D.natAbs ≠ 0 := by omega
  have : NeZero D.natAbs := ⟨m0⟩
  obtain ⟨χ, hχ⟩ := exists_jacobi m0
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (D.natAbs : 𝓞 k) (Nat.cast_ne_zero.2 m0)
  obtain ⟨f, hf⟩ := every_place_dirichlet_statement k _ χ S m0 fun v hv h => hv ((hS v).2 h)
  obtain ⟨η, h, -, hv⟩ := (adelic_analysis_character_statement k).1 f
  have at' : ∀ v ∉ S, IsUnramifiedWithValueAt η v (jac D v) ∧ ‖(jac D v : ℂ)‖ = 1 := fun v n => by
    have := hv v _ (hf v n)
    rwa [ch, Multiset.prod_singleton, hχ] at this
  refine ⟨η, h, ?_, S.eventually_cofinite_notMem.mono fun v n => ⟨_, (at' v n).1, ?_⟩⟩
  · have := (at' u fun c => ?_).1
    · rwa [hu, Int.cast_one] at this
    have co : (Ideal.absNorm u.asIdeal).Coprime D.natAbs := by_contra fun c => by
      rw [jac, jacobiSym.eq_zero_iff_not_coprime.2 (by rwa [Int.gcd_natCast_natCast])] at hu
      omega
    obtain ⟨a, b, e⟩ : IsCoprime _ _ := co.cast (R := 𝓞 k)
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)) (Ideal.mul_mem_left _ _ ((hS u).1 c))))
  · have j0 : jac D v ≠ 0 := fun c => by simpa [c] using (at' v n).2
    obtain j | j : jac D v = 1 ∨ jac D v = -1 := (jacobiSym.trichotomy _ _).resolve_left j0
    · rw [ite_eq_left, j]
      · simp
      · rintro w rfl
        exact (law w j0).imp_right (·.2 j)
    · rw [ite_eq_right, j, rk]
      · simp [Finset.sum_range_succ]
      · intro s
        obtain ⟨w, rfl⟩ := (numberFieldPlaces_aux_holds k K).2.1 v
        have := (law w j0).2.1 (s w rfl).2
        omega

end GeneralLinearForms.NoTransfers

import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.ArtinInverseRoots

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Main.Top

theorem det_eq {K : Type} [Field K] [NumberField K] {d N : ℕ} (χ : DirichletCharacter ℂ N) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ) (β : Sys K) (hN : N ≠ 0) (fin : (Set.range r).Finite)
    (h : ∀ᶠ v in cofinite, HasPolynomial r v (pol (β v)) ∧ (β v).prod = χ (Ideal.absNorm v.asIdeal)) (σ : GaloisGroup K) (ζ) (c : ℕ) (hζ : IsPrimitiveRoot ζ N) (e : σ ζ = ζ ^ c) :
    (r σ).val.det = χ c := by
  obtain ⟨E, _, _, r₀, P, zE, hr, fit⟩ := factor' r fin ζ
  have hz : IsPrimitiveRoot (⟨ζ, zE⟩ : E) N := .of_map_of_injective (f := algebraMap E (AlgebraicClosure K)) hζ (algebraMap E _).injective
  let M : Submonoid Gal(E/K) := ⟨⟨{g | ∃ c : ℕ, g ⟨ζ, zE⟩ = ⟨ζ, zE⟩ ^ c ∧ (r₀ g).val.det = χ c}, fun {g g'} ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ =>
    ⟨a * b, by rw [AlgEquiv.mul_apply, hb, map_pow, ha, pow_mul], by rw [map_mul, Submonoid.coe_mul, det_mul, h1, h2, Nat.cast_mul, map_mul]⟩⟩, 1, by simp, by simp⟩
  let H : Subgroup Gal(E/K) := ⟨M, fun {g} hg => by
    rw [← show g ^ (orderOf g - 1) = g⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])]
    exact M.pow_mem hg _⟩
  have F := s_fr K E
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement K N (Nat.cast_ne_zero.2 hN)
  have top := eq_top H (by
    filter_upwards [h, fit, T.eventually_cofinite_notMem] with v h fit hv
    obtain ⟨Q, rfl⟩ := F.onto v
    obtain ⟨g, hg⟩ := F.ex Q
    refine ⟨g, ⟨_, F.root Q _ g N _ hz (fun m => hv ((hT _).2 ?_)) hg, ?_⟩, Q.asIdeal, Q.isPrime, ⟨rfl⟩, hg⟩
    · exact Ideal.mem_comap.2 (by rwa [map_natCast])
    · rw [det_eq_prod_roots_charpoly, (fit _ h.1 Q rfl g).2 hg, h.2])
  obtain ⟨a, ha, h1⟩ : AlgEquiv.restrictNormalHom E σ ∈ H := top ▸ Subgroup.mem_top _
  have p : ζ ^ a = ζ ^ c := by
    rw [← e]
    exact (congrArg Subtype.val ha).symm.trans (AlgEquiv.restrictNormal_commutes σ E ⟨ζ, zE⟩)
  rw [(hζ.isOfFinOrder hN).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at p
  rw [← p, ← h1, hr, Units.val_mul, Units.val_mul, det_units_conj]

theorem sign (M : GL (Fin 2) ℂ) (sq : M * M = 1) (dt : M.val.det = 1) : M = 1 ∨ M = -1 := by
  have e := congrArg Units.val sq
  simp only [Units.ext_iff, Units.val_mul, Units.val_one, Units.val_neg, ← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, Fin.sum_univ_two, det_fin_two] at e dt ⊢
  simp at e ⊢
  grind

theorem s_det : St_det := fun N χ r β hN fin h => by
  refine ⟨det_eq χ r β hN fin h, fun ev σ ι hι => sign _ ?_ ?_⟩
  · rw [← map_mul, show σ * σ = 1 from AlgEquiv.ext fun z => ι.injective (by simp [hι]), map_one]
  · have : NeZero N := ⟨hN⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
    have o : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [det_eq χ r β hN fin h σ ζ (N - 1) hζ (ι.injective ?_), Nat.cast_sub o, ZMod.natCast_self, Nat.cast_one, zero_sub, ev]
    have p : ι ζ ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    rw [hι, map_pow, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one p hN)]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel o, p])).symm

end GeneralLinearForms.MainTheorems₃.MaassForms₂

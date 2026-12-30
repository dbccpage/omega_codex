import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.RationalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters Loc
variable {K : Type} [Field K] [NumberField K] {S V : Finset (Pl K)}

theorem Loc.dirichletValue_ne_zero {M j : ℕ} (h : IsPlacesOverModulus M S) (χ : DirichletCharacter ℂ (M ^ j)) {u : Pl K} (hu : u ∉ S) : dc χ u ≠ 0 := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, hp⟩ := e.surjective (u.under (𝓞 ℚ))
  rw [h.2, ← map_natCast (algebraMap (𝓞 ℚ) (𝓞 K))] at hu
  change (M : 𝓞 ℚ) ∉ (u.under (𝓞 ℚ)).asIdeal at hu
  rw [← hp, ((he p).2 M).1, ← p.2.coprime_iff_not_dvd] at hu
  rw [Proofs₂.QuadraticPoleOrdersProof.dc_eq_resC_dc (k := ℚ) numberFieldPlaces_aux_holds χ, characterBaseChange, ← hp, dc, (he p).1]
  exact pow_ne_zero _ (((ZMod.isUnit_iff_coprime _ _).2 (hu.pow_right j)).map χ).ne_zero

theorem Loc.LR_conj {a : Sys K} {e s L} (h : LR S (fun u => (a u).map conj) e (conj s) L) : LR S a (fun u => conj (e u)) s (conj L) := by
  simpa [Function.comp_def, ← eul_conj, residueCpow_conj, LR] using h.map (starRingEnd ℂ) continuous_conj

theorem Loc.ent {A : ℂ → ℂ} (d : Differentiable ℂ A) (h : A ≠ 0) {t : ℂ} (ht : t ≠ 0) : (Differentiable ℂ fun s => conj (A (conj s)) / t) ∧ (fun s => conj (A (conj s)) / t) ≠ 0 :=
  ⟨fun s => (differentiableAt_conj_conj_iff.2 (d _)).div_const t, fun e => h (_root_.funext fun s => by simpa [ht] using congrFun e (conj s))⟩

theorem s_twist : St_twist := by
  rintro K _ _ _ L ⟨g, gj⟩
  refine ⟨fun M j χ => conj (g M j χ), fun M₁ S f a d ex par hd d0 => ?_⟩
  have ei : ∀ {f : Form K} {a}, Par f S a → Eigen f := fun h => S.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv⟩
  obtain ⟨f', n, sat, gam⟩ := L.bar f (ei par)
  have par' : Par f' S fun u => (a u).map conj := fun v hv => sat v _ (par v hv)
  choose μ hμ using fun u => (s_GodementJacquet_St_lcF K u).2.1
  choose c P Q _ _ _ hG hR _ using fun u => s_SelbergMembership_St_loc K u (μ u) f' (ei par')
  choose r r0 hr using fun u => gam u d hd (μ u) _ _ _ (hG u) (hR u)
  obtain ⟨A, B, dA, A0, h⟩ := gj M₁ S f' _ d μ c P Q ex par' hd d0 hμ fun u _ => ⟨hG u, hR u⟩
  refine ⟨_, fun s => conj (B (conj s)), (ent dA A0 one_ne_zero).1, (ent dA A0 one_ne_zero).2, fun M T dv eT => ?_⟩
  obtain ⟨ω, ω1, h⟩ := h M T dv eT
  refine ⟨conj ω, by simpa, h.mono fun j h χ hχ => ?_⟩
  obtain ⟨Z, ρ, σ, dZ, Z0, ρ0, h⟩ := h χ hχ
  have e0 := fun u (hu : u ∈ S \ T) => dirichletValue_ne_zero eT χ (Finset.mem_sdiff.1 hu).2
  have R0 : 0 < ∏ u ∈ S \ T, r u := Finset.prod_pos fun u _ => r0 u
  have R1 := ofReal_ne_zero.2 R0.ne'
  choose! τ hτ using fun u hu => far u ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (e0 u hu))).not.2 (hR u).1)
  obtain ⟨t, ht⟩ := (Finset.image τ (S \ T)).bddAbove
  refine ⟨_, ρ / ∏ u ∈ S \ T, r u, max σ t, (ent dZ Z0 R1).1, (ent dZ Z0 R1).2, div_pos ρ0 R0, fun s hs => ?_⟩
  obtain ⟨l, l', l0, l1, h1, h2, h3, h4⟩ := h (conj s) (max_lt_iff.1 hs).1
  refine ⟨conj l, conj l', by simpa, by simpa, LR_conj h1, ?_, ?_, ?_⟩
  · rw [show iv (fun u => (a u).map conj) = fun u => (iv a u).map conj from _root_.funext fun u => by simp [iv]] at h2
    simpa only [Pi.inv_def, map_inv₀] using LR_conj h2
  · have q0 : ∏ u ∈ S \ T, conj ((Q u).eval (dc χ u * qs u (conj s))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => by
      simpa using hτ u hu (conj s) ((ht (Finset.mem_image_of_mem τ hu)).trans_lt (max_lt_iff.1 hs).2)
    have k := Finset.prod_congr rfl fun u hu => show ((epsilonExponentAndRootNumber u f).2 * (conj (dc χ u) * qs u s) ^ ((epsilonExponentAndRootNumber u f).1 + f.n * d u) * eulerFactorPolynomial (lr (FunctorialLifts₂.sat f) u) (conj (dc χ u) * qs u s)) *
        conj ((P u).eval (dc χ u * qs u (conj s))) = r u * conj ((Q u).eval (dc χ u * qs u (conj s))) * eul' u (lr (FunctorialLifts₂.sat f) u) (conj (dc χ u) * qs u s) by
      have X0 := mul_ne_zero (e0 u hu) (residueCpow_ne_zero (v := u) (conj s))
      have w1 : ‖(epsilonExponentAndRootNumber u f).2‖ = 1 := ((L.loc f u (ei par) _ _ _).2 ⟨rfl, rfl⟩).2.1
      have w0 := norm_ne_zero_iff.1 (w1 ▸ one_ne_zero)
      have i := congrArg conj (hr u _ X0)
      rw [← conj_conj (qs u s), ← residueCpow_conj, ← map_mul]
      generalize dc χ u * qs u (conj s) = Y at *
      simp only [map_mul, ← eul_conj, ← eul'_conj, Multiset.map_map, Function.comp_def, conj_conj, Multiset.map_id', map_zpow₀, map_inv₀, conj_ofReal, ← neg_add', _root_.zpow_neg, ← inv_eq_conj w1] at i
      have := zpow_ne_zero ((epsilonExponentAndRootNumber u f).1 + f.n * d u) ((_root_.map_ne_zero conj).2 X0)
      field_simp at i
      linear_combination i
    have h3 := congrArg conj h3
    rw [Finset.prod_mul_distrib, eq_comm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← ofReal_prod] at k
    simp only [map_mul, map_prod] at h3
    apply mul_left_cancel₀ q0
    rw [mul_left_comm, ← mul_div_assoc, h3, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← k]
    field_simp
  · have := congrArg conj h4
    simp only [map_sub, map_one, map_mul, map_pow, conj_ofReal, ← Complex.exp_conj, conj_conj, n] at this ⊢
    rw [this, ofReal_div]; ring

end GeneralLinearForms.EpsilonFactors₂

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InertPivot
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Basic
namespace ArtinSoluble.L.Cut
open Polynomial Filter Topology Fix.InertPivot
variable {p : ℕ} [Fact p.Prime]

section
variable {D : R.Setting p} {g : 𝔾 p}

theorem simple_near (h : Simple D g) : ∀ᶠ x in 𝓝 g, Simple D x := by
  have : ∀ᶠ x in 𝓝 g, ∀ j, D.ξ j g ≠ 1 → D.ξ j x ≠ 1 := eventually_all.2 fun j => eventually_imp_distrib_left.2
    ((D.ξ_continuousOn j).continuousAt (D.K.isOpen.mem_nhds (D.K1_le_K h.1))).eventually_ne
  filter_upwards [this, D.K1.isOpen.mem_nhds h.1] with x a b
  exact ⟨b, fun i j hi hj => h.2 i j (not_imp_not.1 (a i) hi) (not_imp_not.1 (a j) hj)⟩

theorem exists_inert (nK : g ∉ D.K) (gd : D.IsNontrivialInGamma (g ^ 2)) (s : Simple D (g ^ 2)) {Z} (hZ : IsPrimeSet D.K.toSubgroup Z) :
    ∃ w ∉ Z, ∃ φ ∈ w.D, toAbsoluteGalois p φ = toAbsoluteGalois p g ∧ w.IsFrob D.K (φ ^ 2) ∧ D.IsNontrivialInGamma (φ ^ 2) ∧ Simple D (φ ^ 2) := by
  obtain ⟨U, hU, o, m⟩ := eventually_nhds_iff.1 (((continuous_pow 2).tendsto g).eventually ((simple_near s).and (D.isOpen_goodElt.mem_nhds gd)))
  obtain ⟨M, hM⟩ := R.HeckeFamilyGluing.exists_field o m
  obtain ⟨w, φ, mv, n, f, e, k⟩ := chebotarevQ g (Set.countable_singleton M) hZ.finite.countable
  obtain ⟨s, gd⟩ := hU φ (by simpa using hM _ (k M rfl).2)
  have f : w.IsFrob (⊤ : LimitField p) φ := Place.isFrob_top.2 f
  refine ⟨w, fun h => n ⟨w, h, rfl⟩, φ, f.mem_D, e, ?_, gd, s⟩
  have u : w.Unram (⊤ : LimitField p) D.K := fun x h => D.K_fixed _ (mv.toAbsoluteGalois_eq_one_of_mem_inertia h.1)
  have h := f.pow_mem_iff le_top u
  have := ((Nat.dvd_prime Nat.prime_two).1 ((h 2).1 gd.1)).resolve_left fun z =>
    nK (by simpa using mul_mem (show g * φ⁻¹ ∈ D.K from D.K_fixed _ (by simp [e])) ((h 1).2 (by rw [z])))
  exact this ▸ f.pow le_top u

theorem simple_root (A : R.Slice D) {γ : D.GK} (s : Simple D γ) {H : A.Λ[X]} (d : H.natDegree ≤ p)
    (r : H.reflect p = C (H.coeff p) * H) (ax : H.map (Ideal.Quotient.mk A.𝔓) = (A.V γ).charpolyRev) :
    H.eval 1 = 0 ∧ H.derivative.eval 1 ∉ A.𝔓 := by
  have inj : Function.Injective A.axis₀ := A.axis_injective.comp fun a b h => MvPowerSeries.ext fun n =>
    (ZMod.castHom (dvd_refl p) A.𝔽).injective (by simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) h)
  replace ax : H.map (Ideal.Quotient.mk A.𝔓) = ∏ j, (1 - X * C (A.axis₀ (D.θ₀ (D.ξ j γ)))) := by
    rw [ax, Matrix.charpolyRev, ← Matrix.det_diagonal]
    congr 1; refine Matrix.ext fun i j => ?_
    by_cases e : i = j <;> simp [e, D.V_apply, D.act_K1 s.1]
  have ne : H.coeff p ≠ 1 := fun e => by
    have a : (∏ j, (1 - X * C (D.θ₀ (D.ξ j γ)).1)).coeff p = 1 := inj <| by
      rw [← coeff_map]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_C]
      simp only [← ax, coeff_map, e, map_one]
    have b := congrArg MvPowerSeries.constantCoeff a
    rw [← coeff_map] at b
    exact Ring.neg_one_ne_one_of_char_ne_two (R := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)
      (by simpa [Polynomial.map_prod, D.constantCoeff_θ₀, sub_pow_char, coeff_one, NeZero.ne p] using b)
  have z : H.eval 1 = 0 := by
    let _ : Invertible (1 : A.Λ) := invertibleOne
    have := eval₂_reflect_mul_pow (.id _) 1 p H d
    exact eq_zero_of_mul_eq_self_left ne (by simpa [r] using this)
  refine ⟨z, ?_⟩
  replace z := congrArg (Ideal.Quotient.mk A.𝔓) z
  rw [← eval_one_map, ax, map_zero, eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨j, -, z⟩ := z
  have one {j} (z : (1 - X * C (A.axis₀ (D.θ₀ (D.ξ j γ)))).eval 1 = 0) : D.ξ j γ = 1 :=
    D.θ₀_injective (Units.ext (inj (sub_eq_zero.1 (by simpa using z)).symm))
  have n : (∏ i ∈ Finset.univ.erase j, (1 - X * C (A.axis₀ (D.θ₀ (D.ξ i γ))))).eval 1 ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun i m y => Finset.ne_of_mem_erase m (s.2 _ _ (one y) (one z))
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_one_map, ← derivative_map, ax, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), one z]
  simpa using n
end

theorem heckeLaws {D : Setting p} {Y : R.Family D.toR} {A : R.Slice D.toR} (C : Cut Y A) (hY : R.Hecke Y)
    (h : ∃ g ∈ D.F, (complexConjugation p)⁻¹ * g ∈ D.K ∧ D.IsNontrivialInGamma (g ^ 2) ∧ eps p (g ^ 2) = 1) : Rep.HeckeLaws A := by
  refine { C.laws with pivot := fun Z hZ => ?_ }
  obtain ⟨g, hg, cc, e, gd, s⟩ : ∃ g ∈ D.F, (complexConjugation p)⁻¹ * g ∈ D.K ∧ eps p (g ^ 2) = 1 ∧ D.IsNontrivialInGamma (g ^ 2) ∧ Simple D.toR (g ^ 2) := by
    obtain ⟨g, hg, cc, gd, e⟩ := h
    obtain ⟨s, hs, es, ω, gd⟩ := exists_refl hg gd
    have h1 := mul_mem hg (D.K_le_F hs)
    obtain ⟨x, hx, ex, k⟩ := exists_simple h1 h1 ω le_rfl gd D.K1 D.K1_le_K le_rfl
    exact ⟨_, mul_mem h1 (D.K_le_F (D.K1_le_K hx)), by simpa only [mul_assoc] using mul_mem (mul_mem cc hs) (D.K1_le_K hx),
      by simpa [es, ex] using e, k⟩
  have nE : g ∉ D.E.E := fun m => D.E.complex 1 (by simpa using (mul_mem_cancel_right m).1 (D.K_le_E cc))
  obtain ⟨w, n, φ, hφ, q, f, gd, s⟩ := exists_inert (fun m => nE (D.K_le_E m)) gd s (hZ.union D.isGoodModulus_basePlaces.toIsPrimeSet)
  have o : w ∉ D.pR := n ∘ .inr
  have k : φ * g⁻¹ ∈ D.K := D.K_fixed _ (by simp [q])
  have nφ : φ ∉ D.E.E := fun m => nE (inv_mem_iff.1 ((mul_mem_cancel_left m).1 (D.K_le_E k)))
  refine ⟨w, n ∘ Or.imp_right .inr, (D.good_iff (o ∘ .inl) f).2 gd, (f.isDeep_iff (o ∘ .inl)).2 ?_, ⟨_, gd.1⟩, f, ?_, D.K1_le_Kω s.1,
    simple_root A (γ := ⟨_, gd.1⟩) s (C.laws.H_natDegree w o) ?_ (C.laws.H_axis w o _ f)⟩
  · rwa [map_pow, show eps p φ = eps p g from congrArg (fun x : GQ => cyclotomicCharacter Qb p x.toRingEquiv) q, ← map_pow]
  · have := D.B.ell_conj φ (φ ^ 2)
    rw [show φ * φ ^ 2 * φ⁻¹ = φ ^ 2 by group] at this
    have nB : φ ∉ D.B.LimitFieldOfE := D.E_eq ▸ nφ
    exact CharZero.eq_neg_self_iff.1 (by simpa [Base.sign, nB] using this)
  · obtain ⟨a, ha, rfl⟩ := R.HeckeFamilyGluing.exists_mul_c D.toR (by simpa using mul_mem (D.K_le_F k) hg) nφ
    have fix : a • D.c • w = w := (mul_smul ..).symm.trans hφ
    rw [C.laws.H_c w o, C.H (D.c • w), ← hY.H_smul _ ?_ a ha, fix, ← C.H]
    exact fun m => o (fix ▸ ((isLevel_pPlaces D.F.toSubgroup).union D.R_primeSet).stable a ha.1 _ m)

end ArtinSoluble.L.Cut

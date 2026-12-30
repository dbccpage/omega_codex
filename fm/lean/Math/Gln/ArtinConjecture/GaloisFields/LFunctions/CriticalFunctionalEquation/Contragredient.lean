import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.FactorsOfParameters
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex Filter Polynomial IsDedekindDomain ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂

theorem totallyComplex_of_isType {π : Form} {Φ : Set GQ} (h : IsType π.G Φ) : IsOverTotallyComplexField π := by
  intro g hg
  have hc : Qb.conj * Qb.conj = (1 : GQ) := by
    refine AlgEquiv.ext fun y => Qb.toC.injective ?_
    simp [Qb.toComplex_conj]
  have key : ∀ g', g' * (g * Qb.conj * g⁻¹) = Qb.conj * g' → False := fun g' e => by
    by_cases hm : g' ∈ Φ
    · exact (h.1 g').1 hm (e ▸ h.2 g' hm _ hg)
    · have h1 : Qb.conj * g' ∈ Φ := by
        by_contra h2
        exact hm ((h.1 g').2 h2)
      have h3 := h.2 _ h1 _ hg
      rw [mul_assoc, e, ← mul_assoc, hc, one_mul] at h3
      exact hm h3
  exact key g⁻¹ (by group)

theorem field_eq {π π' : Form} (h : π'.G = π.G) : π'.K = π.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup π'.K, ← InfiniteGalois.fixedField_fixingSubgroup π.K]
  exact congrArg _ h

theorem eventually_cofinite_of_almostAll₂ {K : IntermediateField ℚ Qb} [NumberField K] (pl : QPlace → RamanujanSelberg.Pl K)
    (hpl : ∀ v, (pl v).asIdeal = v.ideal.under (𝓞 K)) {P : RamanujanSelberg.Pl K → Prop}
    (h : ∀ᶠ v in almostAll, P (pl v)) : ∀ᶠ w in cofinite, P w := by
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.1 h
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.1 hU
  rw [eventually_cofinite]
  have hfin : (⋃ m ∈ Finset.Ioo 0 M, {w : RamanujanSelberg.Pl K | w.asIdeal ∣ Ideal.span {((m : ℕ) : 𝓞 K)}}).Finite := by
    refine Set.Finite.biUnion (Finset.Ioo 0 M).finite_toSet fun m hm => Ideal.finite_factors ?_
    have hm0 : m ≠ 0 := (Finset.mem_Ioo.1 hm).1.ne'
    simpa [Ideal.span_singleton_eq_bot] using hm0
  refine hfin.subset fun w hw => ?_
  obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃) w.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) AlgebraicIntegers₃)]
      exact bot_le)
  let v : QPlace := ⟨Q, hQ⟩
  have hv : pl v = w := IsDedekindDomain.HeightOneSpectrum.ext ((hpl v).trans hQw)
  have hlt : v.char < M := by
    by_contra hge
    exact hw (hv ▸ hsub (hM _ (not_lt.1 hge)))
  have hmem : ((v.char : ℕ) : 𝓞 K) ∈ w.asIdeal := by
    rw [← hv, hpl, Ideal.mem_comap, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact ringChar.Nat.cast_ringChar)
  have h0 : v.char ≠ 0 := by
    intro h0
    have hn : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem _
    rw [← hv, hpl, Ideal.mem_comap, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast,
      ringChar.spec, show ringChar (AlgebraicIntegers₃ ⧸ v.ideal) = 0 from h0, zero_dvd_iff] at hn
    exact (Ideal.absNorm_ne_zero_iff _).2 (Ideal.finiteQuotientOfFreeOfNeBot _ (pl v).ne_bot)
      ((congrArg Ideal.absNorm (hpl v)).trans hn)
  exact Set.mem_biUnion (Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero h0, hlt⟩) (Ideal.dvd_span_singleton.2 hmem)

theorem det_roots {n : ℕ} (A : LocalCorrespondence.Mat n) {c : ℂ} (hc : c ≠ 0) :
    (1 - c • A).det = (A.charpoly.roots.map fun r => 1 - c * r).prod := by
  have hs := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have hd : A.charpoly.roots.card = n := by
    rw [(IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [show (1 : LocalCorrespondence.Mat n) - c • A = c • (Matrix.scalar (Fin n) c⁻¹ - A) by
    rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul, mul_inv_cancel₀ hc, one_smul],
    Matrix.det_smul, ← Matrix.eval_charpoly, Fintype.card_fin]
  conv_lhs => rw [hs]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, show c ^ n = (A.charpoly.roots.map fun _ => c).prod by simp [hd],
    ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  simp [mul_sub, hc]

theorem roots_ofRoots (a : Multiset ℂ) : (ofRoots a).roots = (a.filter (· ≠ 0)).map (·⁻¹) := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons x s ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simpa [ofRoots_cons] using ih
    · have e : (1 : ℂ[X]) - C x * X = C (-x) * (X - C x⁻¹) := by
        rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hx, map_neg, map_neg, map_one]; ring
      rw [ofRoots_cons, Polynomial.roots_mul (mul_ne_zero (fun h => by simpa using congrArg (Polynomial.coeff · 0) h)
        (ofRoots_ne_zero s)), e, Polynomial.roots_C_mul _ (neg_ne_zero.2 hx), Polynomial.roots_X_sub_C, ih,
        Multiset.filter_cons_of_pos (p := fun z : ℂ => z ≠ 0) _ hx]
      simp

theorem ofRoots_inj {a b : Multiset ℂ} (h : ofRoots a = ofRoots b) : a.filter (· ≠ 0) = b.filter (· ≠ 0) := by
  have e := congrArg (fun p : ℂ[X] => p.roots.map (·⁻¹)) h
  simpa [roots_ofRoots, Multiset.map_map] using e

theorem euler_sat {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hSL : AutomorphicRepresentation.SatLink) (hLW : LocWell) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {π : Form} (A : CompletedLFunctionResults.Aux π.K) (hT : IsOverTotallyComplexField π) {ρ : AutomorphicRepresentation.Rep π.K π.f.n} {φ : AutomorphicRepresentation.Fam π.K π.f.n} (hR : IsRepOf r π ρ φ) :
    ∀ᶠ w in cofinite, ∃ b, ρ.HasSatakeParameters w b ∧ (0 : ℂ) ∉ b ∧ ‖b.prod‖ = 1 ∧
      π.euler w = ofRoots (b.map (· * ((LocalCorrespondence.lf w).q : ℂ) ^ (-(π.x : ℂ)))) := by
  have hphi : RamanujanSelberg.IsCuspForm π.f.φ := π.f.cusp
  filter_upwards [hR.sat] with w ⟨b, hb, hρ⟩
  obtain ⟨hu, hroots⟩ := hSL a ε r hL π.K π.f.n ρ φ hR.par.1 w
  let M : LocalCorrespondence.Mat π.f.n := (φ.fin w).ρ (A.Φ w)
  have hb' : M.charpoly.roots = b := hroots b hρ _ (A.frob w)
  have hU : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 ((Group.isUnit (A.Φ w)).map (φ.fin w).ρ)
  have h0 : (0 : ℂ) ∉ b := fun h => by
    rw [← hb', Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot] at h
    have h1 := Matrix.det_eq_sign_charpoly_coeff M
    rw [Polynomial.coeff_zero_eq_eval_zero, h, mul_zero] at h1
    exact hU.ne_zero h1
  refine ⟨b, hρ, h0, ArtinGaloisProofs.IsobaricFromComparison.norm_prod hphi hb, ?_⟩
  have hq : (1 : ℕ) < (LocalCorrespondence.lf w).q := NumberField.HeightOneSpectrum.one_lt_absNorm w
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun k : ℕ => (((LocalCorrespondence.lf w).q : ℂ) ^ (-(k : ℂ)))) ?_))
  · rintro _ ⟨k, rfl⟩
    obtain ⟨V, -, Φ, hV, -, hΦ', -, -, he, -, -⟩ := hLW.1 π w hT
    show Polynomial.eval _ (π.euler w) = Polynomial.eval _ _
    rw [he, inverse_LFactor_eq_of_iso_of_deg ((hR.fin w V).1 hV) hΦ' (A.frob w), ArtinGaloisProofs.FunctionalEquationGammaDivision.inverse_lFactor_unramified_eq_det _ (hu.2 ⟨b, hρ⟩)]
    show (1 - ((LocalCorrespondence.lf w).q : ℂ) ^ (-((k : ℂ) + π.x)) • M).det = _
    rw [det_roots _ ((Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 (zero_lt_one.trans hq).ne')))), hb', ofRoots, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by omega))]
    ring
  · intro i j e
    simp only [Complex.cpow_neg, inv_inj, Complex.cpow_natCast] at e
    exact Nat.pow_right_injective hq (Nat.cast_injective (R := ℂ) (by simpa using e))

variable {F : Type} [Field F] [NumberField F]

theorem dual_key (hDL : DualLoc) (hG : WeilDeligneDictionary.Operations) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n n' : ℕ} {ρ : AutomorphicRepresentation.Rep F n} {ρ' : AutomorphicRepresentation.Rep F n'} {φ χ : AutomorphicRepresentation.Fam F n} {φ' : AutomorphicRepresentation.Fam F n'} (x x' : ℝ) (hn : 0 < n)
    (hc : ρ.Cuspidal) (hc' : ρ'.Cuspidal) (hu : ρ.Unitary) (hu' : ρ'.Unitary) (hr : ρ.Rec r φ) (hr' : ρ'.Rec r φ')
    (hχ : ∀ v, (φ.fin v).IsDual (χ.fin v))
    (h : ∀ᶠ v in cofinite, ∃ b b', ρ.HasSatakeParameters v b ∧ ρ'.HasSatakeParameters v b' ∧ ‖b.prod‖ = 1 ∧ ‖b'.prod‖ = 1 ∧
      b'.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(x' : ℂ))) = (b.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(x : ℂ)))).map (·⁻¹)) :
    x' = -x ∧ ∀ v (Φ : (LocalCorrespondence.lf v).W), LocalCorrespondence.LF.deg Φ = -1 → ∀ s, (φ'.fin v).WeilDeligneLFactorInv Φ s = (χ.fin v).WeilDeligneLFactorInv Φ s := by
  have : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F
  obtain ⟨v₀, b, b', hb, hb', p1, p2, e⟩ := h.exists
  have card : b'.card = b.card := by simpa using congrArg Multiset.card e
  obtain rfl : n' = n := by rw [← hb.1, ← hb'.1, card]
  have hx : x' = -x := by
    have hq : (1 : ℝ) < (LocalCorrespondence.lf v₀).q := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v₀
    have e1 := congrArg (fun m : Multiset ℂ => ‖m.prod‖) e
    rw [show ((b.map (· * ((LocalCorrespondence.lf v₀).q : ℂ) ^ (-(x : ℂ)))).map (·⁻¹)).prod = ((b.map (· * ((LocalCorrespondence.lf v₀).q : ℂ) ^ (-(x : ℂ)))).prod)⁻¹ from (Multiset.prod_map_inv (f := id)).trans (by rw [Multiset.map_id])] at e1
    simp only [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const',
      Multiset.prod_replicate, norm_inv, norm_mul, p1, p2, one_mul, norm_pow, card] at e1
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast zero_lt_one.trans hq),
      Complex.norm_natCast_cpow_of_pos (by exact_mod_cast zero_lt_one.trans hq), ← inv_pow,
      ← Real.rpow_neg (by linarith), pow_left_inj₀ (by positivity) (by positivity) (by rw [hb.1]; omega),
      Real.rpow_right_inj (by linarith) (ne_of_gt hq)] at e1
    simp at e1
    linarith
  refine ⟨hx, fun v Φ hΦ s => ?_⟩
  have hd := hDL a ε r hL F _ ρ ρ' φ φ' hc hc' hu hu' hr hr' (h.mono fun u hu2 => ?_) v
  · exact inverse_LFactor_eq_of_iso_of_deg (dual_unique hG hd (hχ v)) hΦ hΦ s
  · obtain ⟨b, b', h1, h2, -, -, e⟩ := hu2
    refine ⟨b, h1, ?_⟩
    have hq : ((LocalCorrespondence.lf u).q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm u)).ne'
    have e2 := congrArg (fun m : Multiset ℂ => m.map (· * ((LocalCorrespondence.lf u).q : ℂ) ^ (x' : ℂ))) e
    simp only [Multiset.map_map, Function.comp_def, mul_assoc, ← Complex.cpow_add _ _ hq, neg_add_cancel,
      Complex.cpow_zero, mul_one, Multiset.map_id'] at e2
    have e3 : b' = b.map (·⁻¹) := by
      rw [e2]
      refine Multiset.map_congr rfl fun z _ => ?_
      rw [hx, mul_inv, ← Complex.cpow_neg, mul_assoc, ← Complex.cpow_add _ _ hq]
      simp
    rwa [e3] at h2

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂

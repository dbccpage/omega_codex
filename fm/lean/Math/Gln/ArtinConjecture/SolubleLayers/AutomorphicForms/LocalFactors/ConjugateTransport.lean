import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.InvarianceOfFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
noncomputable section
namespace ArtinSoluble.X.D10
open Z Form FC Filter ArtinGalois.ZZ
open LocalCorrespondence (WD lf IsLocalLanglandsData)
open LocalCorrespondence.LF (deg)
namespace FactorInvariance
variable {K : IntermediateField ℚ Qb} [NumberField K] {n m : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem strong_multiplicity_one_of_lFactor (L : IsLocalLanglandsData a ε r) {P : AutomorphicRepresentationsGL.Cusp K (Fin n)} {Q : AutomorphicRepresentationsGL.Cusp K (Fin m)} (pos : 0 < n) (uP : P.Unitary) (uQ : Q.Unitary) (z : ℝ)
    (h : ∀ᶠ w in cofinite, ∀ Φ, deg Φ = -1 → ∀ s, (r _ _ (TwistParameter.irr P w)).WeilDeligneLFactorInv Φ (s + z) = (r _ _ (TwistParameter.irr Q w)).WeilDeligneLFactorInv Φ s) : z = 0 ∧ n = m ∧ HEq P Q := by
  replace h : ∀ᶠ w in cofinite, ∀ Φ, deg Φ = -1 → ∀ t : ℂ, LinearMap.det (1 - (t * ((lf w).q : ℂ) ^ (-z : ℂ)) • FC.frob (r _ _ (TwistParameter.irr P w)) Φ) =
      LinearMap.det (1 - t • FC.frob (r _ _ (TwistParameter.irr Q w)) Φ) := h.mono fun w h Φ d t => by
    obtain rfl | t0 := eq_or_ne t 0
    · simp only [zero_mul, zero_smul, sub_zero, map_one]
    obtain ⟨s, rfl⟩ := exists_cpow (one_lt_q (lf w)) t0
    rw [← Complex.cpow_add _ _ (q_ne _), ← neg_add, ← linv_eq_det_one_sub_frobenius, ← linv_eq_det_one_sub_frobenius, h Φ d]
  obtain rfl : z = 0 := by
    obtain ⟨rfl, e⟩ := TwistParameter.eq_of_eulerFactor_eventually_eq (P.tw (.abs K z)) L Q pos <| h.mono fun w h Φ d t => by
      obtain ⟨X, hN, hX⟩ := TwistParameter.tw P w L (.abs K z)
      have e (u) : ((AutomorphicRepresentationsGL.Hecke.abs K z).loc w (a (lf w) u) : ℂ) = (((lf w).q ^ deg u : ℝ) : ℂ) ^ (z : ℂ) := by
        rw [← (L.1 _).2.1 u]; rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; exact congrArg (fun t : ℝ => (t : ℂ) ^ (z : ℂ)) (AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion ..)
      rw [det_tw X hN hX (fun u k => by rw [e, k]; simp) rfl, ← h Φ d, e, d, zpow_neg_one, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _),
        Complex.cpow_neg, Complex.ofReal_natCast]
    obtain rfl := eq_of_heq e
    obtain ⟨⟨s, s0, c⟩, t, t0, c'⟩ := And.intro uP uQ
    rw [AutomorphicRepresentationsGL.Cusp.cen_unique _ c' (P.cen_twAbs z c)] at t0
    simpa [s0, pos.ne', (AutomorphicRepresentationsGL.dK_pos (K := K)).ne'] using t0
  exact ⟨rfl, TwistParameter.eq_of_eulerFactor_eventually_eq P L Q pos (by simpa only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one] using h)⟩

theorem transport (L : IsLocalLanglandsData a ε r) (π : Form) (σ : K ≃+* π.K) : ∃ (n : ℕ) (Q : AutomorphicRepresentationsGL.Cusp K (Fin n)), n = π.N ∧ Q.Unitary ∧
    (∀ τ, Q.inf τ = (π.weights (τ.comp σ.symm.toRingHom)).val.map fun k : ℤ => (k : ℂ) - π.x) ∧
    ∀ {v w}, AutomorphicRepresentationsGL.Over σ v w → ∃ d, Fac ε (r _ _ (TwistParameter.irr Q v)) d ∧ Spec π w d := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨Q, cj, -⟩ := (AutomorphicRepresentationsGL.conj K π.K σ _).2 P
  have e := (AutomorphicRepresentationsGL.isConj_iff σ).1 cj
  refine ⟨_, Q, rfl, RamanujanSelberg.CompletionIsometryTransport.unit_tr σ hP.unitary e, fun τ => ?_, fun {v w} o => ?_⟩
  · rw [← hP.inf, ← RamanujanSelberg.CompletionIsometryTransport.inf_tr σ e]; congr 1; ext; simp
  obtain ⟨c, iso, ec, loc⟩ := LocalHarmonicAnalysis.locAll.2.2.2 K π.K σ _ Q P v w cj o
  obtain ⟨j, hj⟩ := (LocalHarmonicAnalysis.locAll.1 K _ Q v).2.2.1 _ loc
  obtain ⟨d, h, k⟩ := fac_equiv L o c iso.continuous ec (std w) (TwistParameter.irr Q v) (TwistParameter.irr P w) j.symm
    fun g y => j.symm_apply_eq.2 ((hj g _).trans (congrArg _ (j.apply_symm_apply y))).symm
  exact ⟨d, h, k.spec L hP⟩

theorem exists_equiv (π : Form) {g : GQ} {K : IntermediateField ℚ Qb} (h : ∀ x, g * x * g⁻¹ ∈ K.fixingSubgroup ↔ x ∈ π.G) :
    ∃ σ : K ≃+* π.K, ∀ y, g (σ y) = y := by
  have e (y) : g y ∈ K ↔ y ∈ π.K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, ← InfiniteGalois.fixedField_fixingSubgroup π.K, IntermediateField.mem_fixedField_iff,
      IntermediateField.mem_fixedField_iff, (MulAut.conj g).surjective.forall]
    exact forall_congr' fun x => imp_congr (h x) (by simp)
  exact ⟨(g.toRingEquiv.restrict π.K K fun y => (e y).symm).symm, fun y => g.apply_symm_apply y⟩

theorem lies {π π' : Form} {g : GQ} {σ : π'.K ≃+* π.K} (h : ∀ y, g (σ y) = y) (v : QPlace) : AutomorphicRepresentationsGL.Over σ (π'.pl (g • v)) (π.pl v) := fun y => by
  show algebraMap _ AlgebraicIntegers₃ y ∈ (g • v).ideal ↔ algebraMap _ AlgebraicIntegers₃ _ ∈ v.ideal
  rw [QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact iff_of_eq (congrArg _ (inv_smul_eq_iff.2 (Subtype.ext (h y).symm)))

theorem exists_conj (π : Form) (g) : ∃ π', π.IsConj g π' := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨K, f⟩ : ∃ K : IntermediateField ℚ Qb, ∀ x, g * x * g⁻¹ ∈ K.fixingSubgroup ↔ x ∈ π.G := ⟨π.K.map g.toAlgHom, by
    simp [Form.G, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]⟩
  obtain ⟨σ, e⟩ := exists_equiv π f
  have : NumberField K := .of_ringEquiv _ _ σ.symm
  obtain ⟨n, Q, rk, u, inf, H⟩ := transport L π σ
  have c := isCusp_ofCusp Q u (rk ▸ π.odd) π.x _ inf
  refine ⟨ofCusp Q u (rk ▸ π.odd) π.x _ inf, f, .of_forall fun v => ?_⟩
  obtain ⟨d, h, s⟩ := H (lies (π' := ofCusp Q u (rk ▸ π.odd) π.x _ inf) e v)
  exact (h.spec L c).euler_eq s rfl

theorem conj {π π' : Form} {g} (h : π.IsConj g π') : π'.x = π.x ∧ (∀ x, π'.wt x = π.wt (x * g)) ∧ π'.N = π.N ∧ ∀ v,
    π'.euler (π'.pl (g • v)) = π.euler (π.pl v) ∧ π'.gamma (π'.pl (g • v)) = π.gamma (π.pl v) ∧
    epsF π' (π'.pl (g • v)) = epsF π (π.pl v) ∧ (π'.Unr (g • v) ↔ π.Unr v) := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨σ, e⟩ := exists_equiv π h.field
  obtain ⟨n, Q, rk, u, inf, H⟩ := transport L π σ
  obtain ⟨P, hP⟩ := π'.exists_isCusp
  obtain ⟨ex, rfl, q⟩ := strong_multiplicity_one_of_lFactor L (rk ▸ π.f.pos) u hP.unitary (π.x - π'.x) <| by
    obtain ⟨n, h⟩ := PartialLFunctionIdentity.ae_iff.1 h.frob
    filter_upwards [(C.Zeta.finite_place_image π'.K ((Set.finite_Iio n).subset (Set.image_preimage_subset ..))).compl_mem_cofinite] with w big Φ hΦ s
    obtain ⟨v, rfl⟩ : ∃ v, π'.pl (g • v) = w := (C.Zeta.place_surjective_of_field π'.K).comp (MulAction.surjective g) w
    obtain ⟨d, ⟨U, U', Φ', ψ, i, -, hΦ', -, rfl⟩, sp⟩ := H (lies e v)
    obtain ⟨s, rfl⟩ := add_right_surjective (π'.x : ℂ) s
    rw [← ((TwistParameter.par_iff L hP).2 (iso_refl _)).euler_spec hΦ, h v (not_lt.1 fun l => big ⟨g • v, by simpa [QPlace.char_smul], rfl⟩), ArtinGaloisProofs.CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg i hΦ hΦ']
    exact .trans (congrArg _ (by simp)) (sp.euler s).symm
  obtain rfl := eq_of_heq q
  replace ex := (sub_eq_zero.1 ex).symm
  refine ⟨ex, fun x => ?_, rk, fun v => ?_⟩
  · have := (hP.inf _).symm.trans (inf (Qb.toC.comp ((x : Qb →+* Qb).comp (algebraMap π'.K Qb))))
    rw [ex] at this
    refine (Finset.val_injective (Multiset.map_injective (sub_left_injective.comp Int.cast_injective) this)).trans (congrArg π.weights (RingHom.ext fun y => ?_))
    exact congrArg (fun y => Qb.toC (x y)) ((e _).symm.trans (congrArg (fun y : π.K => g y) (σ.apply_symm_apply y)))
  obtain ⟨d, f, s⟩ := H (lies e v)
  have t := f.spec L hP
  exact ⟨t.euler_eq s ex, funext fun _ => by rw [s.gamma, t.gamma, ex], funext fun _ => by rw [s.eps, t.eps, ex], t.unr.trans s.unr.symm⟩

theorem natDegree_le (π : Form) (w) : (π.euler w).natDegree ≤ π.N := by
  obtain ⟨V, h⟩ := π.exists_isPar w
  obtain ⟨Φ, d⟩ := FC.exists_frob (lf w)
  have key {S : Type} [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S] (f : Module.End ℂ S) (c : ℂ) (H : Polynomial ℂ)
      (e : ∀ t, H.eval t = LinearMap.det (1 - (t * c) • f)) : H.natDegree ≤ Module.finrank ℂ S := by
    let b := Module.finBasis ℂ S
    refine le_trans (congrArg _ (Polynomial.funext fun t => ?_)).le ((Polynomial.natDegree_det_X_add_C_le (-c • LinearMap.toMatrix b b f) 1).trans (by simp))
    rw [e, ← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp [-Matrix.map_one, -map_add]; ring
  exact (key _ _ _ (h.eval_euler d)).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le)

theorem tendsto_place_cofinite₂ (π : Form) : Tendsto π.pl almostAll cofinite := le_cofinite_iff_eventually_ne.2 fun w => by
  obtain ⟨u, rfl⟩ : ∃ v, π.pl v = w := C.Zeta.place_surjective_of_field π.K w
  exact eventually_map.2 (((eventually_ne_atTop u.char).comap QPlace.char).mono fun v n e =>
    let ⟨g, _, e⟩ := PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e; n (by rw [← e, QPlace.char_smul]))

end FactorInvariance

open FactorInvariance in
theorem LocWellM_holds : LocWellM := by
  intro ⟨_, _, _, ⟨_, mono, _⟩, _⟩ lent link _
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  refine ⟨fun π w _ => ?_, natDegree_le, fun π _ => ?_, fun _ _ _ _ h => (FactorInvariance.conj h).2⟩
  · obtain ⟨V, h⟩ := π.exists_isPar w
    obtain ⟨V', du⟩ := exists_dual V
    obtain ⟨Φ, d⟩ := FC.exists_frob (lf w)
    obtain ⟨D, e⟩ := exists_measureData_of_isStdPsi (std w)
    have s := FactorInvariance.spec L h du d (e ▸ std w : IsStdPsi w D.ψ)
    obtain ⟨b, f, b0, k⟩ := (mono a ε r L _ D _ V Φ d).1
    refine ⟨V, V', Φ, h, du, d, ?_, natDegree_le π w, s.euler, fun _ => by rw [s.gamma, s.eps], b * (lf w).q ^ (-(f * π.x) : ℂ), f,
      mul_ne_zero b0 (Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))), fun t => ((s.eps t).trans (k _)).trans ?_⟩
    · rw [Polynomial.coeff_zero_eq_eval_zero, h.eval_euler d, zero_mul, zero_smul, sub_zero, map_one]
    rw [mul_add, neg_add_rev, Complex.cpow_add _ _ (q_ne _), mul_assoc]
  obtain ⟨ρ, φ, -, -, rc, sat, par⟩ := link a ε r L π
  exact ((tendsto_place_cofinite₂ π).eventually sat).mono fun v ⟨b, _, s⟩ => ⟨_, (par _ _).2 (iso_refl _), (lent.2.1.2.1.2.2.1 a ε r L _ _ ρ φ rc.1 _).1.2 ⟨b, s⟩⟩

end ArtinSoluble.X.D10

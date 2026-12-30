import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CentralFiniteOrder
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N : B.HDiv ka K} {φ φ' : Fam ka K k → Om}

theorem isLeftRightInvariantOfLevel_mul (a : IsLeftRightInvariantOfLevel ⊤ N φ) (b : IsLeftRightInvariantOfLevel ⊤ N φ') : IsLeftRightInvariantOfLevel ⊤ N (φ * φ') :=
  ⟨a.1, fun g hg γ hγ h hh => congrArg₂ (· * ·) (a.2 g hg γ hγ h hh) (b.2 g hg γ hγ h hh)⟩

theorem degreeClassIntegral_integralCosetSum_adjoint (ha : MassHeckeAdjoint) (g0 : G0) (fs : CuspFormsFiniteSupport) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (au : IsLeftRightInvariantOfLevel ⊤ N φ) (h' : IsCuspFormWithoutCentralCharacter N φ') {V : P ka K} (hV : N V = 0) {t : Kˣ} (ht : B.IsUnif V (t : K)) (n : ℕ) (d : ℤ) (c : Om)
    (f1 : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out n}.Finite) (f2 : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out⁻¹ n}.Finite)
    (hc : ∀ g, IsAdelicFamily g → hk (Lo.IntegralGeneralLinearSubgroup V.1 k) {y | Lo.Len V.1 t y n}⁻¹ (fun x => φ (g * PlaceInclusionGL k V x)) 1 = c * φ g) :
    DegreeClassIntegral N d (IntegralCosetSum V t n φ' * φ) = c * DegreeClassIntegral N (d + n * V.deg) (φ' * φ) := by
  have := fr.2.2.1
  obtain ⟨g1, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, gS, gI⟩ := gN N au.1
  have b1 := length_set_biInvariant (k := k) (V := V) (t := t) (n := n)
  have b2 : ∀ y ∈ {y | Lo.Len V.1 t y n}⁻¹, ∀ h ∈ Lo.IntegralGeneralLinearSubgroup V.1 k, h * y ∈ {y | Lo.Len V.1 t y n}⁻¹ ∧ y * h ∈ {y | Lo.Len V.1 t y n}⁻¹ := fun y hy h hh => by
    simpa only [Set.mem_inv, mul_inv_rev] using (b1 _ hy _ (inv_mem hh)).symm
  have i1 := (gI (d + n * V.deg) φ' (isC0_au_top h')).1
  have i2 := (gI d φ au).1
  have H := (ha _ Om (cG ka ⊤) (AdelicCongruenceSubgroup k N) (LocalSetAtPlace (AdelicCongruenceSubgroup k N) V {y | Lo.Len V.1 t y n}⁻¹) _ _ (mul_mem_localSetAtPlace gJ b2)
    (by rw [localSetAtPlace_inv, inv_inv]; exact (finite_cosets_localSetAtPlace gJ b2 hV f2).union (finite_cosets_localSetAtPlace gJ b1 hV f1))
    ⟨i1, (finite_doubleCosets_cuspForm_support_of_degree fs fr gJ _).subset fun x hx => have a := ite_ne_right_iff.1 hx; ⟨a.1.1, a.1.2, φ', h', a.2⟩,
      fun g hg => (gS g (ite_ne_right_iff.1 hg).1.1).1⟩ i2).2
  rw [localSetAtPlace_inv, inv_inv] at H
  rw [(gI _ _ (isLeftRightInvariantOfLevel_mul (isC0_au_top (cuspidal_hecke_at_place h' hV t n f1)) au)).2, (gI _ _ (isLeftRightInvariantOfLevel_mul (isC0_au_top h') au)).2]
  refine Eq.trans (congrArg _ (funext fun g => ?_)) (H.symm.trans ?_)
  · rw [Pi.mul_apply, hk_localSetAtPlace_eq_local_hk gJ b1 hV i1, cut, cut]
    split_ifs with a
    · rw [Pi.mul_apply, integralCosetSum_eq_local]
      congr 1
      refine finsum_congr fun c => finsum_congr fun hc => (if_pos ⟨adelic_mul a.1 (isAdelicFamily_placeInclusionGL _), ?_⟩).symm
      rw [one_mul]; exact isDeg_mul_add₂ a.2 (isDeg_placeInclusionGL ht hc.2)
    · exact (mul_zero _).symm
  · rw [ms, ms, mul_finsum]
    refine finsum_congr fun x => ?_
    rw [← mul_div_assoc, Pi.mul_apply, hk_localSetAtPlace_eq_local_hk gJ b2 hV i2, cut, cut]
    split_ifs with a
    · rw [Pi.mul_apply, mul_left_comm, ← hc _ a.1]
      congr 2
      refine finsum_congr fun c => finsum_congr fun hc => if_pos ⟨adelic_mul a.1 (isAdelicFamily_placeInclusionGL _), ?_⟩
      have := (g1 _ _ a.1 (isAdelicFamily_placeInclusionGL _)).2.2 _ _ a.2 (isDeg_placeInclusionGL ht hc.2)
      rwa [map_inv, inv_inv, add_sub_cancel_right, ← one_mul c.out] at this
    · rw [zero_mul, mul_zero]

theorem twist_lemma_of_parts : LocalZetaHeckeIdentity → DoubleCosetMass.MassHeckeAdjoint → T3 → G0 → G1 → CuspFormsFiniteSupport → Lo.ZMu → CuspFormTwistsAndAdjoints := by
  intro zt ha _ g0 g1 fs zm ka K Om _ _ _ _ gen K0 om ψ k fr sq N φ φ' V A hsq au hV hE
  have lf : ∀ t : Kˣ, B.IsUnif V (t : K) → (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1) ∧ 1 ≤ V.deg ∧ ∃ ψ' : AddChar K Om, Lo.Fr V.1 t ψ' := fun t ht => by
    obtain ⟨a, ψ', b, -⟩ := (g1 ka K Om gen K0 om ψ k fr).1 V t ht
    have := b.1
    refine ⟨by rw [a, ← pow_mul, mul_comm, pow_mul, hsq, Nat.cast_pow], Nat.pos_of_ne_zero fun e => ?_, ψ', b⟩
    exact (Finite.one_lt_card (α := Lo.κ V.1)).ne' (by rw [a, e, pow_zero])
  have t0 : ∀ t, B.IsUnif V t → t ≠ 0 := fun t ht e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
  have ce : ∀ t : Kˣ, B.IsUnif V (t : K) → ∀ g, IsAdelicFamily g → φ (g * PlaceInclusionGL k V (Lo.pw t 1)) = A.prod * φ g := fun t ht g hg => by
    obtain ⟨hr, -, ψ', lo⟩ := lf t ht
    simpa only [one_mul, map_one, mul_one] using hecke_eigen_mul_central_uniformizer zt lo (rightInvariant_comp_placeInclusionGL au hV hg) hE.1 hr (local_hecke_eigen_at_place hE ht hg) 1
  have ex : ∀ n, (sq ^ V.deg) ^ ((k - 1) * n) = sq ^ ((k - 1) * V.deg * n) := fun n => by rw [← pow_mul, ← mul_assoc, mul_comm V.deg]
  obtain ⟨p, hp⟩ := fr.2.2.2.2.1.2.2.1 V
  lift p to Kˣ using (t0 p hp).isUnit
  obtain ⟨hr, dV, ψ', lo⟩ := lf p hp
  refine ⟨fun c hc => ⟨by simpa using hE.1, fun n t ht g hg => ?_⟩, fun A' ⟨g, hg, h0⟩ hE' => ?_, fun t ht => ⟨ce t ht, fun n d h' h0 => ?_⟩,
    fun h ho => ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2⟩, fun h0 => ⟨by simpa using hE.1, fun n t ht g hg => ?_⟩⟩
  · obtain ⟨g1, -, -⟩ := g0 ka K Om gen K0 om ψ k fr
    have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
    have := congrArg (c ^ (dg g + n * V.deg) * ·) (hE.2 n t ht g hg)
    simp only [mul_finsum, finsum_eq_if, mul_ite, mul_zero] at this ⊢
    refine (finsum_congr fun x => if_ctx_congr Iff.rfl (fun hx => ?_) fun _ => rfl).trans (this.trans ?_)
    · have a := adelic_mul hg (isAdelicFamily_placeInclusionGL (V := V) x.out)
      exact congrArg (c ^ · * _) ((g1 _ _ a a).2.1.unique (sp _ a) (isDeg_mul_add₂ (sp g hg) (isDeg_placeInclusionGL ht hx.2)))
    · rw [hC_map_mul, zpow_add₀ hc, ← Nat.cast_mul, zpow_natCast]; ring
  · exact satake_params_unique_of_ne_zero zt lo (rightInvariant_comp_placeInclusionGL au hV hg) hE.1 hr (local_hecke_eigen_at_place hE hp hg) hE'.1 (local_hecke_eigen_at_place hE' hp hg) (by simpa using h0)
  · obtain ⟨-, -, ψ', lo⟩ := lf t ht
    obtain ⟨f1, f2⟩ := finite_cosets_length_and_inv_length (k := k) zm lo n
    refine ⟨cuspidal_hecke_at_place h' hV t n f1, degreeClassIntegral_integralCosetSum_adjoint ha g0 fs fr au h' hV ht n d _ f1 f2 fun g hg => ?_⟩
    rw [hecke_eigen_inv_doubleCoset zt lo (rightInvariant_comp_placeInclusionGL au hV hg) hE.1 hr (local_hecke_eigen_at_place hE ht hg) h0, ex, map_one, mul_one]
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨1, le_rfl, fun g z _ _ _ => congrArg φ (Subsingleton.elim _ _)⟩
    obtain ⟨o, ho, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 ho
    have cz : PlaceInclusionGL k V (Lo.pw p 1) ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun g => funext fun W => by
      by_cases e : W = V
      · subst e; simpa using (pw_one_mul_comm _).symm
      · simp [e]
    refine exists_central_pow_invariant g0 fs fr h (adelic_pow (isAdelicFamily_placeInclusionGL _) o) (pow_mem cz o) (Nat.mul_pos (Nat.mul_pos hk ho) dV) ?_ fun g hg => ?_
    · rw [← map_pow, Nat.cast_mul]
      refine isDeg_placeInclusionGL hp ?_
      rw [Units.val_pow_eq_pow_val, Matrix.det_pow, det_pw_eq_zpow_sum]; simp [pow_mul]
    · have : ∀ m : ℕ, φ (g * PlaceInclusionGL k V (Lo.pw p 1) ^ m) = A.prod ^ m * φ g := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ← mul_assoc, ce p hp _ (adelic_mul hg (adelic_pow (isAdelicFamily_placeInclusionGL _) m)), ih]; ring
      rw [← Subgroup.mem_center_iff.1 (pow_mem cz o), this, h1, one_mul]
  · lift t to Kˣ using (t0 t ht).isUnit
    obtain ⟨-, -, ψ', lo⟩ := lf t ht
    have a := adelic_dual hg
    have := hecke_eigen_comp_inverseTranspose zt lo (rightInvariant_comp_placeInclusionGL au hV a) hE.1 hr (local_hecke_eigen_at_place hE ht a) h0 n 1
    rw [ex, map_one, map_one, mul_one] at this
    refine (integralCosetSum_eq_local (φ := fun g => φ (dv g)) t n g).trans (Eq.trans ?_ this)
    simp only [dual_mul_placeInclusion]
end PadicSections.G.FunctionFieldLanglands.B2

import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.AdjointHeckeOperator
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {Γ J : Subgroup (Fam ka K k)} {N : B.HDiv ka K} {f φ : Fam ka K k → Om} {V : P ka K} {Y : Set (GL (Fin k) K)}

abbrev PlaceInclusionGL (k : ℕ) (V : P ka K) : GL (Fin k) K →* Fam ka K k := MonoidHom.mulSingle (fun _ => GL (Fin k) K) V

theorem kn_placeInclusionGL_iff_cong (x) : IsInPrincipalCongruenceLevel N (PlaceInclusionGL k V x) ↔ Cong V (N V) x := by
  refine ⟨fun h => by simpa using h V, fun h W => ?_⟩
  by_cases e : W = V
  · subst e; simpa using h
  · simpa [e] using cong_one₂ W _

theorem kn_placeInclusionGL_iff_mem_Kg (hV : N V = 0) (x) : IsInPrincipalCongruenceLevel N (PlaceInclusionGL k V x) ↔ x ∈ Lo.IntegralGeneralLinearSubgroup V.1 k :=
  (kn_placeInclusionGL_iff_cong x).trans ⟨fun h => h.1, fun h => hV ▸ cong_zero_of_mem_Kx h⟩

theorem isAdelicFamily_placeInclusionGL (x) : IsAdelicFamily (PlaceInclusionGL k V x) := (Set.finite_singleton V).subset fun W hW => by_contra fun e => hW (by
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne e]; exact one_mem _)

theorem isDeg_placeInclusionGL {t : K} (ht : B.IsUnif V t) {x : GL (Fin k) K} {n : ℕ} (h : V.1.valuation x.val.det = V.1.valuation t ^ n) :
    IsDeg (PlaceInclusionGL k V x) (n * V.deg) := by
  refine ⟨Finsupp.single V n, deg_single V n, fun W t' ht' => ?_⟩
  by_cases e : W = V
  · subst e; simpa [valuation_eq_of_isUniformizer₃ ht ht'] using h
  · simp [e]

variable (J V Y) in
def LocalSetAtPlace : Set (Fam ka K k) := {y | y V ∈ Y ∧ ∀ W, W ≠ V → PlaceInclusionGL k W (y W) ∈ J}

theorem localSetAtPlace_inv : (LocalSetAtPlace J V Y)⁻¹ = LocalSetAtPlace J V Y⁻¹ := Set.ext fun y => and_congr Iff.rfl (forall₂_congr fun W h => by
  rw [Pi.inv_apply, map_inv, inv_mem_iff])

section
variable (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hY : ∀ y ∈ Y, ∀ h ∈ Lo.IntegralGeneralLinearSubgroup V.1 k, h * y ∈ Y ∧ y * h ∈ Y)
include gJ hY
theorem mul_mem_localSetAtPlace : ∀ y ∈ LocalSetAtPlace J V Y, ∀ h ∈ J, h * y ∈ LocalSetAtPlace J V Y ∧ y * h ∈ LocalSetAtPlace J V Y := fun y hy h hh => by
  replace hh := (gJ h).1 hh
  refine ⟨⟨(hY _ hy.1 _ (hh V).1).1, fun W e => ?_⟩, (hY _ hy.1 _ (hh V).1).2, fun W e => ?_⟩ <;>
    rw [Pi.mul_apply, map_mul]
  exacts [mul_mem ((gJ _).2 ((kn_placeInclusionGL_iff_cong _).2 (hh W))) (hy.2 W e), mul_mem (hy.2 W e) ((gJ _).2 ((kn_placeInclusionGL_iff_cong _).2 (hh W)))]

theorem mem_localSetAtPlace_iff (y) : y ∈ LocalSetAtPlace J V Y ↔ ∃ x ∈ Y, (1 * PlaceInclusionGL k V x)⁻¹ * y ∈ J := by
  refine ⟨fun h => ⟨_, h.1, (gJ _).2 fun W => ?_⟩, fun ⟨x, hx, h⟩ => ?_⟩
  · by_cases e : W = V
    · subst e; simpa using cong_one₂ W _
    · simpa [e] using (kn_placeInclusionGL_iff_cong _).1 ((gJ _).1 (h.2 W e))
  · have := (mul_mem_localSetAtPlace gJ hY (PlaceInclusionGL k V x) ⟨by simpa using hx, fun W e => by simp [e]⟩ _ h).2
    rwa [one_mul, mul_inv_cancel_left] at this

theorem hk_localSetAtPlace_eq_local_hk (hV : N V = 0) (hf : IsBiInvariant₂ Γ J f) (g) :
    hk J (LocalSetAtPlace J V Y) f g = hk (Lo.IntegralGeneralLinearSubgroup V.1 k) Y (fun x => f (g * PlaceInclusionGL k V x)) 1 := by
  have := hecke_operator_comap _ _ (fun x => (gJ _).trans (kn_placeInclusionGL_iff_mem_Kg hV x)) 1 _ _ (fun y hy h hh => (hY y hy h hh).2) (mem_localSetAtPlace_iff gJ hY) f hf g 1
  rwa [inv_one, mul_one, map_one, mul_one] at this

theorem finite_cosets_localSetAtPlace (hV : N V = 0) (h : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | c.out ∈ Y}.Finite) :
    {c : Fam ka K k ⧸ J | c.out ∈ LocalSetAtPlace J V Y}.Finite :=
  (bijOn_cosets_translate _ _ (fun x => (gJ _).trans (kn_placeInclusionGL_iff_mem_Kg hV x)) 1 _ _ (fun y hy h hh => (hY y hy h hh).2) (mem_localSetAtPlace_iff gJ hY)).finite_iff_finite.1 h
end

theorem rightInvariant_comp_placeInclusionGL (au : IsLeftRightInvariantOfLevel ⊤ N φ) (hV : N V = 0) {g} (hg : IsAdelicFamily g) : Lo.IsRightIntegralInvariant₄ V.1 fun x => φ (g * PlaceInclusionGL k V x) := fun x h hh => by
  have := au.2 _ (adelic_mul hg (isAdelicFamily_placeInclusionGL (V := V) x)) 1 trivial _ ((kn_placeInclusionGL_iff_mem_Kg hV h).2 hh)
  rwa [show (cst 1 : Fam ka K k) = 1 from rfl, one_mul, mul_assoc, ← map_mul] at this

theorem zn_eq_zg_placeInclusionGL (t : Kˣ) (n : ℕ) (g x) : Lo.Zn V.1 t n (fun x => φ (g * PlaceInclusionGL k V x)) x = IntegralCosetSum V t n φ (g * PlaceInclusionGL k V x) := by
  simp only [Lo.Zn, map_mul, ← mul_assoc]; rfl

theorem integralCosetSum_eq_local (t : Kˣ) (n : ℕ) (g) : IntegralCosetSum V t n φ g = Lo.Zn V.1 t n (fun x => φ (g * PlaceInclusionGL k V x)) 1 := by
  rw [zn_eq_zg_placeInclusionGL, map_one, mul_one]

theorem local_hecke_eigen_at_place {sq : Om} {A} (h : EigAt sq φ V A) {t : Kˣ} (ht : B.IsUnif V (t : K)) {g} (hg : IsAdelicFamily g) (n x) :
    Lo.Zn V.1 t n (fun x => φ (g * PlaceInclusionGL k V x)) x = (sq ^ V.deg) ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC A n * φ (g * PlaceInclusionGL k V x) := by
  rw [zn_eq_zg_placeInclusionGL, ← pow_mul, ← mul_assoc V.deg, mul_comm V.deg]
  exact h.2 n t ht _ (adelic_mul hg (isAdelicFamily_placeInclusionGL x))

theorem dv_apply_eq_inverseTransposeHom (g : Fam ka K k) (W) : dv g W = InverseTransposeHom (g W) := by
  rw [dv, gl, dif_pos (by rw [Matrix.det_transpose]; exact (g W)⁻¹.det_ne_zero)]
  exact Units.ext rfl

theorem dual_mul_placeInclusion (g : Fam ka K k) (x) : dv (g * PlaceInclusionGL k V x) = dv g * PlaceInclusionGL k V (InverseTransposeHom x) := by
  funext W
  rw [Pi.mul_apply, dv_apply_eq_inverseTransposeHom, dv_apply_eq_inverseTransposeHom, Pi.mul_apply, map_mul]
  by_cases e : W = V
  · subst e; simp
  · simp [e]

theorem adelic_dual {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily (dv g) := Set.Finite.subset hg fun W hW H => hW (by
  rw [dv_apply_eq_inverseTransposeHom]; exact (inverseTransposeHom_mem_Kg_iff (O := W.1) _).2 H)

theorem isC0_au_top (h : IsCuspFormWithoutCentralCharacter N φ) : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨h.1, fun g hg γ _ x hx => by
  rw [mul_assoc, h.2.1 _ (adelic_mul hg (ad_of_forall_mem_Kx fun V => (hx V).1)), h.2.2.1 _ _ hg hx]⟩

theorem length_set_biInvariant {t : Kˣ} {n : ℕ} : ∀ y ∈ {y | Lo.Len V.1 t y n}, ∀ h ∈ Lo.IntegralGeneralLinearSubgroup V.1 k, h * y ∈ {y | Lo.Len V.1 t y n} ∧ y * h ∈ {y | Lo.Len V.1 t y n} :=
  fun y hy h hh => ⟨by simpa using (len_K hh (one_mem _)).2 hy, by simpa using (len_K (one_mem _) hh).2 hy⟩

theorem cuspidal_hecke_at_place (h : IsCuspFormWithoutCentralCharacter N φ) (hV : N V = 0) (t : Kˣ) (n : ℕ) (hf : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | Lo.Len V.1 t c.out n}.Finite) :
    IsCuspFormWithoutCentralCharacter N (IntegralCosetSum V t n φ) := by
  have s : ∀ g, IntegralCosetSum V t n φ g = ∑ c ∈ hf.toFinset, φ (g * PlaceInclusionGL k V c.out) := fun g => finsum_mem_eq_finite_toFinset_sum _ hf
  refine ⟨h.1, fun g hg γ => ?_, fun g x hg hx => ?_, fun j a b g hg => ?_⟩
  · rw [s, s]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc, h.2.1 _ (adelic_mul hg (isAdelicFamily_placeInclusionGL _))]
  · have := hecke_operator_invariant (length_set_biInvariant (t := t) (n := n)) (iv_bot_Kg_of_rk (rightInvariant_comp_placeInclusionGL (isC0_au_top h) hV hg)) 1 1 (one_mem _) _ (hx V).1
    rw [integralCosetSum_eq_local t n g]
    refine Eq.trans ?_ ((zn_eq_zg_placeInclusionGL t n g _).symm.trans this)
    rw [s, s]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← h.2.2.1 _ (Function.update x V 1) (adelic_mul (adelic_mul hg (isAdelicFamily_placeInclusionGL _)) (isAdelicFamily_placeInclusionGL _)) fun W => ?_]
    · congr 1
      funext W
      by_cases e : W = V
      · subst e; simp
      · simp [e]
    · by_cases e : W = V
      · subst e; simpa using cong_one₂ W _
      · simpa [e] using hx W
  · choose D hD using fun c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k => h.2.2.2 j a b _ (adelic_mul hg (isAdelicFamily_placeInclusionGL (V := V) c.out))
    obtain ⟨E, hE⟩ := (hf.toFinset.image D).bddBelow
    refine ⟨E, fun D' hD' R hR nu hn => ?_⟩
    simp only [s, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c hc => hD c D' (hD'.trans (hE (Finset.mem_coe.2 (Finset.mem_image_of_mem D hc)))) R hR nu hn

theorem finite_doubleCosets_cuspForm_support_of_degree (fs : CuspFormsFiniteSupport) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (d : ℤ) :
    {c : DoubleCosetQuotient₃ (cG ka ⊤) J | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ (Quot.out c) ≠ 0}.Finite := by
  refine finite_quot_out_congr ?_ (fun g => IsAdelicFamily g ∧ IsDeg g d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0) (fs ka K Om gen K0 om ψ k fr N d)
  funext g g'
  refine propext ⟨fun ⟨γ, h, hh, q⟩ => ⟨_, (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩, h, (gJ h).2 hh, q⟩, fun ⟨x, hx, h, hh, q⟩ => ?_⟩
  obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
  exact ⟨γ, h, (gJ h).1 hh, q⟩
end PadicSections.G.FunctionFieldLanglands.B2

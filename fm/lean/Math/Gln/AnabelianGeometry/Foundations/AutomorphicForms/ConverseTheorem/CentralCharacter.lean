import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CongruenceColumns
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CuspFormsGL1
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TwoSides
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerTranslate
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace CentralCharacter₂
open WhittakerUnfolding GoodLocalData B2 Approximation₂
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
def EigenTranslationSubgroup (Wh : Fam ka K k → Om) : Subgroup (Fam ka K k) where
  carrier := {z | IsAdelicFamily z ∧ ∃ c, c ≠ 0 ∧ ∀ g, IsAdelicFamily g → Wh (g * z) = c * Wh g}
  one_mem' := ⟨ad_K fun _ => one_mem _, 1, one_ne_zero, by simp⟩
  mul_mem' := fun ⟨a, c, c0, h⟩ ⟨b, c', c0', h'⟩ => ⟨ad_mul a b, c' * c, mul_ne_zero c0' c0, fun g hg => by rw [← mul_assoc, h' _ (ad_mul hg a), h g hg, mul_assoc]⟩
  inv_mem' := fun ⟨a, c, c0, h⟩ => ⟨ad_inv a, c⁻¹, inv_ne_zero c0, fun g hg => by
    rw [eq_inv_mul_iff_mul_eq₀ c0, ← h _ (ad_mul hg (ad_inv a)), inv_mul_cancel_right]⟩
theorem cen_sc {z : Fam ka K k} (hz : z ∈ Subgroup.center _) (V) : ∃ c, z V = sc k c := by
  have : z V ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun g => congrFun (Subgroup.mem_center_iff.1 hz (cst g)) V
  rw [GeneralLinearGroup.center_eq_range_scalar] at this
  exact this.imp fun c e => e.symm
theorem nsmul_reducedDivisor_apply (S : Finset (P ka K)) (N : ℕ) (V) : (N • FunctionFieldLFunctionRoots.fD S) V = if V ∈ S then (N : ℤ) else 0 := by
  simp [FunctionFieldLFunctionRoots.fD, Finsupp.single_apply]
theorem isDivisibleByUniformizerPow_of_add {V : P ka K} {π : Kˣ} (hp : B.IsUnif V (π : K)) {x : K} {a b : ℕ} (h : Lo.IsDivisibleByUniformizerPow V.1 π x (a + b : ℕ)) : Lo.IsDivisibleByUniformizerPow V.1 π x a := by
  convert mul_mem h (((un_of_isUnif hp).zpow b).2 (Int.natCast_nonneg b)) using 1
  simp only [Lo.IsDivisibleByUniformizerPow, Nat.cast_add, zpow_add₀ π.ne_zero]
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ (zpow_ne_zero _ π.ne_zero)]
theorem satake_mul_character_apply (w : Sat ka K Om) (V) : w.mul (chS F.pi F.ch) V = (w V).map ((F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single V 1)) : Om) * ·) := by
  simp [Sat.mul, chS, mul_comm]
theorem WOk_mul_chS₂ (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {r} (h : HasRankAndHeckeDeterminant F r w) : HasRankAndHeckeDeterminant F r (w.mul (chS F.pi F.ch)) := by
  obtain ⟨N, dt, ⟨a1, a2, a3⟩, b⟩ := h
  obtain ⟨c1, c2, c3⟩ := hF.2.2.2.2.2.2.2.2.1
  refine ⟨N + 2 * F.m, F.ch ^ r * dt, ⟨c1.pow.mul a1, fun x hx => by simp [a2 x hx, c2 x hx], fun x h1 h2 => ?_⟩, fun V hV => ?_⟩
  · simp [a3 x h1 fun V hV => isDivisibleByUniformizerPow_of_add (hF.2.1 V) (h2 V hV), c3 x h1 fun V hV => isDivisibleByUniformizerPow_of_add (hF.2.1 V) (add_comm N _ ▸ h2 V hV)]
  · rw [satake_mul_character_apply, Multiset.prod_map_mul (f := fun _ => _) (g := fun x => x)]
    simp [chS, (b V hV).1, Multiset.singleton_inj.1 (b V hV).2]
variable (kf : CuspFormHypothesesConjunction) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh)
include h
theorem series_eq_of_eq_outside (s κ) {g g' : Fam ka K (k + 2)} (e : ∀ V ∉ F.T, g V = g' V) (y) : WhittakerCosetSum s Wh κ g y = WhittakerCosetSum s Wh κ g' y :=
  finsum_congr fun _ => congrArg (· * _) (sph_congr h fun V hV => by rw [e V hV])
include hF
omit h in
theorem series_mul_right_eq_mul (s κ) {g z : Fam ka K (k + 2)} (hg : IsAdelicFamily g) {c} (e : ∀ g, IsAdelicFamily g → Wh (g * z) = c * Wh g) : WhittakerCosetSum s Wh κ (g * z) 1 = c * WhittakerCosetSum s Wh κ g 1 := by
  have := hF.1.1
  rw [WhittakerCosetSum, WhittakerCosetSum, mul_finsum]
  refine finsum_congr fun a => ?_
  rw [← mul_assoc]
  exact congrArg (· * _) ((congrArg Wh (mul_assoc _ _ _).symm).trans (e _ (ad_mul (RayClassCharacters.ad_cst (FunctionFieldLFunctionRoots.base_holds ka K hF.1.2.1) (s * up (a.out⁻¹ * 1))) hg)))
include kf hw
theorem mulSingle_scalar_mem (V : P ka K) (c : Kˣ) : Pi.mulSingle V (sc _ c) ∈ EigenTranslationSubgroup Wh := by
  by_cases hV : V ∈ F.T
  · exact ⟨ad_single _ _, 1, one_ne_zero, fun g _ => (sph_congr h fun W hW => by simp [(ne_of_mem_of_not_mem hV hW).symm]).trans (one_mul _).symm⟩
  obtain ⟨-, ψ, fr, -⟩ := frame hF (kG1 kf) V
  obtain ⟨n, hn⟩ := fr.2.2.1 c c.ne_zero
  have e : sc (k + 2) c = Lo.pw (F.pi V) 1 ^ n * sc _ (c / F.pi V ^ n) := by
    rw [show Lo.pw (F.pi V) 1 = sc (k + 2) (F.pi V) from Units.ext (by simp [uniformizerDiagonal_val₃, sc_val]), sc, sc, sc, ← map_zpow, ← map_mul, mul_div_cancel]
  have u : V.1.valuation ((c / F.pi V ^ n :) : K) = 1 := by simp [hn, zpow_ne_zero]
  rw [e, Pi.mulSingle_mul, Pi.mulSingle_zpow]
  refine mul_mem ((EigenTranslationSubgroup Wh).zpow_mem ⟨ad_single _ _, _, Multiset.prod_ne_zero (weightsAdmissible hw hV).2, fun g => sph_cen kf hF h hV⟩ _)
    ⟨ad_single _ _, 1, one_ne_zero, fun g hg => (sph_rk h V g hg _ (mem_maximalCompact_of_valuation_det_eq_one (fun a b => ?_) ?_)).trans (one_mul _).symm⟩
  · rw [sc_val, diagonal_apply]; split_ifs
    exacts [(V.1.valuation_le_one_iff _).1 u.le, zero_mem _]
  · rw [sc_val, det_diagonal, map_prod]; simp only [u, Finset.prod_const_one]
theorem cen (s : Finset (P ka K)) : ∀ z : Fam ka K (k + 2), (∀ V, ∃ c, z V = sc _ c) → (∀ V ∉ s, z V ∈ Kx _ V) → z ∈ EigenTranslationSubgroup Wh := by
  induction s using Finset.induction with
  | empty => exact fun z _ a => ⟨ad_fin _ a, 1, one_ne_zero, fun g hg => by rw [h.2.2.1 g z hg (KN_zero_iff_forall_mem_Kx.2 fun V => a V (by simp)), one_mul]⟩
  | insert V s _ ih =>
    intro z a b
    obtain ⟨c, hc⟩ := a V
    rw [← mul_inv_cancel_right z (Pi.mulSingle V (z V))⁻¹, inv_inv]
    refine mul_mem (ih _ (fun W => ?_) fun W hW => ?_) (hc ▸ mulSingle_scalar_mem kf hF hw h V c) <;> by_cases e : W = V
    · exact ⟨1, by simp [e, sc]⟩
    · simpa [e] using a W
    · simp [e]
    · simpa [e] using b W (by simp [e, hW])
theorem good {T g} (hg : Good F T g) : ∃ x ∉ T, ∃ (ξ : _) (y : _) (c : Om), IsAdelicFamily y ∧ ∀ s t κ, Kap F t κ → WhittakerCosetSum s Wh κ g 1 = c * WhittakerCosetSum s Wh κ (gx F x ξ) y := by
  obtain ⟨x, hx, ξ, z, u, y, az, ay, cz, ku, e⟩ := hg
  obtain ⟨-, c, -, hc⟩ := cen kf hF hw h az.toFinset z (cen_sc cz) fun V a => by_contra fun b => a (az.mem_toFinset.2 b)
  have a1 : IsAdelicFamily ((fun V => up (y V)) * gx F x ξ) := ad_mul (ad_map (fun _ _ => up_K matrix_identities_hold) ay) (ad_single _ _)
  refine ⟨x, hx, ξ, off F y, c, ay.subset fun V a b => a (by unfold off; split_ifs; exacts [one_mem _, b]), fun s t κ hκ => ?_⟩
  rw [series_eq_of_eq_outside h s κ (g' := (fun V => up (y V)) * gx F x ξ * u * z) fun V hV => by
      rw [Subgroup.mem_center_iff.1 cz]; simpa [off, hV, mul_assoc] using congrFun e V,
    series_mul_right_eq_mul hF s κ (ad_mul a1 (ad_K (KN_zero_iff_forall_mem_Kx.1 ku))) hc, series_mul_right_eq_mul hF s κ a1 (c := 1) fun g hg => by rw [h.2.2.1 g u hg ku, one_mul], one_mul]
  refine congrArg _ (finsum_congr fun a => congrArg₂ _ (sph_congr h fun V hV => ?_) (kap_congr hκ fun V hV => ?_))
  · simp [off, hV, up_hom matrix_identities_hold, mul_assoc]
  · simp [off, hV]
end CentralCharacter₂
end Cv
open B2 PadicSections.G.FunctionFieldLanglands.Cv CentralCharacter₂ WhittakerUnfolding Approximation₂ in
theorem j6c_holds : J6c := by
  intro kf w12 obj606 w67 ka K Om _ _ _ _ F k hF hc w hw₀ uv
  have hw := WOk_mul_chS₂ hF hw₀
  obtain ⟨Wh, h⟩ := w12 ka K Om F (k + 1) hF hc _ hw
  obtain ⟨T, t, t', κ, κ', k1, k2, uv⟩ := uv Wh h
  obtain ⟨-, ei, ne, N₁, i1⟩ := obj606 ka K Om F k hF hc _ Wh t κ hw h k1 1 (.inl rfl)
  obtain ⟨-, -, -, N₂, i2⟩ := obj606 ka K Om F k hF hc _ Wh t' κ' hw h k2 _ (.inr rfl)
  have := hF.1.1
  have ac := RayClassCharacters.ad_cst (k := k + 2) (FunctionFieldLFunctionRoots.base_holds ka K hF.1.2.1)
  have cy1 : cy (k + 2) K ≠ 1 := fun e => by simpa [e] using ConverseTheoremMatrixIdentities.cy_val_apply_eq_ite_finRotate (K := K) (0 : Fin (k + 2)) 0
  simp only [if_true, if_neg cy1] at i1 i2
  obtain ⟨N, hN⟩ : ∃ N, N = N₁ + N₂ + 2 * F.m + 1 := ⟨_, rfl⟩
  have mo : ∀ {M : ℕ} {γ : GL (Fin (k + 2)) K}, M ≤ N → Deep F N γ → Deep F M γ := fun a b z hz => HeckeRootBoundMain.cong_mono (hF.2.1 z) (by exact_mod_cast a) (b z hz)
  have gd : ∀ g, Good F T g → WhittakerCosetSum 1 Wh κ g 1 = WhittakerCosetSum (cy _ K) Wh κ' g 1 := fun g hg => by
    obtain ⟨x, hx, ξ, y, c, a, b⟩ := good kf hF hw h hg
    rw [b _ _ _ k1, b _ _ _ k2, uv x hx ξ y a]
  have cl : ∀ u g, Deep F N (col u) → IsAdelicFamily g → WhittakerCosetSum 1 Wh κ (cst (col u) * g) 1 = WhittakerCosetSum 1 Wh κ g 1 := fun u g a b =>
    i1 _ g (mo (by omega) a) b fun i => by simp [ConverseTheoremMatrixIdentities.col_val, ConverseTheoremMatrixIdentities.ex]
  have iv : ∀ γ g, Deep F N γ → IsAdelicFamily g → WhittakerCosetSum 1 Wh κ (cst γ * g) 1 = WhittakerCosetSum 1 Wh κ g 1 := fun γ g a b => by
    obtain ⟨u, u', q, d1, d2, d3, d4, e, g1, g2⟩ := w67 ka K Om F k hF hc N T γ g (by omega) a b
    rw [← cl u' _ d2 (ad_mul (ac γ) b), ← cl u g d1 b, gd _ g1, ← i2 q _ (mo (by omega) d3) (ad_mul (ac _) b) d4, ← mul_assoc, ← mul_assoc]
    exact (gd _ g2).trans (by rw [e]; rfl)
  choose γ hγ using fun g => ((kG1 kf ka K Om _ _ _ _ (k + 2) hF.1).2 F.T).2 g N
  have df : ∀ g δ, IsAdelicFamily g → (∀ z ∈ F.T, Cong z N (δ * g z)) → WhittakerCosetSum 1 Wh κ (cst (γ g) * g) 1 = WhittakerCosetSum 1 Wh κ (cst δ * g) 1 := fun g δ a b => by
    rw [← iv (γ g * δ⁻¹) _ (fun z hz => by simpa [mul_assoc] using cong_mul (hγ g z hz) (cong_inv (b z hz))) (ad_mul (ac δ) a)]
    congr 1; funext V; simp [cst, mul_assoc]
  have hR : IsRayClassHom (N • FunctionFieldLFunctionRoots.fD F.T) F.ch⁻¹ := ⟨fun x hx => by simp [hF.2.2.2.2.2.2.2.2.1.2.1 x hx], fun x a b => by
    simp [hF.2.2.2.2.2.2.2.2.1.2.2 x a fun V hV => isDivisibleByUniformizerPow_of_add (b := N₁ + N₂ + 1) (hF.2.1 V) (by
      have := b V _ (hF.2.1 V)
      rw [Finsupp.neg_apply, neg_neg, nsmul_reducedDivisor_apply, if_pos (show V ∈ F.T from Finset.mem_insert_of_mem hV)] at this
      rwa [show 2 * F.m + (N₁ + N₂ + 1) = N by omega, Lo.IsDivisibleByUniformizerPow, ← V.1.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀ (by simp [zero_lt_iff])])]⟩
  refine ⟨N, fun g => CharacterOfDet F.ch⁻¹ g * WhittakerCosetSum 1 Wh κ (cst (γ g) * g) 1, ?_, fun g hg δ => congrArg₂ _ ?_ ?_, fun g u hg hu => congrArg₂ _ ?_ ?_, fun V hV => ?_⟩
  · obtain ⟨g, hg, g0⟩ := ne rfl
    have a : IsAdelicFamily (off F g) := hg.subset fun V a b => a (by unfold off; split_ifs; exacts [one_mem _, b])
    refine ⟨_, a, mul_ne_zero (by simp [CharacterOfDet, detFamily_mem_ideles a]) ?_⟩
    rwa [df _ 1 a fun z hz => by simpa [off, hz] using cong_one z N, series_eq_of_eq_outside h _ _ (g' := g) fun V hV => by simp [off, hV, cst]]
  · rw [characterOfDet_eq_mul_of_detFamily_eq _ hg ⟨_, detFamily_mem_ideles (ac δ)⟩ (map_mul _ _ _), hR.1 _ ⟨Matrix.GeneralLinearGroup.det δ, fun _ => rfl⟩]
    simp
  · rw [df g (γ (cst δ * g) * δ) hg fun z hz => mul_assoc _ δ _ ▸ hγ _ z hz, ← mul_assoc]; rfl
  · rw [characterOfDet_eq_mul_of_detFamily_eq _ hg ⟨_, detFamily_mem_ideles (ad_of_forall_mem_Kx fun V => (hu V).1)⟩ ((map_mul _ _ _).trans (mul_comm _ _)),
      hR.2 _ (fun V => valuation_det_eq_one_of_mem_Kx (hu V).1) fun V t ht => by
        rw [Finsupp.neg_apply, neg_neg]; exact valuation_det_sub_one_le_of_cong (hu V) t ht]
    simp
  · rw [df _ (γ g) (ad_mul hg (ad_K fun V => (hu V).1)) fun z hz => by
        simpa [mul_assoc] using cong_mul (hγ g z hz) (by simpa only [nsmul_reducedDivisor_apply, if_pos hz] using hu z), ← mul_assoc,
      series_mul_right_eq_mul hF _ _ (ad_mul (ac _) hg) (c := 1) fun g hg => by rw [h.2.2.1 g u hg (KN_zero_iff_forall_mem_Kx.2 fun V => (hu V).1), one_mul], one_mul]
  · have e := ei V hV 1 (ad_K fun _ => one_mem _)
    have e2 : EigAt F.sq (fun g => WhittakerCosetSum 1 Wh κ (cst (γ g) * g) 1) V _ := ⟨e.1, fun n t ht g hg => by
      rw [← e.2 n t ht _ (ad_mul (ac _) hg)]
      refine finsum_congr fun c => finsum_congr fun _ => ?_
      rw [mul_assoc]
      exact df _ (γ g) (ad_mul hg (ad_single _ _)) fun z hz => by simpa [ne_of_mem_of_not_mem hz hV] using hγ g z hz⟩
    simpa [satake_mul_character_apply, -MonoidHom.inv_apply, show ∀ x, F.ch⁻¹ x = (F.ch x)⁻¹ from fun _ => rfl] using eigAt_characterOfDet_mul hR (hF.2.1 V) (by rw [nsmul_reducedDivisor_apply, if_neg hV]) e2
end PadicSections.G.FunctionFieldLanglands

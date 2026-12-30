import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Profiles
noncomputable section
namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory 𝔸 Twisted Theta Function
variable {τ : Scale} {L Ω : Lin} [World L] [Integers.Large L] [IsRich L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {H : FarHeight W n} [Tensor Ω] [Complete Ω] [IsRich Ω]
  {P : Type} [MulAction (Addr n) P] [Points (Addr n) P] {A : Maass.Curve H.world (Addr n) (Fin n → 𝔸)} {C : Maass.Curve Ω (Addr n) P} {e : A.Ext C} {v : C.Var}
  (h : e.IsGround v) {σ : Test (Fin n) ℝ} {K : Set (Fin n → 𝔸)} {ε : ℝ}

theorem _root_.Grand.Theta.farMean_le_far : (farMean n).filter ≤ far (Addr n) (Fin n → 𝔸) := fun _ ⟨K, _, c, f, l⟩ =>
  mem_cocompact'.2 ⟨_, IsCompact.add (s := shift ⁻¹' K) c f.isCompact, l⟩

theorem _root_.Grand.Theta.disc_conj_pow {L : Lin} [World L] {c : Auto L} {s : ℝ} (h : HasSize c.1.graph s s) (a : Auto L) (l : ℕ) (X : InvertibleMatrixClass L) :
    disc (matrixClass (c * a * c⁻¹) ^ l) X ≤ disc (matrixClass a ^ l) X + 4 * (l * s) := by
  have k := InvertibleMatrixClass.size_matrixClass.2 h
  have h₁ := InvertibleMatrixClass.tilt_pow_comp zero_le_one (c * a) c⁻¹ l X⁻¹ 1
  have h₂ := InvertibleMatrixClass.tilt_pow_comp zero_le_one c a l 1 X⁻¹
  simp only [mul_one, one_mul, matrixClass_inv] at h₁ h₂
  simp only [disc, div_eq_mul_inv]; linarith [(k.pow l).tilt_le zero_le_one, (k.inv.pow l).tilt_le zero_le_one]

abbrev dual : General v H.world := .ofExt h (farMean n) farMean_le_far

variable (e σ) in
def dualScalar (y : P) : InvertibleMatrixClass H.world := H.rho 0 (realPartWave (tw (invFun e.pt y)) (fieldInvFourier σ))

variable (base : v.base = e.pt 0) (cross : HasCross (dual h) H.line 0)

omit [Integers.Large L] [IsRich L] [Complete Ω] [IsRich Ω] in
include base in
theorem shift_base (u) : shift u • v.base = e.pt u := by rw [base, ← map_smul, shift_smul, add_zero]

include base cross

theorem exists_power (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (ne : σ ≠ 0) (k : IsCompact K) (splits : Splits (tw ⁻¹' K) (fieldInvFourier σ)) (p : 0 < ε) :
    ∃ (X : InvertibleMatrixClass Ω) (g : (Fin n → 𝔸) → ℝ), X.Over v.field ∧ HasDiv v v.base (fun g => σ (shift.symm g)) X.graph ε ε ∧ (∀ ξ ∈ K, g ξ ≤ ε) ∧ (farMean n).Le g ε ∧
      ∀ᶠ ξ in cocompact _ ⊔ 𝓟 K, relDisc ((dual h).point (h.rational ξ) X.graph) (H.rho 0 (realPartWave (tw ξ) (fieldInvFourier σ))) ≤ g ξ := by
  obtain ⟨N, z, level, quads⟩ := splits.exists_quads c mass ne
  obtain ⟨γ, m, γ0, mean, bounded, size⟩ := exists_ffactor H.origin.isChebyshev z
  obtain ⟨M, bound⟩ : ∃ M, ∀ ξ ∈ K, γ ξ ≤ M := have ⟨R, _, N, z, l⟩ := Height.exists_box k; (bounded R N z).imp fun _ h _ m => h _ (l m)
  obtain ⟨B, cross⟩ := cross
  obtain ⟨η, η0, cross⟩ := cross ε p
  have small (c : ℝ) : ∀ᶠ x in 𝓝[>] 0, c * x ≤ ε / 2 := nhdsWithin_le_nhds (((continuous_const_mul c).tendsto 0).eventually_le_const (by simpa))
  obtain ⟨x, ⟨𝒦, compact, quads⟩, (x0 : 0 < x), h₁, h₂⟩ := ((quads η η0).and (eventually_mem_nhdsWithin.and ((small (20 * m)).and (small (20 * M))))).exists
  obtain ⟨l, quads, large⟩ := (quads.and <| (Set.toFinite {fieldInvFourier σ, 0}).eventually_all.2 fun φ _ =>
    eventually_isLarge (L := H.world) (G := Addr n) embed.toAddMonoidHom compact φ x0).exists
  obtain ⟨δ, h₃, δ0, lt⟩ := ((small (l * (199 * B + 34))).and (Ioo_mem_nhdsGT one_pos)).exists
  have := ratioConst_pos n
  obtain ⟨q, κ, ν, t, b, R, r, lκ, pair, quad, fits, eq, regular⟩ := quads δ δ0 (δ / 8 / ratioConst n) (by positivity)
  obtain ⟨χ, smooth, supp⟩ := quad.smooth
  obtain ⟨T, model, stage, ratios⟩ := H.exists_model smooth r z supp q.β_pos quad.mass_le
  rw [mul_assoc, eq, mul_div_cancel₀ _ this.ne', mul_div_cancel₀ _ (by norm_num)] at model ratios
  obtain ⟨Θ, f, div, I, _, θ, Q, neutral, off, m₁, m₂, values⟩ := cross q l _ fits T δ model stage.width _ (k.image shift.continuous) _ T.countable (39 * δ) (by positivity)
  have t0 := quad.pos; have w0 := pair.pos; have l0 := fits.pos; have β0 := q.β_pos
  have far {f φ} {t : ℝ} (e : ∀ u, f (shift u) = t • (φ : Test (Fin n) ℂ) u) (p : 0 < t) : ∀ᶠ ξ in cocompact _, ‖Twisted.hat f (shift ξ)‖ ≤ δ * q.β.mass :=
    (eventually_far_le (twist n • Test.transform φ) (ε := δ * q.β.mass / t) (by positivity)).mono fun ξ l => by
      rwa [hat_of_test e, norm_smul_of_nonneg p.le, ← le_div_iff₀' p, ← twist_test]
  refine ⟨matrixClass Θ ^ l, fun ξ => 20 * x * γ ξ + ε / 2, (InvertibleMatrixClass.over_matrixClass_iff.2 f).pow l, div, fun ξ i => by dsimp only; grw [bound ξ i]; linarith only [h₂],
    ((mean.mul (c := 20 * x) (by positivity)).add_const _).trans (by linarith only [h₁]), ?_⟩
  filter_upwards [(Tendsto.sup_sup shift.map_cocompact.le (tendsto_principal_principal.2 fun _ => Set.mem_image_of_mem shift)).eventually values,
    eventually_sup.2 ⟨(far quad.κ_eq (by positivity)).and (far quad.ν_eq t0), eventually_principal.2 regular⟩] with ξ value ⟨d₁, d₂⟩
  obtain ⟨a, pres, near⟩ := quad.exists_presents pair level lκ stage ratios l0.ne' large (ξ := ξ) (γ0 ξ) (size ξ) neutral off m₁ m₂ lt d₁ d₂
  obtain ⟨c, size, dist⟩ := value (d₁.trans (by gcongr; linarith)) (d₂.trans (by gcongr; linarith)) a pres
  rw [Auto.smul_graph, shift_base base, ← General.point_apply _ (h.rational ξ)] at dist
  refine (relDisc_point_pow ((dual h).point (h.rational ξ)) f (c * a * c⁻¹) l _).trans
    ((add_le_add (mul_le_mul_of_nonneg_left dist l.cast_nonneg) (disc_conj_pow size ..)).trans ?_)
  linarith only [near, h₃]

theorem nearTheta_of_splits (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (k : IsCompact K) (splits : Splits (tw ⁻¹' K) (fieldInvFourier σ)) (p : 0 < ε) :
    ∃ F, (dual h).NearTheta (fun g => σ (shift.symm g)) (dualScalar e σ) (shift.symm ⁻¹' K) ε F := by
  obtain rfl | ne := eq_or_ne σ 0
  · have zero (y) : (dual h).gap 1 (dualScalar e 0) y ≤ ε := by
      rw [General.gap, v.val_const y (Auto.one_mem _), ← Auto.graph_map _ (Auto.one_mem _), relDisc_graph]; simp [dualScalar, H.origin.rho_zero, p.le]
    exact ⟨1, Auto.one_mem _, (HasDiv.one v.rational_base).mono p.le p.le, fun _ _ => zero _, ((dual h).le_const ε).mono (.of_forall zero)⟩
  obtain ⟨X, g, f, div, small, mean, gap⟩ := exists_power h base cross c mass ne k splits p
  have eq (ξ) : (dual h).gap X.rep (dualScalar e σ) (e.pt ξ) = relDisc ((dual h).point (h.rational ξ) X.graph) (H.rho 0 (realPartWave (tw ξ) (fieldInvFourier σ))) := by
    rw [General.gap, dualScalar, leftInverse_invFun e.injective, General.point_apply, InvertibleMatrixClass.graph]
  simp only [← eq, eventually_sup, eventually_principal] at gap
  refine ⟨X.rep, f, div, shift.surjective.forall.2 fun ξ i => ?_, (General.ofExt_le ..).2 (mean.mono (by rw [farMean_filter]; exact gap.1))⟩
  rw [shift_base base]; exact (gap.2 ξ i).trans (small ξ i)

theorem nearTheta_dual (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) {K : Set (Addr n)} (k : IsCompact K) (d : Disjoint K (tsupport fun g => σ (shift.symm g)))
    (p : 0 < ε) : ∃ F, (dual h).NearTheta (fun g => σ (shift.symm g)) (dualScalar e σ) K ε F := by
  obtain ⟨u, s, s'⟩ := exists_splits_fieldInvFourier (K := shift ⁻¹' K) c mass k d
  have c' : HasCompactSupport (Test.translate u σ) := c.comp_homeomorph (.subRight u)
  have mass' : ∫ x, Test.translate u σ x = 0 := (integral_sub_right_eq_self σ u).trans mass
  generalize Test.translate u σ = σ' at *
  obtain ⟨F, f⟩ := nearTheta_of_splits h base cross (σ := σ - σ') (K := shift ⁻¹' K) (c.sub c')
    (by simp [integral_sub σ.integrable σ'.integrable, mass, mass']) k s (half_pos p)
  obtain ⟨F', f'⟩ := nearTheta_of_splits h base cross (K := shift ⁻¹' K) c' mass' k s' (half_pos p)
  have : dualScalar e (σ - σ') * dualScalar e σ' = dualScalar e σ := funext fun y => by
    rw [Pi.mul_apply, dualScalar, dualScalar, ← H.origin.rho_add, ← map_add, ← map_add, sub_add_cancel, dualScalar]
  exact ⟨F * F', by simpa [this, Pi.add_def, Set.preimage_preimage] using f.mul f'⟩

theorem hasThetas_dual : (dual h).HasThetas fun φ => H.rho 0 (Test.realPartFourierTransform φ) where
  shifts :=
    have : A.IsAffine := ⟨fun {T} m b => by
      convert A.translate_mem m (shift b) using 1
      simp only [Frame.plus, Frame.translate]; congr with E : 1; congr 1; ext; simp [neg_add_eq_sub]⟩
    General.ofExt_hasShifts h _ _ base ((farMean n).le_const 1) (.of_forall fun y f s _ k => by simpa only [one_mul, neg_add_eq_sub] using farMean_translate k (-y))
  absorbs _ := ⟨1, 0, fun u _ => General.ofExt_absorbs h _ _ fun f s _ k => by simpa using farMean_translate k u⟩
  theta {σ} c mass := by
    obtain ⟨γ, m, -, mean, -, size⟩ := exists_ffactor H.origin.isChebyshev σ.level_ne_zero
    refine ⟨‖embed (fieldInvFourier σ)‖ * m, fun t p => ?_⟩
    obtain ⟨Θ, k⟩ := General.exists_isTheta (H := dual h) (f := fun y => t * (‖embed (fieldInvFourier σ)‖ * γ (invFun e.pt y)))
      (fun K k d ε => nearTheta_dual h base cross (σ := t • σ) (c.mul_left (f := fun _ => t)) (by simp [integral_const_mul, mass]) k d)
      (s := t * (‖embed (fieldInvFourier σ)‖ * m)) (by simpa only [General.ofExt_le, leftInverse_invFun e.injective _] using (mean.mul (norm_nonneg (embed (fieldInvFourier σ)))).mul p.le)
      (.of_forall fun y => (H.origin.size_rho _).mono ((size _ _ ((level_fieldInvFourier _).trans (Test.level_smul_dvd ..))).trans_eq <| by
        rw [map_smul, embed_smul, norm_smul_of_nonneg p.le]; ring) le_rfl)
    have (g : Addr n) : dualScalar e (t • σ) (g • v.base) = H.rho 0 (Test.realPartFourierTransform (t • Test.translate (-shift.symm g) σ)) := by
      obtain ⟨u, rfl⟩ := shift.surjective g
      rw [shift_base base, dualScalar, leftInverse_invFun e.injective, ← fmirror_translate, map_smul (Test.translate _), Homeomorph.symm_apply_apply]
    exact ⟨Θ, by simpa only [this, Test.smul_apply, smul_eq_mul] using k⟩

end Grand.FarHeight

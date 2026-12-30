import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Measures

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open Iwasawa Characters

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {M : Model Φ} (P : M.Pairing ρ)

def functional (w : M.complex.module) : Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module :=
  { P.form.flip w with map_smul' := fun a v => P.smul_left a v w }

theorem exists_character (u : M.complex.module) : ∃ χ : C(Layer Φ.kernel, ZMod p) →ₗ[ZMod p] DualModule Φ,
    ∀ f w, M.duality (χ f) w = integralMod f (P.form u w) := by
  have hu : Continuous (P.form u) :=
    ((continuous_map (.inv _)).comp (IsModuleTopology.continuous_of_linearMap (functional P u))).neg.congr
      fun w => (P.skew w u).symm
  choose χ hχ using fun f => M.exists_duality_eq ((integralMod f).comp (P.form u))
    ((continuous_integralMod f).comp hu)
  exact ⟨(AddMonoidHom.mk' χ fun f f' => M.duality_ext fun w => by
    simp [hχ, integralMod_add]).toZModLinearMap p, fun f => DFunLike.congr_fun (hχ f)⟩

def character (u : M.complex.module) : C(Layer Φ.kernel, ZMod p) →ₗ[ZMod p] DualModule Φ :=
  (exists_character P u).choose

variable (u v w : M.complex.module) (f f' : C(Layer Φ.kernel, ZMod p))

theorem duality_character : M.duality (character P u f) w = integralMod f (P.form u w) :=
  (exists_character P u).choose_spec f w

theorem character_add : character P (u + v) f = character P u f + character P v f :=
  M.duality_ext fun w => by simp [duality_character]

theorem character_smul (a : Iwasawa p (Layer Φ.kernel)) :
    character P (a • u) f = character P u (convolve a f) :=
  M.duality_ext fun w => by rw [duality_character, duality_character, P.smul_left, integralMod_mul]

theorem translation_character (x : Layer Φ.kernel) :
    translation Φ x (character P u f) = character P u (convolve (of p x) f) :=
  M.duality_ext fun w => by
    rw [M.duality_translation, duality_character, duality_character, ← integralMod_mul, P.skew,
      P.smul_left, P.skew w u]
    simp

theorem act_character (e : Φ.group) :
    act e (character P (M.action.rep e⁻¹ u) (f.comp (layerAction Φ e))) =
      (ρ.multiplier (Φ.proj e⁻¹)).toZMod • character P u f :=
  M.duality_ext fun w => by
    rw [M.duality_act, duality_character, P.equivariant, integralMod_smul, ← integralMod_map,
      map_leftInverse (layerAction_self_inv Φ e), map_smul, AddMonoidHom.smul_apply, duality_character,
      smul_eq_mul]

theorem mem_span_character (s : DualModule Φ) :
    s ∈ Submodule.span (ZMod p) {t | ∃ u f, t = character P u f} := by
  refine M.mem_subspace_of_forall_duality_eq_zero fun w hw => ?_
  obtain ⟨w', rfl⟩ := M.complex.exists_eq_smul_of_dvd (a := p) (v := w) fun l => by
    obtain ⟨u, hu, -⟩ := P.perfect l
    have := dvd_of_integralMod fun f => (duality_character P u w f).symm.trans
      (hw _ (Submodule.subset_span ⟨u, f, rfl⟩))
    rw [← hu, P.skew, dvd_neg]
    simpa using map_dvd (map p (.inv (Layer Φ.kernel))) this
  rw [Nat.cast_smul_eq_nsmul, M.duality_p_smul]

variable (Φ) in
abbrev Bilinear : Type := DualModule Φ →ₗ[ZMod p] Module.End (ZMod p) (DualModule Φ)

theorem form_ext {F F' : Form M}
    (h : ∀ u v w f f', doubleIntegral f f' (F u v w) = doubleIntegral f f' (F' u v w)) : F = F' :=
  funext₃ fun u v w => ext_doubleIntegral (h u v w)

theorem exists_coefficients : ∃ F : Bilinear Φ →+ Form M, ∀ B u v w f f',
    doubleIntegral f f' (F B u v w) = M.duality (B (character P u f) (character P v f')) w := by
  have (B : Bilinear Φ) (u v w) : ∃ r, ∀ f f',
      doubleIntegral f f' r = M.duality (B (character P u f) (character P v f')) w :=
    exists_doubleIntegral ((B.compl₁₂ (character P u) (character P v)).compr₂
      ((M.duality.toAddMonoidHom.flip w).toZModLinearMap p))
  choose F hF using this
  exact ⟨.mk' F fun B B' => form_ext fun u v w f f' => by simp [hF], hF⟩

def coefficients : Bilinear Φ →+ Form M := (exists_coefficients P).choose

theorem doubleIntegral_coefficients (B : Bilinear Φ) : doubleIntegral f f' (coefficients P B u v w) =
    M.duality (B (character P u f) (character P v f')) w :=
  (exists_coefficients P).choose_spec B u v w f f'

theorem coefficients_translation (B : Bilinear Φ) (x : Layer Φ.kernel × Layer Φ.kernel) :
    coefficients P (B.compl₁₂ (translation Φ x.1) (translation Φ x.2)) =
      reduce p (of p x) • coefficients P B := by
  have : reduce p (of p x) = legMap p _ 0 (of p x.1) * legMap p _ 1 (of p x.2) := by
    simp [legMap_apply, ← map_mul, leg]
  refine form_ext fun u v w f f' => ?_
  simp only [this, Pi.smul_apply, smul_eq_mul, mul_assoc, doubleIntegral_legMap_zero,
    doubleIntegral_legMap_one, doubleIntegral_coefficients, LinearMap.compl₁₂_apply, translation_character]

theorem isTrilinear_coefficients {B : Bilinear Φ}
    (hB : ∀ x s t, B (translation Φ x s) (translation Φ x t) = translation Φ x (B s t)) :
    IsTrilinear (legMap p (Layer Φ.kernel)) (coefficients P B) := by
  constructor <;> refine fun a u v w => ext_doubleIntegral fun f f' => ?_
  iterate 3 simp [doubleIntegral_coefficients, character_add]
  · simp only [doubleIntegral_legMap_zero, doubleIntegral_coefficients, character_smul]
  · simp only [doubleIntegral_legMap_one, doubleIntegral_coefficients, character_smul]
  rw [doubleIntegral_coefficients, legMap_apply]
  induction a using Iwasawa.induction_on with
  | closed =>
    exact isClosed_eq ((M.continuous_duality _).comp (continuous_id.smul continuous_const))
      ((continuous_doubleIntegral f f' _).comp (continuous_map _))
  | of x =>
    have := congrArg (fun F => doubleIntegral f f' (F u v w)) (coefficients_translation P B (x⁻¹, x⁻¹))
    simp only [doubleIntegral_coefficients, LinearMap.compl₁₂_apply, hB, M.duality_translation,
      inv_inv] at this
    rwa [map_of]
  | add a b ha hb => simp only [add_smul, add_mul, map_add, ha, hb]

theorem conjugate_coefficients {B B' : Bilinear Φ} {e : Φ.group}
    (h : ∀ s t, B' (act e s) (act e t) = act e (B s t)) :
    conjugate M e (coefficients P B) = ((ρ.multiplier (Φ.proj e⁻¹)).toZMod ^ 2).val • coefficients P B' := by
  refine form_ext fun u v w f f' => ?_
  rw [conjugate, doubleIntegral_squareMap, doubleIntegral_coefficients, ← M.duality_act, ← h,
    act_character, act_character, ← map_nsmul, doubleIntegral_coefficients,
    ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  simp only [map_smul, LinearMap.smul_apply, sq, mul_smul]

theorem exists_finset_determining (S : Finset (DualModule Φ)) :
    ∃ S' : Finset C(Layer Φ.kernel, ZMod p), ∀ B B' : Bilinear Φ,
      (∀ f ∈ S', ∀ f' ∈ S', ∀ u v w,
        doubleIntegral f f' (coefficients P B u v w) = doubleIntegral f f' (coefficients P B' u v w)) →
      ∀ s ∈ S, ∀ t ∈ S, B s t = B' s t := by
  classical
  obtain ⟨A, hA, hS⟩ := Submodule.subset_span_finite_of_subset_span (t := S)
    fun s _ => mem_span_character P s
  choose! u f hf using fun s (hs : s ∈ A) => hA hs
  refine ⟨A.image f, fun B B' h s hs t ht => LinearMap.eqOn_span (fun t ht => ?_) (hS ht)⟩
  refine LinearMap.eqOn_span (f := B.flip t) (g := B'.flip t) (fun s hs => M.duality_ext fun w => ?_) (hS hs)
  simpa only [doubleIntegral_coefficients, ← hf s hs, ← hf t ht, LinearMap.flip_apply] using
    h _ (Finset.mem_image_of_mem f hs) _ (Finset.mem_image_of_mem f ht) (u s) (u t) w

theorem coefficients_ne_zero {B : Bilinear Φ} : coefficients P B ≠ 0 ↔ ∃ s, B s ≠ 0 := by
  classical
  refine (map_ne_zero_iff _ fun B B' h => LinearMap.ext₂ fun s t => ?_).trans DFunLike.ne_iff
  obtain ⟨S, hS⟩ := exists_finset_determining P {s, t}
  exact hS B B' (by simp [h]) s (by simp) t (by simp)

theorem exists_mem_eqOn {A : Set (Bilinear Φ)} {N : Submodule (ZMod p) (Bilinear Φ)}
    (hA : ∀ B ∈ A, ∀ x y, B.compl₁₂ (translation Φ x) (translation Φ y) ∈ N) {B : Bilinear Φ}
    (hB : coefficients P B ∈ Submodule.span (SquareRing p (Layer Φ.kernel)) (coefficients P '' A))
    (S : Finset (DualModule Φ)) : ∃ B' ∈ N, ∀ s ∈ S, ∀ t ∈ S, B' s t = B s t := by
  obtain ⟨S', hS'⟩ := exists_finset_determining P S
  refine Exists.imp (fun B' => And.imp_right (hS' B' B)) ?_
  generalize coefficients P B = F at hB
  induction hB using Submodule.closure_induction with
  | zero => exact ⟨0, N.zero_mem, by simp⟩
  | add F₁ F₂ _ _ h₁ h₂ =>
    obtain ⟨B₁, m₁, h₁⟩ := h₁
    obtain ⟨B₂, m₂, h₂⟩ := h₂
    exact ⟨B₁ + B₂, N.add_mem m₁ m₂, fun f hf f' hf' => by simp [h₁ f hf f' hf', h₂ f hf f' hf']⟩
  | smul_mem r F hF =>
    obtain ⟨B, hB, rfl⟩ := hF
    obtain ⟨a, ha, hr⟩ := exists_finite_approximation S' r
    obtain ⟨B', hB', h⟩ : reduce p a • coefficients P B ∈ N.toAddSubgroup.map (coefficients P) := by
      clear hr
      induction ha using AddSubgroup.closure_induction with
      | mem _ hx => obtain ⟨x, rfl⟩ := hx; exact ⟨_, hA B hB _ _, coefficients_translation P B x⟩
      | zero => rw [map_zero, zero_smul]; exact zero_mem _
      | add _ _ _ _ h h' => rw [map_add, add_smul]; exact add_mem h h'
      | neg _ _ h => rw [map_neg, neg_smul]; exact neg_mem h
    exact ⟨B', hB', fun f hf f' hf' u v w => by rw [h]; exact hr f hf f' hf' _⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Span

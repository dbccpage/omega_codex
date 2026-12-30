import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Averaging
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.InertiaFixedRoots

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem o2_ext {E X : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {G D W : Subgroup E} (hG : IsOpen (G : Set E)) (h : G ⊔ W = D) (n : D ≤ Subgroup.normalizer W) :
    ∃ r : D → G, (∀ d, (r d).1⁻¹ * d ∈ W) ∧ ∀ b : G → X, IsLocallyConstant b → (∀ g w : G, w.1 ∈ W → b (g * w) = b g) →
      IsLocallyConstant (b ∘ r) ∧ (∀ (g : G) (d : D), g.1 = d → b (r d) = b g) ∧ ∀ d d', b (r (d * d')) = b (r d * r d') := by
  have GD : G ≤ D := h ▸ le_sup_left
  have : ∀ d : D, ∃ g : G, g.1⁻¹ * d ∈ W := fun d => by
    have : d.1 ∈ ((G ⊔ W : Subgroup E) : Set E) := h.symm ▸ d.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (GD.trans n)] at this
    obtain ⟨g, a, w, b, e⟩ := this
    exact ⟨⟨g, a⟩, by simpa [← e] using b⟩
  choose r hr using this
  refine ⟨r, hr, fun b l e => ?_⟩
  have k : ∀ (g : G) (d : D), g.1⁻¹ * d ∈ W → b (r d) = b g := fun g d m => by
    rw [← e g (g⁻¹ * r d) (by simpa [mul_assoc] using W.mul_mem m (W.inv_mem (hr d))), mul_inv_cancel_left]
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun d => ?_, fun g d a => k g d (by simp [a]), fun d d' => k _ _ ?_⟩
  · refine ⟨(fun x : D => x.1 * d.1⁻¹ * r d) ⁻¹' (Subtype.val '' {g : G | b g = b (r d)}), (hG.isOpenMap_subtype_val _ (l.isOpen_fiber _)).preimage (by fun_prop), ⟨r d, rfl, by simp⟩, ?_⟩
    rintro x ⟨g, a, c⟩
    exact (k g x (by simpa [c, mul_assoc] using hr d)).trans a
  · have := ((Subgroup.mem_normalizer_iff''.1 (n (GD (r d').2))) _).1 (hr d)
    simpa [mul_assoc] using W.mul_mem this (hr d')
theorem kummer_exists_pow_eq_pow_mul_of_fx (ku : CrossedMapsAreCoboundaries) {G D W : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) (hD : G ≤ D) (hW : G ⊔ W = D) (nD : D ≤ Subgroup.normalizer W) (kW : W ≤ CyclotomicCharacterKernel p)
    (T : ∀ θ : ↥(G ⊓ W) →* (Qb p)ˣ, IsLocallyConstant θ → (∀ h, ∃ n, θ h ^ p ^ n = 1) → (WildInertia₂ p).subgroupOf (G ⊓ W) ≤ θ.ker → θ = 1) (α : Qb p) (a : IsFixedBySubgroup₅ G (α ^ p))
    (b : IsFixedBySubgroup₅ (((WildInertia₂ p ⊓ W).subgroupOf G).map G.subtype) α) : ∃ y r, IsFixedBySubgroup₅ G y ∧ IsFixedBySubgroup₅ D r ∧ α ^ p = y ^ p * r := by
  have oD := Subgroup.isOpen_mono hD hG
  have ci : Continuous (Subgroup.inclusion (inf_le_left : G ⊓ W ≤ G)) := continuous_subtype_val.subtype_mk _
  obtain rfl | h0 := eq_or_ne α 0
  · exact ⟨0, 0, fun g _ => map_zero g, fun g _ => map_zero g, by simp [hp.out.ne_zero]⟩
  lift α to (Qb p)ˣ using h0.isUnit
  obtain ⟨r, hr, H⟩ := o2_ext (X := (Qb p)ˣ) hG hW nD
  obtain ⟨B, hB⟩ : ∃ B : G0 p → (Qb p)ˣ, ∀ x, B x = x • α / α := ⟨_, fun _ => rfl⟩
  have t : ∀ x ∈ G, B x ^ p ^ 1 = 1 := fun x m => by rw [hB, pow_one, div_pow, ← smul_pow', div_eq_one]; exact Units.ext (a _ m)
  have co : ∀ x y : G0 p, B (x * y) = B x * x • B y := fun x y => by rw [hB, hB, hB, smul_div', mul_smul, div_mul_div_cancel']
  have l : IsLocallyConstant B := (funext hB).symm ▸ (f3_lc α).div (.const _)
  have := T (MonoidHom.mk' (fun x => B x) fun x y => by rw [Subgroup.coe_mul, co, smul_eq_of_mem_cyclotomicCharacterKernel (kW x.2.2) (t _ y.2.1)]) (l.comp_continuous continuous_subtype_val) (fun x => ⟨1, t _ x.2.1⟩)
    fun x m => (hB _).trans (div_eq_one.2 (Units.ext (b _ ⟨⟨x.1, x.2.1⟩, ⟨m, x.2.2⟩, rfl⟩)))
  obtain ⟨h1, h2, h3⟩ := H (fun x => B x) (l.comp_continuous continuous_subtype_val) fun g w m => by
    rw [Subgroup.coe_mul, co, show B w = 1 from DFunLike.congr_fun this ⟨w.1, w.2, m⟩, smul_one, mul_one]
  obtain ⟨β, hβ⟩ := ku p D (D.isClosed_of_isOpen oD) (fun d => B (r d)) ⟨h1, fun d d' => (h3 d d').trans (by
    have := congrArg ((r d).1 • ·) (smul_eq_of_mem_cyclotomicCharacterKernel (kW (hr d)) (t _ (r d').2))
    simp only [← mul_smul, mul_inv_cancel_left] at this
    rw [Subgroup.coe_mul, co, ← this]; rfl)⟩
  have fx : ∀ (z : (Qb p)ˣ) (g : G0 p), g • z = z → g z.1 = z.1 := fun z g e => congrArg Units.val e
  refine ⟨(α / β : (Qb p)ˣ), (β ^ p : (Qb p)ˣ), fun g m => fx _ _ ?_, fun d m => fx _ _ ?_, by simp [div_pow]⟩
  · rw [smul_div', div_eq_div_iff_div_eq_div, ← hB]
    exact (h2 ⟨g, m⟩ ⟨g, hD m⟩ rfl).symm.trans (hβ _)
  · rw [smul_pow', ← div_eq_one, ← div_pow, ← hβ ⟨d, m⟩]
    simpa using t _ (r ⟨d, m⟩).2
theorem o2_of (l1 : L1) (_ : L4) (bu : BU) (tm : TM) (l2 : L2) (ku : CrossedMapsAreCoboundaries) : O2 := by
  intro p hp G hG D hD hW
  have oD := Subgroup.isOpen_mono hD hG
  have oU : IsOpen ((D ⊓ RootsOfUnityFixer p p : Subgroup _) : Set (G0 p)) := oD.inter (isOpen_rootsOfUnityFixer p hp.out.ne_zero)
  have cU := Subgroup.isClosed_of_isOpen _ oU
  obtain ⟨-, cO, nO, -⟩ := bu p _ _ cU
  have nM := ((l1 p).2.2.2.2 _ (.inr ⟨p, rfl⟩)).1
  have nW := ((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).1
  have nD : D ≤ Subgroup.normalizer (ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)) := le_trans (fun d m => Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer m, by simp [Subgroup.normalizer_eq_top]⟩) nO
  have kW := proPResidual_le_cyclotomicCharacterKernel bu cU inf_le_right
  have T := tm p _ oU (G ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)) inf_le_right ((G.isClosed_of_isOpen hG).inter cO)
  have ci : Continuous (Subgroup.inclusion (inf_le_left : G ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p) ≤ G)) := continuous_subtype_val.subtype_mk _
  refine ⟨⟨fun x h g => ⟨nW.conj_mem _ h.1 _, (Subgroup.mem_normalizer_iff.1 (nD (hD g.2)) _).1 h.2⟩⟩, fun x h => kW h.2, (inertia_fixed_primePower_roots_bounded l2 p D oD).imp fun m h z n f => h z n fun g a => f g a.1, fun n θ l k => ?_, kummer_exists_pow_eq_pow_mul_of_fx ku hG hD hW nD kW (T _)⟩
  · obtain ⟨r, -, H⟩ := o2_ext (X := Multiplicative (ZMod (p ^ n))) hG hW nD
    have := T _ (θ.comp (Subgroup.inclusion inf_le_left)) (l.comp_continuous ci) (fun h => ⟨n, Multiplicative.toAdd.injective (by rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)⟩) fun x m => k ⟨m, x.2.2⟩
    obtain ⟨h1, h2, h3⟩ := H θ l fun g w m => by rw [map_mul, show θ w = 1 from DFunLike.congr_fun this ⟨w.1, w.2, m⟩, mul_one]
    exact ⟨MonoidHom.mk' (θ ∘ r) fun d d' => (h3 d d').trans (map_mul _ _ _), h1, h2⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {U V H : Subgroup X.P} {l : ℕ}
theorem v2_t1 (H : Subgroup X.P) : ClassSubmoduleOfSubgroups X U V l {H} = Submodule.span _ (ClassesAlongLine X U V l H) := by rw [ClassSubmoduleOfSubgroups, Set.biUnion_singleton]
theorem v2_sup (𝓗 : Set (Subgroup X.P)) : ClassSubmoduleOfSubgroups X U V l 𝓗 = ⨆ H : 𝓗, ClassSubmoduleOfSubgroups X U V l {H.1} := by
  simp only [v2_t1]
  rw [ClassSubmoduleOfSubgroups, Submodule.span_iUnion₂, iSup_subtype']
theorem v2_le {𝓗 : Set (Subgroup X.P)} (h : H ∈ 𝓗) : ClassSubmoduleOfSubgroups X U V l {H} ≤ ClassSubmoduleOfSubgroups X U V l 𝓗 := Submodule.span_mono (Set.biUnion_subset_biUnion_left (Set.singleton_subset_iff.2 h))
theorem comp_mem_homClassModule {W W' : Subgroup X.P} (c : MulAut X.P) (cc : Continuous c) (cW : ∀ d ∈ W', c d ∈ W) {F : W → ℤ_[p]} (h : F ∈ HomClassModule p) : (fun x : W' => F ⟨c x, cW x x.2⟩) ∈ HomClassModule p := by
  obtain ⟨cF, aF⟩ := mem_homClassModule_iff.1 h
  exact mem_homClassModule_iff.2 ⟨cF.comp ((cc.comp continuous_subtype_val).subtype_mk _), fun a b => by rw [← aF]; exact congrArg F (Subtype.ext (map_mul c a.1 b.1))⟩
theorem v2_mv (c : MulAut X.P) (cc : Continuous c) (cU : ∀ d, c d ∈ U ↔ d ∈ U) (cV : ∀ d ∈ V, c d ∈ V) {E E' : V → ℤ_[p]} (h : E ∈ ClassesAlongLine X U V l H) (m : IsClassMovedBy X V c E E') : E' ∈ ClassesAlongLine X U V l (H.comap c.toMonoidHom) := by
  obtain ⟨i, F, a, rfl⟩ := h
  refine ⟨fun d hd => i (cV d hd), fun x => F ⟨c x, x.2⟩, fun s hs ns => ⟨comp_mem_homClassModule X c cc (fun _ w => w) (a _ ((cU s).2 hs) ns).1, fun z hz => ?_⟩, funext fun d => m d ⟨c d, cV d d.2⟩ rfl⟩
  exact (a _ ((cU s).2 hs) ns).2 (fun j => ⟨c (z j), (z j).2⟩) fun j => by
    show c (z (j + 1)).1 = c s * c (z j).1 * (c s)⁻¹
    rw [hz j, map_mul, map_mul, map_inv]
theorem v2_st (c : MulAut X.P) (cc : Continuous c) (cU : ∀ d, c d ∈ U ↔ d ∈ U) (cV : ∀ d ∈ V, c d ∈ V) {𝓗 : Set (Subgroup X.P)} (k : ∀ H ∈ 𝓗, H.comap c.toMonoidHom ∈ 𝓗) {E E' : V → ℤ_[p]}
    (h : E ∈ ClassSubmoduleOfSubgroups X U V l 𝓗) (m : IsClassMovedBy X V c E E') : E' ∈ ClassSubmoduleOfSubgroups X U V l 𝓗 := by
  let Φ : (V → ℤ_[p]) →ₗ[ℤ_[p]] V → ℤ_[p] := LinearMap.funLeft ℤ_[p] ℤ_[p] fun d : V => ⟨c d, cV d d.2⟩
  have e : E' = Φ E := funext fun d => m d ⟨c d, cV d d.2⟩ rfl
  have le : (ClassSubmoduleOfSubgroups X U V l 𝓗).map Φ ≤ ClassSubmoduleOfSubgroups X U V l 𝓗 := (Submodule.map_span_le _ _ _).2 fun E₀ h₀ => by
    obtain ⟨H, hH, w⟩ := Set.mem_iUnion₂.1 h₀
    exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨_, k H hH, v2_mv X c cc cU cV w fun d d' o => congrArg E₀ (Subtype.ext o.symm)⟩)
  exact e ▸ le ⟨E, h, rfl⟩
def v2_S (W : Subgroup X.P) : Submodule ℤ_[p] (W → ℤ_[p]) where
  carrier := {E | ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b d h => by rw [Pi.add_apply, a d h, b d h, add_zero]
  smul_mem' := fun c _ a d h => by rw [Pi.smul_apply, a d h, smul_zero]
theorem v2_in {δ d : X.P} (hδ : δ ∈ X.DecompositionSet₂ X.v) (h : d ∈ X.TowerInertiaSet X.v) : δ * d * δ⁻¹ ∈ X.TowerInertiaSet X.v := fun a va => by
  have af2 : ∀ a b x, X.T.af (a * b) x = X.T.af a (X.T.af b x) := fun a b x => by rw [map_mul]; rfl
  have e : X.T.af (δ * d * δ⁻¹) a - a = X.T.af δ (X.T.af d (X.T.af δ⁻¹ a) - X.T.af δ⁻¹ a) := by
    rw [map_sub, ← af2, ← af2, ← af2, mul_inv_cancel, map_one]; rfl
  rw [e, hδ]
  exact h _ (by rw [inv_mem_decomposition X hδ]; exact va)
theorem v2_gc (tg : InertiaProPTameLayersGood) (W : OpenNormalSubgroup X.P) (hW : ¬ p ∣ W.toSubgroup.index) [U.Normal] (g : X.P) (h : NoNewExactForm X U W.toSubgroup l H) : NoNewExactForm X U W.toSubgroup l (v2_c X H g) := by
  obtain ⟨δ, hδ, w⟩ := ((tg p X).2 W hW).2 g
  have e : v2_c X H g = v2_c X H δ := Subgroup.ext fun x => by
    have hw := h.1.1 w
    rw [v2_cm, v2_cm, show g * x * g⁻¹ = g * δ⁻¹ * (δ * x * δ⁻¹) * (g * δ⁻¹)⁻¹ by group]
    exact ⟨fun m => by simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hw) m) hw, fun m => H.mul_mem (H.mul_mem hw m) (H.inv_mem hw)⟩
  rw [e]; exact noNewExactForm_conj_of_mem_decomposition X hδ h
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

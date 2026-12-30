import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {χ ψ : L.O →* PadicAlgCl p}
theorem exists_level_character_factors_toZModPow (h : L.IsFiniteOrderMovingCharacter ψ) : ∃ n, (∀ x, ψ x ^ p ^ n = 1) ∧ ∀ x y, (∀ i, PadicInt.toZModPow n ((L.l y).toAdd i) = PadicInt.toZModPow n ((L.l x).toAdd i)) → ψ y = ψ x := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun x => (map_pow _ _ _).symm.trans (h _ fun i => by simp), fun x y e => ?_⟩
  rw [← div_mul_cancel y x, map_mul, h _ fun i => ?_, one_mul]
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_div, toAdd_div, Pi.sub_apply, map_sub, e, sub_self]
theorem isLocallyConstant_of_layer_character (h : L.IsFiniteOrderMovingCharacter ψ) : IsLocallyConstant ψ := by
  obtain ⟨n, -, h⟩ := exists_level_character_factors_toZModPow h
  exact (IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => ((isLocallyConstant_toZModPow₉ n).comp_continuous
    ((continuous_apply i).comp (continuous_toAdd.comp L.l.continuous_toFun))).eventually_eq x).mono fun y => h x y
theorem comp_kappa_eq_of_Fx_of_Ch {N : Subgroup E} (f : L.FixesCocycles N 1) (h : L.IsFiniteOrderMovingCharacter ψ) {u : E} (hu : u ∈ N) : ψ ∘ L.κ u = ψ := by
  obtain ⟨n, -, h⟩ := exists_level_character_factors_toZModPow h
  refine funext fun x => h _ _ fun i => congrArg _ (Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (congrFun (f u hu
    (fun x => algebraMap ℚ_[p] _ ((L.l x).toAdd i : ℚ_[p])) ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_toAdd.comp L.l.continuous_toFun))), fun x y => by simp⟩) x)))

theorem exists_boundsCupProduct [Pf E] (r0 : R0) (fe : UniversalCharacterExists) (zv : CocyclesFromValues) (bc : UniversalCharacterBaseChange) (hp : p ≠ 2) (ax : W.Ax) (hχ : L.IsFiniteOrderMovingCharacter χ) (hψ : L.IsFiniteOrderMovingCharacter ψ) (χ1 : χ ≠ 1) (ψ1 : ψ ≠ 1) (φ1 : χ * ψ ≠ 1)
    (m b : L.O → PadicAlgCl p) (hm : IsContinuousCocycle₃ χ m) (hb : IsContinuousCocycle₃ ψ b) : ∃ c, boundsCupProduct χ ψ m b c := by
  classical
  obtain ⟨o0, h0⟩ := r0.1 p
  obtain ⟨o, -, ho, _, h1⟩ := (r0.2 p o0 0 h0).2.2.2.2 ((isLocallyConstant_of_layer_character hχ).range_finite.union (isLocallyConstant_of_layer_character hψ).range_finite).toFinset
  obtain ⟨Φ⟩ := (fe p E W hp ax L).2 o ho
  let a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p := o.subtype.comp constantCoeff
  have ha : Continuous a := continuous_subtype_val.comp (WithPiTopology.continuous_constantCoeff _)
  have k : ∀ ψ : L.O →* PadicAlgCl p, L.IsFiniteOrderMovingCharacter ψ → ψ ≠ 1 → (∀ x, ‖ψ x‖ ≤ 1 → ψ x ∈ o) → ∃ θ : L.O →* MvPowerSeries (Fin L.d) o, Continuous θ ∧ (∀ x, a (θ x) = ψ x) ∧ CocycleSpan θ a = continuousCocycleSubmodule ψ := fun ψ h ψ1 e => by
    obtain ⟨n, hn, -⟩ := exists_level_character_factors_toZModPow h
    let θ := cs (ψ.codRestrict o fun x => e x ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ n))).1 (by rw [← norm_pow, hn, norm_one])).le)
    have c : Continuous θ := WithPiTopology.continuous_C.comp ((isLocallyConstant_of_layer_character h).continuous.subtype_mk _)
    have v : ∀ x, a (θ x) = ψ x := fun x => by simp [a, θ]
    refine ⟨θ, c, v, ?_⟩
    rw [((bc p E W hp ax L o Φ θ θ c c).2 a ⟨ha, by simp [a], 0, by simp [a]⟩ ((DFunLike.ne_iff.1 ψ1).imp fun x => v x ▸ id)).1, show a.toMonoidHom.comp θ = ψ from MonoidHom.ext v, Zs_id_eq_cocycle_submodule]
  obtain ⟨η, c1, v1, z1⟩ := k χ hχ χ1 fun x => (h1 _ (by simp)).2
  obtain ⟨θ, c2, v2, z2⟩ := k ψ hψ ψ1 fun x => (h1 _ (by simp)).2
  obtain ⟨i, hi⟩ : ∃ i, a (((η * θ) ∘ L.z - 1) i) ≠ 0 := by
    by_contra! H
    obtain ⟨J, hJ, -⟩ := (zv p E W hp ax L o _ (η * θ) θ ho (c1.mul c2) c2).2.1
    refine φ1 (MonoidHom.ext fun x => ?_)
    have := congrArg a (hJ (fun x => (η * θ) x - 1) ⟨(c1.mul c2).sub continuous_const, fun x y => by simp only [map_mul]; ring⟩ x)
    rw [map_sum, Finset.sum_eq_zero fun i _ => by rw [map_mul]; exact mul_eq_zero_of_right _ (H i)] at this
    simpa [v1, v2, sub_eq_zero] using this
  have m' : m ∈ CocycleSpan η a := z1.ge hm
  have b' : b ∈ CocycleSpan θ a := z2.ge hb
  clear hm hb
  induction m', b' using span_induction₂ with
  | mem_mem _ _ m' b' =>
    obtain ⟨m, hm, rfl⟩ := m'
    obtain ⟨b, hb, rfl⟩ := b'
    obtain ⟨u, hu⟩ := (zv p E W hp ax L o _ θ η ho c2 c1).2.2 m hm
    generalize (η * θ) ∘ L.z - 1 = δ at hi hu
    obtain ⟨v, hv⟩ : ∃ v, mu δ v = δ i * ∑ j, u j * b (L.z j) := by
      generalize ∑ j, u j * b (L.z j) = t
      obtain i | i := i
      · exact ⟨Pi.single (.inr i) t, by simp [mu, Pi.single_apply]⟩
      · exact ⟨Pi.single (.inl i) (-t), by simp [mu, Pi.single_apply]⟩
    obtain ⟨c, e1, e2, -⟩ := (hu (fun x => δ i * b x) ⟨continuous_const.mul hb.1, fun x y => by simp only [hb.2 x y]; ring⟩ v).1
      (by rw [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    exact ⟨fun x => (a (δ i))⁻¹ * a (c x), continuous_const.mul (ha.comp e1), fun x y => by simp only [e2, map_add, map_mul, v1, v2, Function.comp]; field_simp⟩
  | zero_left => exact ⟨0, continuous_const, by simp⟩
  | zero_right => exact ⟨0, continuous_const, by simp⟩
  | add_left _ _ _ _ _ _ s t | add_right _ _ _ _ _ _ s t =>
    obtain ⟨⟨c, s⟩, c', t⟩ := And.intro s t
    exact ⟨c + c', s.1.add t.1, fun x y => by simp only [Pi.add_apply, s.2 x y, t.2 x y]; ring⟩
  | smul_left r _ _ _ _ s | smul_right r _ _ _ _ s =>
    obtain ⟨c, s⟩ := s
    exact ⟨r • c, s.1.const_smul r, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, s.2 x y]; ring⟩

variable {U U' : Subgroup E} {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : U →* End (PadicAlgCl p) V} {π : (L.O → PadicAlgCl p) →ₗ[PadicAlgCl p] V}
theorem exists_section_cocycle_eq_add_smul_coboundary (h : L.IsCohomologyOfCharacter ψ U ρ π) (c : Continuous ψ) : π (characterCoboundary ψ) = 0 ∧ Module.Finite (PadicAlgCl p) (continuousCocycleSubmodule ψ) ∧
    ∃ σ : V →ₗ[PadicAlgCl p] (L.O → PadicAlgCl p), (∀ v, IsContinuousCocycle₃ ψ (σ v) ∧ π (σ v) = v) ∧ ∀ z, IsContinuousCocycle₃ ψ z → ∃ t : PadicAlgCl p, z = σ (π z) + t • characterCoboundary ψ := by
  obtain ⟨σ, hσ⟩ := (π ∘ₗ (continuousCocycleSubmodule ψ).subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun v => have ⟨z, a, b⟩ := h.2.2.1 v; ⟨⟨z, a⟩, b⟩)
  have e : ∀ v, π (σ v) = v := LinearMap.congr_fun hσ
  have k : ∀ z, IsContinuousCocycle₃ ψ z → ∃ t : PadicAlgCl p, z = σ (π z) + t • characterCoboundary ψ := fun z a =>
    (mem_span_singleton.1 ((h.2.2.2 _ ((continuousCocycleSubmodule ψ).sub_mem a (σ (π z)).2)).1.1 (by rw [map_sub, e, sub_self]))).imp fun t b => by exact sub_eq_iff_eq_add'.1 b.symm
  have := h.2.1.2.1
  refine ⟨(h.2.2.2 _ (cocycle_principal_of_continuous c)).1.2 (mem_span_singleton_self _), finiteDimensional_of_le (S₂ := LinearMap.range ((continuousCocycleSubmodule ψ).subtype ∘ₗ σ) ⊔ span _ {characterCoboundary ψ}) fun z a => ?_,
    (continuousCocycleSubmodule ψ).subtype ∘ₗ σ, fun v => ⟨(σ v).2, e v⟩, k⟩
  obtain ⟨t, b⟩ := k z a
  exact b ▸ add_mem_sup ⟨_, rfl⟩ (smul_mem _ t (mem_span_singleton_self _))
theorem sheaf_comp_inclusion (o : IsOpen (U' : Set E)) (l : U' ≤ U) (h : W.IsSheafRepresentation ρ) : W.IsSheafRepresentation (ρ.comp (Subgroup.inclusion l)) :=
  have c : Continuous (Subgroup.inclusion l) := continuous_subtype_val.subtype_mk _
  ⟨o, h.2.1, fun v => ⟨fun f => ((h.2.2 v).1 f).comp c, (c.tendsto' 1 1 rfl).eventually (h.2.2 v).2⟩⟩
theorem Sh_subrepresentation (h : W.IsSheafRepresentation ρ) (A : Submodule (PadicAlgCl p) V) (a : ∀ x, ∀ v ∈ A, ρ x v ∈ A) : W.IsSheafRepresentation (Representation.subrepresentation ρ A a) :=
  have := h.2.1
  ⟨h.1, inferInstance, fun v => ⟨fun f => have ⟨g, e⟩ := f.exists_extend; e ▸ (h.2.2 v).1 g, (h.2.2 v).2.mono fun _ e z => Subtype.ext (e z)⟩⟩
theorem cocycleExtension_add {c c' : U → V} (h : W.IsContinuousVanishingOnOpenFibre c) (h' : W.IsContinuousVanishingOnOpenFibre c') : W.IsContinuousVanishingOnOpenFibre fun x => c x + c' x :=
  ⟨fun l => by simp only [map_add]; exact (h.1 l).add (h'.1 l), (h.2.and h'.2).mono fun x e z => by simp only [e.1 z, e.2 z, add_zero]⟩
theorem exists_linearMap_splitting_extension [Pf E] (w1 : W1) (hp : p ≠ 2) (ax : W.Ax) {V' : Type} [AddCommGroup V'] [Module (PadicAlgCl p) V'] {ρ' : U →* End (PadicAlgCl p) V'} {w w' : ℝ}
    (s : W.IsSheafRepresentation ρ) (s' : W.IsSheafRepresentation ρ') (t : W.WeightsSatisfy ρ (· = w)) (t' : W.WeightsSatisfy ρ' (· = w')) (l : w' - 1 < w) (β : U → V' →ₗ[PadicAlgCl p] V)
    (c : ∀ x y, β (x * y) = ρ x ∘ₗ β y + β x ∘ₗ ρ' y) (n : ∀ v, W.IsContinuousVanishingOnOpenFibre (β · v)) : ∃ f : V' →ₗ[PadicAlgCl p] V, ∀ x : U, x.1 ∈ W.G → ∀ v, ρ x (f v) + β x v = f (ρ' x v) := by
  have b1 : β 1 = 0 := by simpa [End.one_eq_id] using c 1 1
  let R : U →* End (PadicAlgCl p) (V × V') := ⟨⟨fun x => ((ρ x).coprod (β x)).prod (ρ' x ∘ₗ .snd _ _ _), by ext <;> simp [b1]⟩, fun x y => by ext <;> simp [c]⟩
  have := s.2.1
  have := s'.2.1
  have k : ∀ {V₁ : Type} [AddCommGroup V₁] [Module (PadicAlgCl p) V₁] (f : V₁ →ₗ[PadicAlgCl p] V × V') {c : U → V₁}, W.IsContinuousVanishingOnOpenFibre c → W.IsContinuousVanishingOnOpenFibre fun x => f (c x) := fun f c h =>
    ⟨fun l => h.1 (l ∘ₗ f), h.2.mono fun x e z => by simp only [e z, map_zero]⟩
  obtain ⟨f, f1, f2⟩ := (w1 p E W hp ax U _ _ _ R ρ ρ' w w' s s' t t').2 (.inl _ _ _) (.snd _ _ _) ⟨s.1, inferInstance, fun v => by
    convert cocycleExtension_add (k (.inl _ _ _) (cocycleExtension_add (s.2.2 v.1) (n v.2))) (k (.inr _ _ _) (s'.2.2 v.2)) using 2
    ext <;> simp [R]; abel⟩ l LinearMap.inl_injective .inl_snd LinearMap.snd_surjective fun x => ⟨by ext <;> simp [R], by ext <;> simp [R]⟩
  refine ⟨.fst _ _ _ ∘ₗ f, fun x hx v => ?_⟩
  have := congrArg Prod.fst (LinearMap.congr_fun (f2 x (.inl hx)) v)
  simpa [R, show (f v).2 = v from LinearMap.congr_fun f1 v] using this
end ProPGrothendieck.MarkedExtensions₂.B

import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanRationality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanInertiaFiltration
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.HerbrandFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Unitarisation

open NumberField MeasureTheory Set Matrix RamanujanSelberg
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Weil.Numbers QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
namespace Lower

theorem isChar {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {d : ℕ} (r : G →* GL (Fin d) ℂ) : IsChar d fun σ => (r σ).val.trace := by
  obtain ⟨P, hP⟩ := LanglandsGroupStatements.unitarization_by_averaging _ d r (toFinite _)
  exact ⟨(Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r), continuous_of_discreteTopology, hP, fun σ => trace_units_conj _ _⟩

theorem sub {p : Nat.Primes} {Γ G : Type} [Group Γ] [Fintype Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Group G] [Fintype G] (w : WeilGroup p →* Γ) (cw : Continuous w)
    (c : G →* Γ) (inj : Function.Injective c) (L : ℕ → Subgroup Γ) (h0 : (WeilGroup.inertia p).map w = L 0) (int : ∀ h : Γ → ℝ, h 1 = 0 →
      ∫ s in Ioi (1 : ℝ), ∫ τ, h (w τ) ∂prob (WeilGroup.ramificationGroup p s) = ∑ᶠ i : ℕ, (∑ σ : L (i + 1), h σ) / Nat.card (L 0))
    {d : ℕ} (r : G →* GL (Fin d) ℂ) {Θ : Local.LG p → ℂ} (hΘ : ∀ τ σ, w τ = c σ → Θ (τ, 1) = (r σ).val.trace) :
    EpsilonFactors₂.swanIntegral (WeilGroup.inertia p ⊓ c.range.comap w) Θ = ∑ᶠ i : ℕ, (∑ σ : (L (i + 1)).comap c, ((d : ℂ) - (r σ).val.trace).re) / Nat.card ((L 0).comap c) := by
  let h : Γ → ℝ := Function.extend c (fun σ => ((d : ℂ) - (r σ).val.trace).re) 0
  have on : ∀ σ, h (c σ) = _ := inj.extend_apply _ _
  have off : ∀ x, x ∉ c.range → h x = 0 := Function.extend_apply' _ _
  have ch := isChar (r.comp (MonoidHom.ofInjective inj).symm.toMonoidHom)
  have nn : ∀ x, 0 ≤ h x := fun x => by
    by_cases m : x ∈ c.range
    · obtain ⟨σ, rfl⟩ := m
      simpa [on] using (Complex.re_le_norm _).trans (ch.norm_le (MonoidHom.ofInjective inj σ))
    · exact (off x m).ge
  have one : Θ 1 = d := (hΘ 1 1 (by simp)).trans (by simp)
  have cm : Nat.card ((L 0).comap c) * (WeilGroup.inertia p ⊓ c.range.comap w).relIndex (WeilGroup.inertia p) = Nat.card (L 0) := by
    rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_comap, h0, ← Subgroup.card_map_of_injective inj, Subgroup.map_comap_eq, ← Subgroup.inf_relIndex_right,
      ← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left, Subgroup.relIndex_mul_relIndex _ _ _ bot_le inf_le_right]
  have e0 := Nat.pos_of_mul_pos_left (cm ▸ Nat.card_pos)
  have ch' : Continuous fun τ => h (w τ) := (continuous_of_discreteTopology (f := h)).comp cw
  obtain ⟨n, e⟩ := EpsilonFactors₂.CondK.wild EpsilonFactors₂.s_codim EpsilonFactors₂.herbrandIntegralFormula_holds ⟨isOpen_inertia.inter ((isOpen_discrete (c.range : Set Γ)).preimage cw), inf_le_left⟩ rfl e0 (d := d) (F := Θ) (by
    convert ch.comp ((w.comp (WeilGroup.inertia p ⊓ c.range.comap w).subtype).codRestrict _ fun τ => τ.2.2) ((cw.comp continuous_subtype_val).subtype_mk _) using 2 with τ
    exact hΘ _ _ (MonoidHom.apply_ofInjective_symm inj ⟨_, τ.2.2⟩).symm) ch' (fun τ ⟨_, σ, k⟩ => by rw [← k, on, one, hΘ τ σ k.symm]) fun τ a b => off _ fun m => b ⟨a, m⟩
  have i := (isFiltration_ram p).descends.integral_spread ⟨ch'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun τ => nn _)).2 (e ▸ ENNReal.ofReal_lt_top)⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun τ => nn _) ch'.aestronglyMeasurable, e, ENNReal.toReal_ofReal (by positivity), int h (by simpa using on 1),
    div_eq_iff (by positivity), finsum_mul] at i
  refine i.trans (finsum_congr fun i => ?_)
  rw [← cm, Nat.cast_mul, ← div_div, div_mul_cancel₀ _ (by positivity)]
  congr 1
  refine (Fintype.sum_of_injective (fun σ : (L (i + 1)).comap c => (⟨c σ, σ.2⟩ : L (i + 1))) (fun _ _ k => Subtype.ext (inj (congrArg Subtype.val k))) _ _ (fun x m => off _ ?_) fun σ => (on σ).symm).symm
  rintro ⟨σ, k⟩
  exact m ⟨⟨σ, Subgroup.mem_comap.2 (k ▸ x.2)⟩, Subtype.ext k⟩

theorem sums (c f : ℕ → ℕ) {d n : ℕ} (c0 : c 0 ≠ 0) (z : ∀ i, n ≤ i → f i = d) :
    ((∑ᶠ i, (c i : ℚ) / c 0 * (d - f i) : ℚ) : ℝ) = (∑ᶠ i, (c (i + 1) : ℝ) * (d - f (i + 1)) / c 0) + d - f 0 := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun i k => by_contra fun l => k (by simp [z i (by simp at l; omega)]),
    finsum_eq_sum_of_support_subset (s := Finset.range n) _ fun i k => by_contra fun l => k (by simp [z (i + 1) (by simp at l; omega)]), Finset.sum_range_succ']
  push_cast
  rw [div_self (Nat.cast_ne_zero.2 c0), add_sub_assoc]
  simp only [mul_div_right_comm, one_mul]

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {d : ℕ} (r : Gal(E/K) →* GL (Fin d) ℂ) (P : Pl E)
theorem mem_fixed (i : ℕ) (v) : v ∈ fixed r P i ↔ ∀ τ : lower K P i, (((Units.coeHom _).comp r).comp (lower K P i).subtype) τ *ᵥ v = v := by
  simp [fixed, sub_eq_zero]
theorem fixed_top {i} (h : lower K P i = ⊥) : Module.finrank ℂ (fixed r P i) = d := by
  rw [show fixed r P i = ⊤ by simp [fixed, h]]; simp
end Lower
open Lower ClassicalNewforms.Lower

theorem s_lower : St_lower := fun K E _ _ _ _ _ _ d r p t P Θ hP hΘ => by
  obtain ⟨ν, ι, e⟩ := Twisted.DecompositionGroups₂.exists_factor t
  obtain ⟨E', φ, hφ⟩ : ∃ (E' : IntermediateField ℚ GaussianFoundations.Motives.Qbar) (φ : E ≃ₐ[ℚ] E'), ∀ x, ι (φ x) = t x := ⟨ν.fieldRange, AlgEquiv.ofInjectiveField ν, e⟩
  have := NumberField.of_ringEquiv _ _ φ.toRingEquiv
  have := IsGalois.of_algEquiv φ
  let c : Gal(E/K) →* Gal(E'/ℚ) := φ.autCongr.toMonoidHom.comp ⟨⟨AlgEquiv.restrictScalars ℚ, rfl⟩, fun _ _ => rfl⟩
  have hc : ∀ σ x, c σ (φ x) = φ (σ x) := fun σ x => congrArg (fun y => φ (σ y)) (φ.symm_apply_apply x)
  have inj : Function.Injective c := fun σ τ k => AlgEquiv.ext fun x => φ.injective (by rw [← hc, k, hc])
  have hw : ∀ τ x, ι (wl ι E' τ (φ x)) = τ • t x := fun τ x => 
    hφ x ▸ (congrArg ι (AlgEquiv.restrictNormal_commutes (res ι τ) E' (φ x))).trans (res_apply ι τ _)
  have hJ : EpsilonFactors₂.inert (t.comp (algebraMap K E)) = WeilGroup.inertia p ⊓ c.range.comap (wl ι E') := congrArg (_ ⊓ ·) (Subgroup.ext (K := c.range.comap (wl ι E')) fun τ => Subgroup.mem_iInf.trans
    ⟨fun k => ⟨{ φ.autCongr.symm (wl ι E' τ) with commutes' := fun x => t.injective (by simpa [← hφ] using (hw τ _).trans (k x)) }, φ.autCongr.apply_symm_apply _⟩,
      fun ⟨σ, k⟩ x => (hw τ _).symm.trans (by rw [← k, hc, hφ, σ.commutes]; rfl)⟩)
  let ψ := RingOfIntegers.mapRingEquiv φ.toRingEquiv
  have hQ : P.asIdeal = (place (ι.comp E'.val)).map ψ.symm := Ideal.ext fun x => by rw [Ideal.map_symm, hP, ← hφ]; rfl
  have hL : ∀ i, (ClassicalNewforms.lower (place (ι.comp E'.val)) i).comap c = lower K P i := fun i => Subgroup.ext fun σ => by
    refine ψ.surjective.forall.trans (forall_congr' fun x => ?_)
    rw [hQ, ← Ideal.map_pow, Ideal.map_symm, show c σ • ψ x = ψ (σ • x) from RingOfIntegers.ext (hc σ x), ← map_sub]
    rfl
  obtain ⟨n, hn⟩ := exists_bot ι E'
  rw [hJ, sub _ (continuous_weilGroup_map ι E') c inj _ (map_inertia ι E') (integral_eq ι E') r fun τ σ k => hΘ _ _ fun x => by rw [← hw, k, hc, hφ], exponent,
    sums (fun i => Nat.card (lower K P i)) _ Nat.card_pos.ne' fun i l => fixed_top r P (by rw [← hL, hn i l, MonoidHom.comap_bot, c.ker_eq_bot_iff.2 inj]), hL]
  congr 4 with i
  rw [← ClassicalNewforms.SwanExponentTraces.sum_trace_one _ (mem_fixed r P (i + 1))]
  congr 1
  exact Fintype.sum_equiv (MulEquiv.subgroupCongr (hL _)).toEquiv _ _ fun _ => rfl

end GeneralLinearForms.Least

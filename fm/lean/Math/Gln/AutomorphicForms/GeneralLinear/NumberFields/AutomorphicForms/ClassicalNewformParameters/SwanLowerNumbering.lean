import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CompactSubgroupMeans

open NumberField MeasureTheory Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Weil.Numbers QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Lower
variable {p : ℕ} [hp : Fact p.Prime] (e : Qbar →ₐ[ℚ] PadicAlgCl p) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]

abbrev wl : WeilGroup p →* Gal(E/ℚ) := (AlgEquiv.restrictNormalHom E).comp (res e)

theorem continuous_weilGroup_map : Continuous (wl e E) := (InfiniteGalois.restrictNormalHom_continuous E).comp (continuous_res e)

theorem smul_eq (g : GalQ) (x : 𝓞 E) : (((AlgEquiv.restrictNormalHom E g • x : 𝓞 E) : E) : Qbar) = g x := AlgEquiv.restrictNormal_commutes g E x

def InertiaSubgroupOfExtension : Subgroup (WeilGroup p) := (wl e E).ker ⊓ WeilGroup.ramificationGroup p 0

theorem isOpen_inertiaSubgroupOfExtension : IsOpen (InertiaSubgroupOfExtension e E : Set (WeilGroup p)) := ((isOpen_discrete {1}).preimage (continuous_weilGroup_map e E)).inter (isFiltration_ram p).isOpen

theorem card_mul (s : ℝ) : Nat.card ((WeilGroup.ramificationGroup p s).map (wl e E)) * (WeilGroup.ramificationGroup p s ⊔ InertiaSubgroupOfExtension e E).relIndex (WeilGroup.ramificationGroup p 0) = Nat.card ((WeilGroup.inertia p).map (wl e E)) := by
  have h := isFiltration_ram p
  have k : ∀ s, Nat.card ((WeilGroup.ramificationGroup p s).map (wl e E)) = (InertiaSubgroupOfExtension e E).relIndex (WeilGroup.ramificationGroup p s) := fun s => by
    rw [← Subgroup.relIndex_ker, InertiaSubgroupOfExtension, ← Subgroup.inf_relIndex_right (_ ⊓ _), inf_assoc, inf_eq_right.2 (h.le s), Subgroup.inf_relIndex_right]
  rw [← ram_zero, k, k]; exact h.index_mul inf_le_right s

theorem core (σ : Gal(E/ℚ)) (n : σ ≠ 1) : ∃ m : ℕ, (∀ i, σ ∈ lower (place (e.comp E.val)) i ↔ i + 1 ≤ m) ∧ ∀ t > 0, σ ∈ (WeilGroup.ramificationGroup p t).map (wl e E) ↔
    psi (WeilGroup.ramificationGroup p) (InertiaSubgroupOfExtension e E) t / Nat.card ((WeilGroup.inertia p).map (wl e E)) ≤ (m : ℝ) / Nat.card (lower (place (e.comp E.val)) 0) := by
  obtain ⟨θ, c, unit, mc⟩ := exists_generator _ hp.out.ne_zero (prime_mem (e.comp E.val))
  have h := isFiltration_ram p
  have inj : ∀ g g' : GalQ, AlgEquiv.restrictNormalHom E g = AlgEquiv.restrictNormalHom E g' ↔ g θ = g' θ := fun g g' => by
    rw [MonoidHom.eq_iff, IntermediateField.restrictNormalHom_ker, fixing_eq unit mc, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; rfl
  have nm : ∀ (g : GalQ) (x : 𝓞 E), ‖(e.comp E.val) ((AlgEquiv.restrictNormalHom E g • x - x : 𝓞 E) : E)‖ = ‖e (g x) - e x‖ := fun g x => by
    rw [← smul_eq E g x, ← map_sub]; rfl
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Qbar σ
  obtain ⟨m, h1, h2⟩ := exists_order (e.comp E.val) (x := AlgEquiv.restrictNormalHom E g • θ - θ) fun z => n (by
    rw [← map_one (AlgEquiv.restrictNormalHom E : GalQ →* _), inj, ← smul_eq, sub_eq_zero.1 z]; rfl)
  refine ⟨m, fun i => ⟨fun k => (h1 _).1 (k θ), fun k x => (mem_iff _ _ _).2 ?_⟩, fun t pos => ?_⟩
  · rw [← h1, mem_iff, nm] at k
    exact (nm g x).trans_le ((norm_sub_le unit mc g x).trans k)
  have N0 : (0 : ℝ) < Nat.card ((WeilGroup.inertia p).map (wl e E)) := by exact_mod_cast Nat.card_pos
  have := mem_orbit_iff unit mc g pos (ψ := psi (WeilGroup.ramificationGroup p) (InertiaSubgroupOfExtension e E) t / Nat.card ((WeilGroup.inertia p).map (wl e E))) (by
    rw [psi, ← intervalIntegral.integral_div]
    congr 1; ext r
    have N1 : (0 : ℝ) < Nat.card ((WeilGroup.ramificationGroup p r).map (wl e E)) := by exact_mod_cast Nat.card_pos
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.comap_ker, Subgroup.relIndex_ker, div_eq_iff N0.ne', eq_inv_mul_iff_mul_eq₀ N1.ne']
    exact_mod_cast card_mul e E r) (div_pos (pos.trans_le (h.le_psi (isOpen_inertiaSubgroupOfExtension e E) pos.le)) N0)
  rw [← nm, h2, Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.out.one_lt), neg_div, neg_le_neg_iff] at this
  rw [← this]
  simp only [Subgroup.mem_map, MonoidHom.comp_apply, inj]

theorem map_inertia : (WeilGroup.inertia p).map (wl e E) = lower (place (e.comp E.val)) 0 := by
  choose! m h using core e E
  ext σ
  obtain rfl | n := eq_or_ne σ 1
  · simp [one_mem]
  have N0 : (1 : ℝ) ≤ Nat.card ((WeilGroup.inertia p).map (wl e E)) := by exact_mod_cast Nat.card_pos
  have g0 : (1 : ℝ) ≤ Nat.card (lower (place (e.comp E.val)) 0) := by exact_mod_cast Nat.card_pos
  have l := inv_le_one_of_one_le₀ g0
  have := (h σ n).2 (Nat.card (lower (place (e.comp E.val)) 0) : ℝ)⁻¹ (by positivity)
  rw [(isFiltration_ram p).psi_start l, ram_start l, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv, div_le_div_iff_of_pos_right (by positivity)] at this
  rw [this, (h σ n).1, zero_add]
  exact ⟨fun k => by exact_mod_cast (inv_pos.2 (one_pos.trans_le N0)).trans_le k, fun k => (inv_le_one_of_one_le₀ N0).trans (by exact_mod_cast k)⟩

theorem exists_bot : ∃ n, ∀ i ≥ n, lower (place (e.comp E.val)) i = ⊥ := by
  choose! m h using core e E
  refine ⟨Finset.univ.sup m, fun i l => eq_bot_iff.2 fun σ k => by_contra fun n => ?_⟩
  have := ((h σ n).1 i).1 k
  have := Finset.le_sup (f := m) (Finset.mem_univ σ)
  omega

theorem integral_eq [SecondCountableTopology (WeilGroup p)] (h : Gal(E/ℚ) → ℝ) (h1 : h 1 = 0) : ∫ s in Ioi (1 : ℝ), ∫ τ, h (wl e E τ) ∂prob (WeilGroup.ramificationGroup p s) =
    ∑ᶠ i : ℕ, (∑ σ : lower (place (e.comp E.val)) (i + 1), h σ) / Nat.card (lower (place (e.comp E.val)) 0) := by
  choose! m hm using core e E
  have f := isFiltration_ram p
  have cm := card_mul e E
  rw [map_inertia] at hm cm
  have g0 : (0 : ℝ) < Nat.card (lower (place (e.comp E.val)) 0) := by exact_mod_cast Nat.card_pos
  simp only [div_le_div_iff_of_pos_right g0] at hm
  generalize Nat.card (lower (place (e.comp E.val)) 0) = g at g0 cm
  have sl := slope f (isOpen_inertiaSubgroupOfExtension e E)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => ∑ σ, (if psi (WeilGroup.ramificationGroup p) (InertiaSubgroupOfExtension e E) s ≤ m σ then
    ((WeilGroup.ramificationGroup p s ⊔ InertiaSubgroupOfExtension e E).relIndex (WeilGroup.ramificationGroup p 0) : ℝ) else 0) * (h σ / g)) fun s (l : 1 < s) => ?_,
    integral_finsetSum _ fun σ _ => (sl _).1.mul_const _]
  · have e1 : ∀ i, (∑ σ : lower (place (e.comp E.val)) (i + 1), h σ) / g = ∑ σ, if i ∈ Finset.range (m σ - 1) then h σ / g else 0 := fun i => by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ lower (place (e.comp E.val)) (i + 1))) (by simp), Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      obtain rfl | n := eq_or_ne σ 1
      · simp [h1]
      simp only [(hm σ n).1, Finset.mem_range, Nat.lt_sub_iff_add_lt, Nat.succ_le_iff, ite_div, zero_div]
    simp only [e1, integral_mul_const, (sl _).2]
    have sp : ∀ σ, Function.support (fun i => if i ∈ Finset.range (m σ - 1) then h σ / g else 0) ⊆ Finset.range (m σ - 1) := fun σ i k => by_contra fun n => k (ite_eq_right n)
    rw [finsum_sum_comm _ _ fun σ _ => (Finset.finite_toSet _).subset (sp σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (sp σ), Finset.sum_ite_of_true fun _ => id]
    simp
  refine (mean _ (continuous_weilGroup_map e E) (f.compact s) h).trans (Finset.sum_congr rfl fun σ _ => ?_)
  obtain rfl | n := eq_or_ne σ 1
  · simp [h1]
  have N1 : (0 : ℝ) < Nat.card ((WeilGroup.ramificationGroup p s).map (wl e E)) := by exact_mod_cast Nat.card_pos
  rw [ite_mul, zero_mul]
  refine if_congr ((hm σ n).2 s (one_pos.trans l)) ?_ rfl
  have : (Nat.card ((WeilGroup.ramificationGroup p s).map (wl e E)) : ℝ) * (WeilGroup.ramificationGroup p s ⊔ InertiaSubgroupOfExtension e E).relIndex (WeilGroup.ramificationGroup p 0) = g := by exact_mod_cast cm s
  rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ N1.ne', ← mul_assoc, this, mul_div_cancel₀ _ g0.ne']

end Lower
open Lower

theorem s_lower : St_lower := fun p e E _ _ => ⟨map_inertia e E, fun d F h hF k => by
  have f := isFiltration_ram p
  rw [← integral_eq e E h (by simpa [Prod.mk_one_one] using (k 1 (one_mem _)).symm), EpsilonFactors₂.swanIntegral]
  congr 1; ext s
  have i := integrable_prob (f.compact s) (hF.continuous.comp (.prodMk_left 1))
  rw [EpsilonFactors₂.codim, ← ram_zero, f.up_self, ← integral_congr_ae ((ae_prob (f.compact s)).mono fun τ m => k τ (ram_zero (p := p) ▸ f.le s m))]
  refine .symm ((integral_re ((integrable_const _).sub' i)).trans ?_)
  rw [integral_sub (integrable_const _) i]
  simp⟩

end GeneralLinearForms.ClassicalNewforms

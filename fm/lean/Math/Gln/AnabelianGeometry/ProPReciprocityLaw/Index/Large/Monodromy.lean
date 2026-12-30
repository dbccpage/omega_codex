import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Limits
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Fibres
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Specialisations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Topology Matrix Family Family.Varieties ProP.Count

variable {p l g r e m : ℕ} [Fact p.Prime] [Fact l.Prime] {B : Mat g ℂ} {R : Summand B r} {τ σ σ' : ℂ ≃+* ℂ}
  {ι : ℂ ≃+* ℂ_[p]} (κ : ℂ ≃+* ℂ_[l]) {G : Finset ℂ} {ψ : ℂ → ℂ} {t : Fin (m + 1) → ℂ}

theorem tendsto_of_toZModPow {x : ℤ_[l]} {y : ℕ → ℤ} (h : ∀ a, x.toZModPow a = y a) :
    Tendsto (fun a => (y a : ℤ_[l])) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
  rw [← norm_pow, Padic.norm_p_pow, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
  simp [h]

theorem norm_inv_natCast_le (b : ℕ) : ‖(b : ℂ_[l])⁻¹‖ ≤ b := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (mod_cast hb), Padic.valuation_natCast, _root_.zpow_neg, inv_inv]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hb) pow_padicValNat_dvd

variable (R τ e) in
def conjugates (σ : ℂ ≃+* ℂ) (i : Fin (e + 1)) : Mat r ℂ_[l] := shift τ i (R.rep κ) σ

variable (R τ e ι G) in
structure IsBase : Prop where
  isPeriodMatrix : IsPeriodMatrix B
  subset : ∀ i : Fin (e + 1), ⇑(τ ^ i.val) '' moduli B ⊆ G
  fixes : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → Package.FixesConjugates B τ e σ
  small : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → ∀ i, HasLogarithm (conjugates e R τ ι σ i)
  lifts : ∀ ψ, IsSpecialisation G ψ → ∀ σ' : ℂ ≃+* ℂ, (∀ c ∈ G, σ' (ψ c) = ψ c) → ∃ σ, Lifts G ψ σ σ'

theorem fixes_of_mem (h : σ ∈ decompositionSet G ψ) : ∀ c ∈ G, σ c = c := h.choose_spec.1

namespace IsBase
variable (base : IsBase e R τ ι G) (hl : l ≠ 2)
include base hl

theorem map_one : conjugates e R τ κ 1 = 1 :=
  funext fun _ => by simpa [conjugates, shift] using rep_one R κ hl base.isPeriodMatrix

theorem map_mul (h : ∀ c ∈ G, σ c = c) (h' : ∀ c ∈ G, σ' c = c) :
    conjugates e R τ κ (σ * σ') = conjugates e R τ κ σ * conjugates e R τ κ σ' := funext fun i => by
  simpa [conjugates, shift, mul_assoc] using rep_mul R κ hl base.isPeriodMatrix (base.fixes σ h i) (base.fixes σ' h' i)

theorem mul_map_inv (h : ∀ c ∈ G, σ c = c) : conjugates e R τ κ σ * conjugates e R τ κ σ⁻¹ = 1 := by
  rw [← base.map_mul κ hl (σ' := σ⁻¹) h fun c hc => σ.symm_apply_eq.2 (h c hc).symm, mul_inv_cancel, base.map_one κ hl]

theorem isUnit (h : σ ∈ decompositionSet G ψ) : IsUnit (conjugates e R τ κ σ) :=
  Pi.isUnit_iff.2 fun i => .of_mul_eq_one _ (congrFun (base.mul_map_inv κ hl (fixes_of_mem h)) i)

variable {Ω : Fin (e + 1) → Mat g ℂ} {ε : Fin (e + 1) → Mat (g + g) ℂ} {Γ : Subgroup (Fin (e + 1) → GL (Fin (g + g)) ℤ)}
  (hψ : IsSpecialisation G ψ) (fibre : ∀ i, IsFibre R (τ ^ i.val) G ψ (Ω i) (ε i))
  (monodromy : IsMonodromyGroup (geometricGalois t (ψ '' G)) Ω Γ)
include hψ fibre monodromy

theorem exists_frames : ∃ Φ : ∀ i, Frame r ((ε i).map κ), (∀ γ i, Commute (standard ℂ_[l] Γ γ i) ((ε i).map κ)) ∧
    (∀ γ, blocks Γ Φ γ ∈ conjugates e R τ κ '' geometricLifts G ψ t) ∧
    envelope (conjugates e R τ κ '' geometricLifts G ψ t) ≤ envelope (Set.range (blocks Γ Φ)) := by
  choose Φ hΦ using fun i => (fibre i).exists_frame κ hl
  refine ⟨Φ, and_assoc.1 ⟨forall_and.1 fun γ => ?_, envelope_le_of_tendsto ?_⟩⟩
  · obtain ⟨σ', mem, h⟩ := (monodromy l hl).1 γ γ.2
    obtain ⟨σ, k⟩ := base.lifts ψ hψ σ' fun c hc => mem ⟨_, .inl (.inr ⟨c, hc, rfl⟩)⟩
    have (i : Fin (e + 1)) := hΦ i σ σ' k
    simp only [tate_eq hl (fibre _).isPeriodMatrix (h _), extend_intCast] at this
    exact ⟨fun i => (this i).1, σ, ⟨σ', mem, k⟩, funext fun i => (this i).2.symm⟩
  rintro _ ⟨σ, ⟨σ', mem, k⟩, rfl⟩
  choose γ hγ congruent using (monodromy l hl).2 σ' mem
  refine ⟨base.isUnit κ hl ⟨σ', k⟩, _, fun a => ⟨⟨γ a, hγ a⟩, rfl⟩, tendsto_pi_nhds.2 fun i => ?_⟩
  have limit : Tendsto (fun a => (γ a i).val.map (Int.cast : ℤ → ℤ_[l])) atTop (𝓝 (tate l (Ω i) σ')) :=
    tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => tendsto_of_toZModPow fun a => congrFun₂ (congruent a i) x y
  have := ((Φ i).continuous_block.tendsto _).comp limit
  simp only [Function.comp_def, extend_intCast, (hΦ i σ σ' k).2] at this
  exact this

variable [Nontrivial (Fin r)] (hp : p ≠ 2) (ht : Set.range t ⊆ ψ '' G)
  (large : ∀ i, IsLargeAt (conjugates e R τ ι '' decompositionSet G ψ) i)
include hp ht large

omit hl in
theorem isLargeAt {i} (moves : ¬∀ γ ∈ Γ, IsHom (Ω i) (Ω i) (γ i).val) (Φ' : ∀ i, Frame r ((ε i).map κ)) :
    IsLargeAt (Set.range (blocks Γ Φ')) i := by
  obtain ⟨Φ, commute, mem, dense⟩ := base.exists_frames ι hp hψ fibre monodromy
  obtain ⟨γ, hγ⟩ : ∃ γ, traceless (blocks Γ Φ γ i) ≠ 0 := by
    refine not_forall.1 fun scalar => moves fun γ hγ => ?_
    obtain ⟨c, hc⟩ : ∃ c : ℂ_[p], (Φ i).block (standard _ Γ ⟨γ, hγ⟩ i) = c • 1 :=
      ⟨_, sub_eq_zero.1 ((traceless_apply _).symm.trans (scalar _))⟩
    have := congrArg (· * (Φ i).proj) ((Φ i).incl_mul_block (commute ⟨γ, hγ⟩ i)).symm
    simp only [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc, Frame.incl_mul_proj] at this
    refine (fibre i).isHom _ (ι.symm c) (Matrix.map_injective ι.injective ?_)
    simpa [Matrix.map_mul, Matrix.map_smul', Function.comp_def, standard_apply] using this
  obtain ⟨σ, hσ, eq⟩ := mem γ
  obtain ⟨X, hX, hi⟩ := exists_mem_tangent (Set.mem_image_of_mem (conjugates e R τ ι) hσ)
    (base.isUnit ι hp (geometricLifts_subset hσ)) (base.small σ (fixes_of_mem (geometricLifts_subset hσ))) (eq ▸ hγ)
  refine (((large i).of_normal (Set.forall_mem_image.2 fun _ => base.isUnit ι hp) ?_ hX hi).mono dense).transfer
    (ι.symm.trans κ) (fun i => by ext; simp) Φ'
  rintro _ ⟨d, hd, rfl⟩ _ ⟨n, hn, rfl⟩
  have conj := conj_mem_geometricLifts ht hd hn
  refine ⟨_, ⟨_, conj, rfl⟩, ?_⟩
  rw [← base.map_mul ι hp (fixes_of_mem hd) (fixes_of_mem (geometricLifts_subset hn)),
    ← base.map_mul ι hp (fixes_of_mem (geometricLifts_subset conj)) (fixes_of_mem hd), inv_mul_cancel_right]

theorem exists_realises {b M : ℕ} (hb : b ≠ 0) (kills : KillsDiscriminant b Γ) {I : Set (Fin (e + 1))}
    (moves : ∀ i ∈ I, ¬∀ γ ∈ Γ, IsHom (Ω i) (Ω i) (γ i).val) {i} (hi : i ∈ I) {f : Module.End ℂ_[l] (Mat r ℂ_[l])}
    (hf : ∀ X, (f X).trace = 0)
    (bound : ∀ γ γ', R.block κ γ * R.block κ γ' = 1 → ‖pairing f (adjoint (R.block κ γ))‖ ≤ M) :
    ∃ c : (ℂ ≃+* ℂ) →₀ ℂ_[l], Realises (fun i => shift τ i (R.rep κ)) (Fin.val '' I) c i f ∧
      ∀ σ ∈ c.support, σ ∈ geometricLifts G ψ t ∧ ‖c σ‖ ≤ b * M := by
  classical
  obtain ⟨Φ, commute, mem, -⟩ := base.exists_frames κ hl hψ fibre monodromy
  choose lift mem eq using mem
  have large' (i) (hi : i ∈ I) := base.isLargeAt κ hψ fibre monodromy hp ht large (moves i hi) Φ
  obtain ⟨s, c, formula⟩ := (large' i hi).exists_formula commute kills hf
  refine ⟨∑ α ∈ s, .single (lift α.2) ((b : ℂ_[l])⁻¹ * (c α * pairing f (adjoint (blocks Γ Φ α.1 i)))), ?_,
    fun σ hσ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨j, hj, rfl⟩ X hX
    change Finsupp.linearCombination ℂ_[l] (fun σ => adjoint (conjugates e R τ κ σ j) X) _ = _
    simp only [map_sum, Finsupp.linearCombination_single, eq, mul_smul (b : ℂ_[l])⁻¹, ← Finset.smul_sum,
      formula j (large' j hj) X hX, inv_smul_smul₀ (Nat.cast_ne_zero (R := ℂ_[l]) |>.2 hb), Fin.val_inj]
  · obtain ⟨α, -, h⟩ := Finsupp.mem_support_finsetSum σ hσ
    exact ((Finsupp.mem_support_single ..).1 h).1 ▸ mem α.2
  · rw [Finset.sum_apply']
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun α _ => ?_
    rw [Finsupp.single_apply, ← eq]
    split_ifs
    · exact norm_mul_le_of_le (norm_inv_natCast_le b) ((norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one ..)
        (bound _ _ (congrFun (base.mul_map_inv κ hl (fixes_of_mem (geometricLifts_subset (mem α.1)))) i))).trans
          (one_mul _).le)
    · exact norm_zero.trans_le (by positivity)

end IsBase

end MainClauses.AnabelianReciprocity.ProP.Index.Large

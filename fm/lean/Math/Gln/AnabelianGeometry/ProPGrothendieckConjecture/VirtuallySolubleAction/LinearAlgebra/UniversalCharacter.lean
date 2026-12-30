import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {V U I K : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Fintype I] [Fintype K]
  {x : I → U} {χ : U →* MvPowerSeries I ℤ_[p]} {z : K → V} {κ : V →* MvPowerSeries K ℤ_[p]}
omit [IsTopologicalGroup V] in
theorem exists_continuous_mvPowerSeries_hom_comp_eq (v : IsUniversalCharacterBasis z κ) {J : Type} (c : V →* MvPowerSeries J ℤ_[p]) (d : Continuous c) (h : ∀ k, constantCoeff (c (z k)) = 1) :
    ∃ s : MvPowerSeries K ℤ_[p] →+* MvPowerSeries J ℤ_[p], Continuous s ∧ ∀ y, s (κ y) = c y := by
  obtain ⟨s, a, b⟩ := exists_continuous_eval_mvPowerSeries (fun k => c (z k) - 1) (by simp [h])
  exact ⟨s, a, mem_closed_subgroup_of_generators_mem₄ v ((s.toMonoidHom.comp κ).eqLocus c) (isClosed_eq (a.comp v.2.2.2.1) d) fun i => show s (κ _) = _ by simp [v.2.2.2.2.1, b]⟩
def universalBoundedCharacter (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] : V →* Br p V where
  toFun y := ⟨fun Ψ => Ψ.1 y, Algebra.subset_adjoin ⟨fun ψ => ψ y, Submodule.subset_span ⟨fun _ => .single y 1, fun ψ _ => by simp⟩, rfl⟩⟩
  map_one' := boundedFunctionRing_ext fun Ψ => Ψ.1.map_one
  map_mul' a b := boundedFunctionRing_ext fun Ψ => Ψ.1.map_mul a b
theorem exists_retraction_onto_coordinate_zeros (u : IsUniversalCharacterBasis x χ) (v : IsUniversalCharacterBasis z κ) (br : ∀ φ, φ ∈ BoundedCharacterFunctions p V ↔ φ ∘ Subtype.val ∈ Br p V) {θ : U →* Br p V} {j : U → V} {r : V →* U} {ζ} (m : ζ ∈ FiniteOrderCharacters₂ p U) (cj : Continuous j) (cr : Continuous r)
    (rj : ∀ y, r (j y) = y) (h : ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y) (T : Set I) : ∃ σ : ContinuousCharacterPoint p V → ContinuousCharacterPoint p V, (∀ Ψ i, vl (σ Ψ) (θ (x i)) = if i ∈ T then 1 else vl Ψ (θ (x i))) ∧
      ∀ f, ∃ f', (∀ Ψ, vl Ψ f' = vl (σ Ψ) f) ∧ f - f' ∈ Ideal.span ((θ ∘ x - 1) '' T) := by
  obtain ⟨μ, o⟩ := exists_isUniversalCharacterBasis_prod v u
  obtain ⟨F, cF, hF⟩ := exists_continuous_ringHom_comp_eq o (fv_holds₂ v) (θ := (universalBoundedCharacter p V).coprod θ) (j := fun y => y.1 * j y.2) (ζ := ζ.comp (.snd _ _)) (by fun_prop) (IsLocallyConstant.comp_continuous (g := ζ) (f := Prod.snd) m continuous_snd)
    fun Ψ y => by rw [MonoidHom.coprod_apply, map_mul, h, map_mul, mul_assoc]; rfl
  replace hF : ∀ y, F (μ y) = universalBoundedCharacter p V y.1 * θ y.2 := DFunLike.congr_fun hF
  have fx : ∀ i, F (1 + X (.inr i)) = θ (x i) := fun i => by rw [← o.2.2.2.2.1, hF]; simp
  have : CompactSpace (MvPowerSeries (K ⊕ I) ℤ_[p]) := Pi.compactSpace
  let J : Ideal (MvPowerSeries (K ⊕ I) ℤ_[p]) := Ideal.span ((fun i => X (.inr i)) '' T)
  have cJ : IsClosed (J : Set (MvPowerSeries (K ⊕ I) ℤ_[p])) := (Ideal.isCompact_of_fg (Submodule.fg_span (Set.toFinite _))).isClosed
  obtain ⟨π, cπ, hπ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (J := K ⊕ I) (fun i => if i ∈ T then X (.inr i) else 0) fun i => by split_ifs <;> simp
  obtain ⟨w, cw, hw⟩ : ∃ w : U →* MvPowerSeries (K ⊕ I) ℤ_[p], Continuous w ∧ ∀ i, w (x i) = 1 + if i ∈ T then X (.inr i) else 0 :=
    ⟨π.toMonoidHom.comp χ, cπ.comp u.2.2.2.1, fun i => show π (χ _) = _ by simp [u.2.2.2.2.1, hπ]⟩
  have e : ∀ y, y ∈ ((Ideal.Quotient.mk J).toMonoidHom.comp w).ker ↔ w y - 1 ∈ J := fun y => Ideal.Quotient.eq (y := 1)
  have wJ : ∀ y, w y - 1 ∈ J := fun y => (e y).1 (mem_closed_subgroup_of_generators_mem₄ u _ (by
    rw [show (((Ideal.Quotient.mk J).toMonoidHom.comp w).ker : Set U) = (fun y => w y - 1) ⁻¹' J from Set.ext e]
    exact cJ.preimage (cw.sub continuous_const)) (fun i => (e _).2 (by
    rw [hw, add_sub_cancel_left]
    split_ifs with a
    exacts [Ideal.subset_span ⟨i, a, rfl⟩, zero_mem _])) y)
  have w0 : ∀ y, constantCoeff (w y) = 1 := fun y => by
    have : J ≤ RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨i, -, rfl⟩; simp)
    simpa [sub_eq_zero] using this (wJ y)
  have m0 : ∀ k, constantCoeff (μ (z k, 1)) = 1 := fun k => by rw [show μ (z k, 1) = _ from o.2.2.2.2.1 (.inl k)]; simp
  have c1 : Continuous fun y : V => μ (y, 1) := o.2.2.2.1.comp (.prodMk_left 1)
  obtain ⟨s, cs, hs⟩ := exists_continuous_mvPowerSeries_hom_comp_eq v (μ.comp (.inl _ _)) c1 m0
  obtain ⟨t, ct, ht⟩ := exists_continuous_mvPowerSeries_hom_comp_eq v (μ.comp (.inl _ _) * ⟨⟨fun y => w (r y)⁻¹, by simp⟩, by simp [mul_comm]⟩) (c1.mul (cw.comp cr.inv)) fun k => show constantCoeff (μ (z k, 1) * w (r (z k))⁻¹) = 1 by simp [m0, w0]
  replace hs : ∀ y, s (κ y) = μ (y, 1) := hs
  replace ht : ∀ y, t (κ y) = μ (y, 1) * w (r y)⁻¹ := ht
  have st : ∀ g, s g - t g ∈ J := fun g => DenseRange.induction_on (p := fun g => s g - t g ∈ J) (denseRange_linearCombination_character v) g (cJ.preimage (cs.sub ct)) fun a => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun y _ => ?_
    rw [map_zsmul, map_zsmul, ← smul_sub, hs, ht, ← mul_one_sub, ← neg_sub]
    exact zsmul_mem (J.mul_mem_left _ (neg_mem (wJ _))) _
  have FJ : J ≤ (Ideal.span ((θ ∘ x - 1) '' T)).comap F := Ideal.span_le.2 (by
    rintro _ ⟨i, a, rfl⟩
    exact Ideal.subset_span ⟨i, a, by simp [← fx]⟩)
  have cc := fun Ψ : ContinuousCharacterPoint p V => (continuous_boundedFunctionRing_value Ψ).comp cF
  refine ⟨fun Ψ => ⟨(((vl Ψ).comp F).comp t).toMonoidHom.comp κ, ((cc Ψ).comp ct).comp v.2.2.2.1⟩, fun Ψ i => (h _ _).trans ?_, fun f => ?_⟩
  · show vl Ψ (F (t (κ _))) * _ = _
    rw [ht, map_mul, hF, map_one, mul_one, map_mul, mul_right_comm, rj, show vl Ψ (universalBoundedCharacter p V _) = Ψ.1 (j (x i)) from rfl, ← h, ← map_mul]
    have := (map_mul w _ _).symm.trans ((congrArg w (mul_inv_cancel (x i))).trans w.map_one)
    rw [hw] at this
    split_ifs at this ⊢
    · rw [← fx, ← map_mul, this, map_one, map_one]
    · rw [add_zero, one_mul] at this
      rw [this, map_one, mul_one]
  obtain ⟨a, b⟩ := (mem_bf_iff_exists_finsupp v fun ψ => if c : Continuous ψ then f.1 ⟨ψ, c⟩ else 0).1 ((br _).2 (by convert f.2 using 1; exact funext fun Ψ => dif_pos Ψ.2))
  have ev : ∀ (Ψ : ContinuousCharacterPoint p V) (q : _ →+* _), vl Ψ (a.sum fun g c => c • F (q g)) = a.sum fun g c => c • ((vl Ψ).comp F).comp q g := fun Ψ q => map_sum ..
  refine ⟨a.sum fun g c => c • F (t g), fun Ψ => (ev Ψ t).trans ((b _ ((cc Ψ).comp ct)).symm.trans (dif_pos _)), ?_⟩
  have : f = a.sum fun g c => c • F (s g) := boundedFunctionRing_ext fun Ψ => by
    rw [ev, ← b _ ((cc Ψ).comp cs), show (((vl Ψ).comp F).comp s).toMonoidHom.comp κ = Ψ.1 from MonoidHom.ext fun y => show vl Ψ (F (s (κ y))) = _ by rw [hs, hF, map_one, mul_one]; rfl]
    rw [dif_pos Ψ.2]; rfl
  rw [this, ← Finsupp.sum_sub]
  refine sum_mem fun g _ => ?_
  beta_reduce
  rw [← smul_sub, ← map_sub, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (FJ (st g))
theorem characterFamilyRegularity_of (kr : BoundedRingNoetherianFactorial) : CharacterFamilyRegularity := by
  intro p _ Q _ _ _ _ _ _ g a b G _ h2 _ _ _ U n x χ V _ _ _ u fv θ j r ζ m cj cr rj h T i ni f hf
  obtain ⟨-, ⟨_, -⟩, -, br, -⟩ := kr p V fv
  obtain ⟨a1, a2, a3, _, z, κ, a4⟩ := fv
  have u := ub_of_uv h2 u
  obtain ⟨σ, s1, s2⟩ := exists_retraction_onto_coordinate_zeros u ⟨a1, a2, a3, a4⟩ br m cj cr rj h T
  obtain ⟨f', f1, f2⟩ := s2 f
  have : f' * (θ (x i) - 1) = 0 := boundedFunctionRing_ext fun Ψ => by
    have k : Ideal.span ((θ ∘ x - 1) '' T) ≤ RingHom.ker (vl (σ Ψ)) := Ideal.span_le.2 (by rintro _ ⟨l, c, rfl⟩; simp [s1, c])
    simpa [f1, s1, ni] using k hf
  rcases mul_eq_zero.1 this with rfl | o
  · simpa using f2
  rw [sub_eq_zero] at o
  obtain ⟨y, y0, y1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨e, c, k, -⟩ := exists_continuous_eval_hasSum (fun _ : Fin n ⊕ Fin n => y) fun _ => y1
  have o1 := h ⟨1, continuous_const⟩ (x i)
  have o2 := h ⟨(e.toMonoidHom.comp χ).comp r, (c.comp u.2.2.2.1).comp cr⟩ (x i)
  simp only [o, map_one, MonoidHom.one_apply, one_mul] at o1
  simp [o, ← o1, rj, u.2.2.2.2.1, k, norm_pos_iff.1 y0] at o2
end ProPGrothendieck.VirtuallySolubleAction

import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FullDimensionVolume
import Gln.GaussianModel.AllRanks.Chain.Stabilizer
import Gln.GaussianModel.AllRanks.ShtukaField.ReflectionExchange
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Dilation

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count FarHeightComposite
open scoped Classical
variable {L : Lin} [World L] [Arith L] {n m : ℕ} [HasField n]

theorem fmirror_shrink {k : ℚ} (h : k ≠ 0) (φ : Test (Fin n) ℝ) : (Chain.shrink k φ).realPartFourierTransform = Chain.shrink k⁻¹ φ.realPartFourierTransform := by
  ext; simp only [Test.fmirror_apply, Chain.mirror_shrink h, Chain.shrink_apply (inv_ne_zero h), Matrix.mulVec_smul]

variable (L n) in
theorem exists_zeta [NeZero n] : ∃ ζ : Exponent n, (∃ ψ : Test (Fin n) ℝ, ∫ x, ψ x = 0 ∧ ζ.exponentFieldMirror.val = Chain.shrink 2 ψ - ψ) ∧
    ζ.exponentFieldMirror.exponentFieldMirror = ζ ∧ ∀ H : FarHeight (matrices L) n, (H.rho 0 ζ.exponentFieldMirror).Size 0 0 ∧
    (Tendsto H.excess H.𝒰 atTop → (H.rho 0 ζ).Size 0 0) ∧ ∀ c, (∀ k, H.excess k = c) → Steep (second H) ζ := by
  obtain ⟨φ, one, zero, even⟩ : ∃ φ : Test (Fin n) ℝ, ∫ x, φ x = 1 ∧ φ 0 = 0 ∧ φ.realPartFourierTransform.realPartFourierTransform = φ := let ⟨ψ, s, h⟩ := exists_simplex n rfl; ⟨_, s.integral 0, h 0⟩
  have eq : (φ - Chain.shrink 2 φ).realPartFourierTransform = Chain.shrink 2 (Chain.shrink 2 φ).realPartFourierTransform - (Chain.shrink 2 φ).realPartFourierTransform := by
    ext; simp [fmirror_shrink, Chain.shrink_apply]
  have null : ∫ x, (Chain.shrink 2 φ).realPartFourierTransform x = 0 := by simp [Chain.shrink_apply, zero]
  have dilate (φ : Test (Fin n) ℝ) (x) : Chain.shrink 2 φ x = φ (((2 : ℤ) : ℚ) • x) := by simp [Chain.shrink_apply]
  refine ⟨⟨φ - Chain.shrink 2 φ, by simp [dilate], by rw [← Test.realPartFourierTransform_apply_zero, eq]; simp only [Test.sub_apply, dilate, smul_zero, sub_self]⟩, ⟨_, null, eq⟩,
    Exponent.ext (by simp [fmirror_shrink, even]), fun H => ⟨?_, fun t => InvertibleMatrixClass.size_iff_tilt.2 fun Λ l => ?_, fun c e => ⟨Real.log 2 / c, ?_, fun j Λ l => ?_⟩⟩⟩
  · rw [Exponent.val_exponentFieldMirror, eq, ← H.origin.rhoHt_le_iff, H.rhoHt_dilate two_ne_zero (dilate _) null]
  · simp [H.tilt_dilate_line two_ne_zero (dilate φ) t l]
  · exact div_pos (by positivity) (e 0 ▸ H.excess_pos 0)
  rw [smul_sub, ← map_nsmul]
  exact (H.tilt_dilate two_ne_zero (dilate _) e l).trans (by simp [← Nat.cast_smul_eq_nsmul ℝ, MeasureTheory.integral_const_mul, one, mul_div_assoc])

variable (L) in
theorem exists_not_neutral : ∃ Z : L.Sub Unit, intField L Z ∧ Bdl Z ∧ ¬Neutral Z := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  exact ⟨(thetaCode L).A s, ((Integers.fieldOf_le (A := (thetaCode L).A)).1 le_rfl).2 s, ((thetaCode L).ht_le.choose_spec s).1, fun h =>
    ne (by rw [← (closedFlow L).neutral (t - s) h, ClosedFlow.theta, add_sub_cancel])⟩

theorem bounded_emb_legs [NeZero n] (s : FarHeightComposite L n) {Z : L.Sub Unit} (z : legField L n Z) (b : Bdl Z) : Bdl (s.emb (Sht.leg₁ L n Z)) ∧ Bdl (s.emb (Sht.leg₂ L n Z)) := by
  have base (H : FarHeight (matrices L) n) {Z : L.Sub Unit} (z : legField L n Z) (b : Bdl Z) : Bdl (H.emb (Sht.leg₁ L n Z)) ∧ Bdl (H.emb (Sht.leg₂ L n Z)) :=
    ⟨(H.neutral_leg₁ z).1, (hasSize_zero.1 <| (hasSize_iff_tiltHt (s := ht Z)).2 fun Λ l => le_of_tendsto' (H.tendsto_tiltHt_leg₂ z l) fun k => by
      have p := H.excess_pos k
      grw [tiltHt_le (by positivity) b]; simpa using div_le_self (ht_nonneg b) (H.one_le_excess k)).1⟩
  have flow {Z : L.Sub Unit} (z : legField L n Z) (b : Bdl Z) (t) := (bdl_frob_and_ht_frob_eq (legField_le_closure L n z) b t).1
  obtain ⟨s, h⟩ := s
  induction h generalizing Z with
  | second H => exact base H z b
  | first H μ => exact ⟨by simpa [μ.map_leg₁ z] using (base H z b).2, by simpa [μ.map_leg₂ z] using (base H z b).1⟩
  | flow _ ξ ih => simpa [Sht.flow_leg₁ z, Sht.flow_leg₂ z] using ih (legField_frob z ξ) (flow z b ξ)
  | act _ g ih => exact ⟨by simpa [Sht.act_leg₁ z] using (ih z b).1, by simpa [Sht.act_leg₂ z g.2] using (ih (legField_frob z _) (flow z b _)).2⟩

theorem FarData.exists_legs [NeZero n] (F : FarData L n m) (μ) {A : FarHeight (matrices L) n} {c} (e : ∀ k, A.excess k = c) :
    ∃ M, Legs (F.lines μ) ![second A, first μ A] M := by
  obtain ⟨Z, z, b, not⟩ := exists_not_neutral L
  replace z := intField_le_legField L n z
  have o (σ : PartialFieldEmb (legField L n) (Sht (matrices L) n)) : (sys ⊤ (σ Z)).Over (Sht.consts _ _) ⊤ :=
    Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [exc, σ.rk_eq z] using rk_strictMono (lt_top_iff_ne_top.2 fun e : Z = ⊤ => not (e ▸ Class.top _))⟩
  have zero (σ : PartialFieldEmb (legField L n) _) {S : Finset (FarHeightComposite L n)} (h : ∀ s ∈ S, Neutral (s.emb (σ Z))) : (FarHeightComposite.heights S).Size (sys ⊤ (σ Z)) 0 :=
    (Count.Sizes.Size.of_ht (o σ) (forall_heights.2 fun s m => (h s m).1)).mono (by rw [sum_eq_zero (forall_heights.2 fun s m => (h s m).2), zero_div])
  have single (s : FarHeightComposite L n) : {s.height} = FarHeightComposite.heights {s} := by simp [FarHeightComposite.heights]
  have leg (σ : PartialFieldEmb (legField L n) _) (s : FarHeightComposite L n) (f : IsFinite (sys ⊤ (σ Z))) (h : ¬Neutral (s.emb (σ Z))) : (Sht.scaling _ _).Leg s.height (sys ⊤ (σ Z)) :=
    ⟨s.scales, single s ▸ f _, fun x => h x.ht_eq_zero⟩
  have pos : ¬Neutral (A.emb (Sht.leg₂ L _ Z)) := fun h => not ⟨b, (ht_nonneg b).antisymm' (by simpa using (hasSize_zero.1 ((A.hasSize_leg₂ z e).1 (hasSize_zero.2 ⟨h.1, h.2.le⟩))).2)⟩
  have back := μ.map_leg₂ z
  have f₁ := isFinite_sys (o _) fun s => (bounded_emb_legs s z b).1
  have f₂ := isFinite_sys (o _) fun s => (bounded_emb_legs s z b).2
  refine ⟨![sys ⊤ (Sht.leg₂ L _ Z), sys ⊤ (Sht.leg₁ L _ Z)], Fin.forall_fin_two.2 ⟨leg _ (second A) f₂ pos, leg _ (first μ A) f₁ (by simpa [μ.map_leg₁ z])⟩,
    Fin.forall_fin_two.2 ⟨f₂, f₁⟩, Fin.forall_fin_two.2 ⟨zero _ ?_, zero _ ?_⟩, ?_⟩
  · exact F.forall_lines μ (fun i => FarHeight.neutral_leg₂ _ z (F.excess ..)) fun i => by simpa [back] using FarHeight.neutral_leg₁ _ z
  · exact F.forall_lines μ (fun i => FarHeight.neutral_leg₁ _ z) fun i => by simpa [μ.map_leg₁ z] using FarHeight.neutral_leg₂ _ z (F.excess ..)
  simp only [Fin.forall_fin_two, single]
  exact ⟨⟨by simp, fun _ => zero _ (by simpa using! A.neutral_leg₁ z)⟩, fun _ => zero (S := {first μ A}) (Sht.leg₂ L _) (by simpa [back] using A.neutral_leg₁ z), by simp⟩

theorem FarData.exists_low [NeZero n] [HasFarUnits (matrices L) n] [NeZero m] (F : FarData L n m) (rank : frank n = m + 1) (D : TameData L n) (μ) :
    ∃ S : Finset (FarHeightComposite L n), (∀ s ∈ S, ∃ H, s = second H ∨ s = first μ H) ∧ ∀ ⦃S'⦄, S ⊆ S' → ∀ ⦃T : Set (FarHeightComposite L n)⦄, T.Countable →
      ∃ 𝓖 : Setting L n, 𝓖.sights = S' ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  obtain ⟨M, legs⟩ := F.exists_legs μ e
  obtain ⟨ζ, leg, even, h⟩ := exists_zeta L n
  have back : Test.realPartFourierTransform ζ.exponentFieldMirror.val = ζ := congrArg Exponent.val even
  have one := (F.low rank μ D legs).succ (s := second A) (legs.leg 0) (legs.finite 0) (legs.zero 0) ((h A).2.2 c e) even
    (F.forall_lines μ (fun i => (h _).2.1 (F.excess ..)) fun i => (h _).1)
  refine ⟨_, ?_, fun _ le _ => Low.exists_setting (A := insert ζ.exponentFieldMirror (insert ζ ∅)) ((by omega : m + m + 1 + 1 = 2 * frank n) ▸
    one.succ (s := first μ A) (ζ := ζ.exponentFieldMirror) (legs.leg 1) (legs.finite 1) ?_ ?_ (by rw [even]) ?_) D ⟨_, .inl rfl, leg⟩ le⟩
  · simp only [forall_mem_insert]; exact ⟨⟨A, .inr rfl⟩, ⟨A, .inl rfl⟩, F.forall_lines μ (fun _ => ⟨_, .inl rfl⟩) fun _ => ⟨_, .inr rfl⟩⟩
  · exact (size_of_forall (legs.finite 1).over (forall_heights.2 ((forall_mem_insert ..).2 ⟨legs.apart 0 1 (by simp), fun s m =>
      (legs.zero 1).subset (singleton_subset_iff.2 (mem_heights m))⟩))).mono (by simp)
  · exact ((h A).2.2 c e).imp fun D h => ⟨h.1, fun j => by simpa only [Scalars.comp_apply, map_nsmul, Operator.fmirror_apply, back] using h.2 j⟩
  exact (forall_mem_insert ..).2 ⟨(h A).1, F.forall_lines μ (fun i => (h _).1) fun i => by
    simpa only [Scalars.comp_apply, Operator.fmirror_apply, back] using! (h _).2.1 (F.excess .nat i)⟩

end Grand.Lower

import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveCyclic
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Traces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part06

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open NumberField Filter Topology Module ProPGrothendieck

variable {p : ℕ} [Fact p.Prime] {K Γ H : Type} [Field K] [NumberField K] [Group Γ] [AddCommGroup H]
  [Module ℂ_[p] H]

theorem faltings_cohomology (semisimple : FW.F1) (tate : FW.F2) : MonodromyTensorLemmas.V.CurveAuxiliaryStatement₂ p :=
  ⟨MotivicMarkedExtensions.ProPCurves.L.FA_of_F1_F2 semisimple tate p, MonodromyTensorLemmas.V.auxiliary_prime_statement_holds p, MonodromyTensorLemmas.V.rc_holds p⟩

theorem exists_projector {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V]
    [FiniteDimensional ℂ_[p] H] [Nontrivial H] {ρ : Γ →* End ℂ_[p] V} {S : Set (End ℂ_[p] V)}
    (ring : MonodromyTensorLemmas.V.InvariantRationalSpanSpansCommutant ρ S) {η : Γ →* End ℂ_[p] H} (hη : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤)
    {Z : Subfield ℂ_[p]} {s : Finset ℕ} {c : ℕ → ℂ_[p]} (hc : ∀ k, c k ∈ Z) {f : ℕ → Γ → ℂ_[p]}
    (hf : ∀ k ∈ s, ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S,
      ∀ e, Commute B (ρ e) ∧ f k e = (B * ρ e).trace _ _)
    (h : ∀ e, (η e).trace _ _ = ∑ k ∈ s, c k * f k e) :
    ∃ ε, (∀ e, Commute ε (ρ e)) ∧ ε ∈ Submodule.span Z S ∧ ε * ε = ε ∧ ε ≠ 0 ∧
      ε.range = ⨆ T ∈ {T : H →ₗ[ℂ_[p]] V | ∀ e, T ∘ₗ η e = ρ e ∘ₗ T}, T.range := by
  obtain ⟨A, mem, rational, commutant, semisimple⟩ := ring
  choose! B hB hf using hf
  obtain ⟨ε, hε, projector⟩ := (MonodromyTensorLemmas.V.rationalRelationsAndProjectors_holds _ Γ V ρ A rational commutant semisimple).2.2 H η Z
    (∑ k ∈ s, c k • B k) (sum_mem fun k hk => Submodule.smul_mem _ (⟨c k, hc k⟩ : Z)
      (Submodule.subset_span ((mem _).2 ⟨hB k hk, fun e => (hf k hk e).1⟩))) hη fun e => by
    rw [h, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun k hk => by simp [(hf k hk e).2]
  refine ⟨ε, (commutant _).2 (Submodule.span_subset_span _ _ _ hε),
    Submodule.span_le.2 (fun b hb => ?_) hε, projector⟩
  replace hb := ((mem b).1 hb).1
  induction hb using Submodule.span_induction with
  | mem b hb => exact Submodule.subset_span hb
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul t _ _ h => exact Submodule.smul_mem _ (⟨t, bot_le (a := Z) t.2⟩ : Z) h

variable [TopologicalSpace Γ]

theorem prym_lemma3 {k Γ' : Type} [Field k] [Group Γ'] [TopologicalSpace Γ'] {ϖ : Γ → k → k}
    {f : Γ → ℂ_[p]} (h : MonodromyTensorLemmas.IsCorrespondenceTrace₂ ϖ f) (φ : Γ' →* Γ) (hφ : Continuous φ) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ϖ (φ e)) fun e => f (φ e) := by
  obtain ⟨F, _, _, _, r, C, ρ, B, smooth, hB, h⟩ := h
  exact ⟨F, _, _, ‹_›, r, C, _, B, MonodromyTensorLemmas.V.isSmoothCurveAction_comp φ hφ smooth, hB, fun e => h (φ e)⟩

variable [MeasureValuedCocycles.Pf Γ]

theorem exists_commute_of_conj {ρ : Γ →* End ℂ_[p] H} {Z : Subfield ℂ_[p]}
    {A : Submodule Z (End ℂ_[p] H)} {B : End ℂ_[p] H} (mem : ∀ e, ρ e * B * ρ e⁻¹ ∈ A)
    (smooth : IsOpen {e | Commute B (ρ e)}) {f : Γ → ℂ_[p]} (hf : ∀ e, f e = (B * ρ e).trace _ _)
    (h : ∀ e e', f (e * e') = f (e' * e)) :
    ∃ B' ∈ A, ∀ e, Commute B' (ρ e) ∧ f e = (B' * ρ e).trace _ _ := by
  let _ : DistribMulAction Γ (End ℂ_[p] H) :=
    .compHom _ (ConjAct.toConjAct.toMonoidHom.comp ρ.toHomUnits)
  have smul (e : Γ) (B : End ℂ_[p] H) : e • B = ρ e * B * ρ e⁻¹ := rfl
  have fixed (e : Γ) (B : End ℂ_[p] H) : e • B = B ↔ Commute B (ρ e) :=
    (Units.mul_inv_eq_iff_eq_mul (ρ.toHomUnits e)).trans eq_comm
  have := (MulAction.stabilizer Γ B).quotient_finite_of_isOpen (by simpa only [← fixed] using! smooth)
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ B).symm
  have := Fintype.ofFinite (MulAction.orbit Γ B)
  have := (MulAction.nonempty_orbit (M := Γ) B).to_subtype
  refine ⟨(Fintype.card (MulAction.orbit Γ B) : ℂ_[p])⁻¹ • ∑ b : MulAction.orbit Γ B, b.1,
    A.smul_mem ⟨_, inv_mem (natCast_mem _ _)⟩ (sum_mem (by rintro ⟨_, e, rfl⟩ -; exact mem e)),
    fun e => ⟨((fixed e _).1 ?_).smul_left _, ?_⟩⟩
  · rw [Finset.smul_sum]
    exact Fintype.sum_equiv (MulAction.toPerm e) _ _ fun _ => rfl
  · have : ∀ b : MulAction.orbit Γ B, (b.1 * ρ e).trace _ _ = f e := by
      rintro ⟨_, g, rfl⟩
      simp only [smul, mul_assoc, ← map_mul]
      rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, ← hf, h, mul_inv_cancel_left]
    simp only [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, this, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

section
variable {π : Γ →* GaloisGroup K} (faltings : MonodromyTensorLemmas.V.CurveAuxiliaryStatement₂ p) (hπ : Continuous π)
  (ho : IsOpen (π.range : Set (GaloisGroup K))) {f : Γ → ℂ_[p]}
include faltings hπ ho

theorem prym_lemma1 (h : MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ⇑(π e)) f) : Continuous f := by
  obtain ⟨F, _, _, _, r, C, ρ, smooth, h⟩ := (MonodromyTensorLemmas.V.unionsOfCurves_holds p K _ Γ π hπ ho).2 {f} (by simpa using h)
  obtain ⟨B, -, h⟩ := h f (Finset.mem_singleton_self f)
  exact ((MonodromyTensorLemmas.V.invariant_rational_correspondences hπ ho faltings smooth).2.1 B).congr fun e => (h e).2.symm

theorem prym_lemma6 (h : MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ⇑(π e)) f) {d : Γ} (hd : π d = 1)
    (central : ∀ e e', f (d * (e * e')) = f (d * (e' * e))) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ⇑(π e)) fun e => f (d * e) := by
  obtain ⟨F, _, _, _, r, C, ρ, ⟨σ, a, curves, acts⟩, h⟩ :=
    (MonodromyTensorLemmas.V.unionsOfCurves_holds p K _ Γ π hπ ho).2 {f} (by simpa using h)
  obtain ⟨B, hB, h⟩ := h f (Finset.mem_singleton_self f)
  obtain ⟨-, mem, smooth⟩ := (faltings.2.1 K _ F Γ r C π ρ hπ ho ⟨σ, a, curves, acts⟩).2.2 ⊥ _
    (MotivicMarkedExtensions.mul_mem_span_correspondences (acts d) (DFunLike.congr_fun hd) ⊥ hB)
  obtain ⟨B', h'⟩ := exists_commute_of_conj mem smooth (f := fun e => f (d * e))
    (fun e => (h _).2.trans (congrArg (fun g => LinearMap.trace _ _ (B * g)) (ρ.map_mul d e))) central
  exact ⟨F, _, _, ‹_›, r, C, ρ, B', ⟨σ, a, curves, acts⟩, h'⟩

variable [FiniteDimensional ℂ_[p] H] (η : Γ →* End ℂ_[p] H)

theorem prym_lemma4 {ε : End ℂ_[p] H} (idempotent : ε * ε = ε) (commute : ∀ e, Commute ε (η e))
    (hf : ∀ e, f e = (ε * η e).trace _ _)
    (dense : Dense {x | ∃ U : OpenSubgroup Γ, x ∈ U ∧ MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e : U => ⇑(π e)) fun e => f e}) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ⇑(π e)) f := by
  refine MonodromyTensorLemmas.V.nodalCurveReduction_of_unionsOfCurves MonodromyTensorLemmas.V.unionsOfCurves_holds MonodromyTensorLemmas.V.in_holds p K _ Γ π hπ ho faltings ε.range
    (Representation.subrepresentation η ε.range ?_) f (fun e => ?_) dense
  · rintro e _ ⟨l, rfl⟩
    exact ⟨η e l, LinearMap.congr_fun (commute e) l⟩
  · rw [hf, commute]
    refine trace_mul_projection ε.range.injective_subtype (fun l => ⟨⟨_, l, rfl⟩, rfl⟩) ?_ fun _ => rfl
    rintro ⟨_, l, rfl⟩
    exact LinearMap.congr_fun idempotent l

theorem prym_lemma7 [Nontrivial H] (hη : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤) {Z : Subfield ℂ_[p]}
    {s : Finset ℕ} {c : ℕ → ℂ_[p]} (hc : ∀ k, c k ∈ Z) {f : ℕ → Γ → ℂ_[p]}
    (hf : ∀ k, MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e => ⇑(π e)) (f k)) (h : ∀ e, (η e).trace _ _ = ∑ k ∈ s, c k * f k e) :
    AbsoluteGenusZero.IsCutOutOfCurves (fun e => ⇑(π e)) η Z := by
  classical
  obtain ⟨F, _, _, _, r, C, ρ, smooth, hB⟩ :=
    (MonodromyTensorLemmas.V.unionsOfCurves_holds p K _ Γ π hπ ho).2 (s.image f) (Finset.forall_mem_image.2 fun k _ => hf k)
  obtain ⟨_, -, ring⟩ := MonodromyTensorLemmas.V.invariant_rational_correspondences hπ ho faltings smooth
  obtain ⟨ε, commute, hε⟩ :=
    exists_projector ring hη hc (fun k hk => hB _ (Finset.mem_image_of_mem f hk)) h
  obtain ⟨σ, a, curves, acts⟩ := smooth
  exact ⟨F, _, _, ‹_›, r, C, ε, {T | ∀ e, T ∘ₗ η e = ρ e ∘ₗ T}, σ, a, ρ, curves,
    fun e => ⟨acts e, commute e, fun _ hT => hT e⟩, hε⟩

end

open Motives in
theorem prym_lemma5 (density : Step.Density) (chebotarev : Step.Chebotarev)
    (rational : RationalCombination) (kummer : CohomologyTrace) (faltings : MonodromyTensorLemmas.V.CurveAuxiliaryStatement₂ p)
    {X : Extension K} {Y : X.Level} {m : ℕ} {ρ : GaloisGroup Y.L →ₜ* GL (Fin m) ℚ_[p]}
    (hρ : IsAbelian ρ) (weil : NaturalDensityOne
      {w | ∃ P, IsWeilPolynomial w.asIdeal.absNorm P ∧ FrobeniusPolynomial ρ w P}) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun σ => ⇑(Y.restrict σ)) fun σ => algebraMap ℚ_[p] ℂ_[p] (ρ σ⁻¹).val.trace := by
  have : MeasureValuedCocycles.Pf (GaloisGroup Y.L) := {}
  have hπ := Y.isOpenEmbedding_restrict.continuous
  have ho : IsOpen (Y.restrict.range : Set (GaloisGroup K)) := Y.isOpenEmbedding_restrict.isOpen_range
  obtain ⟨f, hf, frobenius⟩ := rational Y.L _ Y.τ.toRingEquiv p _ ρ hρ
  let twist : (GaloisGroup Y.L → ℚ_[p]) →+ GaloisGroup Y.L → ℂ_[p] := .mk' (fun f σ =>
    algebraMap ℚ_[p] ℂ_[p] (f σ / (cyclotomicCharacter _ p (Y.restrict σ).toRingEquiv : ℤ_[p])))
    fun f g => funext fun σ => by simp only [Pi.add_apply, add_div, map_add]
  have h : MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun σ => ⇑(Y.restrict σ)) (twist f) := by
    refine correspondence_trace_of_mem_span hπ ho (Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span twist.toRatLinearMap hf))
    rintro _ ⟨g, hg, rfl⟩
    exact kummer p K _ _ Y.restrict g hπ ho hg
  suffices twist f = fun σ => algebraMap ℚ_[p] ℂ_[p] (ρ σ⁻¹).val.trace from this ▸ h
  refine (prym_lemma1 faltings hπ ho h).ext_on (dense_frobenius density chebotarev
    (density.dirichlet_of_natural _ _ weil) (frobenius.and (eventually_natCast_notMem Y.L p)))
    ((continuous_algebraMap _ _).comp
      (Units.continuous_val.comp (ρ.continuous.comp continuous_inv)).matrix_trace) ?_
  rintro σ ⟨w, ⟨⟨P, hP, polynomial⟩, hw, hp⟩, hσ⟩
  obtain ⟨t, ht, inverse⟩ := trace_inv_of_weil ρ hP polynomial hσ
  refine congrArg (algebraMap ℚ_[p] ℂ_[p]) ?_
  rw [inverse, hw σ hσ t ht, ← PadicInt.coe_natCast,
    ← cyclotomicCharacter_frobenius Y.τ.toRingEquiv hp hσ]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.TracesInRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule TrivSqZeroExt DualNumber
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (N : Set (V → V)) (ψ : Pt p V)
def isCharacterStabiliserMonoid : Prop := Continuous ψ ∧ id ∈ N ∧ ∀ k ∈ N, (∀ k' ∈ N, k ∘ k' ∈ N) ∧ ∃ κ : V →* V, k = κ ∧ Continuous κ ∧ ∀ y, ψ y = ψ (κ y)
def vanishesOnStepBlock (S' S : Submodule ℂ_[p] (V → ℂ_[p])) (T : (V → V) → ℂ_[p]) : Prop := ∀ b b' : (V → V) →₀ ℂ_[p], ↑b.support ∪ ↑b'.support ⊆ N →
  (∀ T' T, IsSimpleStep₃ N ψ T' T → an N T' T ≠ an N S' S → b ∈ an N T' T ∧ b' ∈ an N T' T) → (b.sum fun k a => b'.sum fun k' a' => a * a' * T (k' ∘ k)) = 0
variable {N ψ} (h : isCharacterStabiliserMonoid N ψ) {S' S C' C : Submodule ℂ_[p] (V → ℂ_[p])}
def pullbackAlgebra : Subalgebra ℂ_[p] (End ℂ_[p] (V → ℂ_[p])) := (span ℂ_[p] (LinearMap.funLeft ℂ_[p] ℂ_[p] '' N)).toSubalgebra (subset_span ⟨id, h.2.1, rfl⟩) fun _ _ a b => by
  have := mul_mem_mul a b
  rw [span_mul_span] at this
  exact span_mono (by rintro _ ⟨_, ⟨k, m, rfl⟩, _, ⟨k', m', rfl⟩, rfl⟩; exact ⟨_, (h.2.2 k' m').1 k m, rfl⟩) this
theorem funLeft_mem_pullbackAlgebra {k} (m : k ∈ N) : LinearMap.funLeft ℂ_[p] ℂ_[p] k ∈ pullbackAlgebra h := subset_span ⟨k, m, rfl⟩
theorem isStable_pullbackAlgebra_iff : isStableSubmodule (pullbackAlgebra h) S ↔ ∀ k ∈ N, ∀ c ∈ S, c ∘ k ∈ S :=
  ⟨fun o k m => o _ (funLeft_mem_pullbackAlgebra h m), fun o _ m c n => (span_le.2 (by rintro _ ⟨k, m, rfl⟩; exact o k m c n) : _ ≤ S.comap (LinearMap.applyₗ c)) m⟩
theorem isSimpleStep_iff_pullbackAlgebra : IsSimpleStep₃ N ψ S' S ↔ isSimpleStep (pullbackAlgebra h) (TwistedCoboundaries ψ) (ContinuousTwistedCocycles ψ) S' S := by
  simp only [IsSimpleStep₃, IsStableCocycleSubmodule, isSimpleStep, isStable_pullbackAlgebra_iff]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a.1, b.2.1, a.2.2, b.2.2, c, fun T t u v => d T ⟨a.1.trans u.le, v.trans b.2.1, t⟩ u v⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, e.le.trans b, c⟩, ⟨a.trans e.le, b, d⟩, e, fun T t => f T t.2.2⟩⟩
theorem mem_pullbackAlgebra_iff {a} : a ∈ pullbackAlgebra h ↔ ∃ b : (V → V) →₀ ℂ_[p], ↑b.support ⊆ N ∧ Finsupp.linearCombination ℂ_[p] (LinearMap.funLeft ℂ_[p] ℂ_[p]) b = a := Finsupp.mem_span_image_iff_linearCombination _
theorem an_eq_stepAnnihilator : an N S' S = {b | ↑b.support ⊆ N ∧ Finsupp.linearCombination ℂ_[p] (LinearMap.funLeft ℂ_[p] ℂ_[p]) b ∈ stepAnnihilator (pullbackAlgebra h) S' S} := Set.ext fun b => and_congr_right fun m => by
  rw [mem_stepAnnihilator, and_iff_right ((mem_pullbackAlgebra_iff h).2 ⟨b, m, rfl⟩), Finsupp.linearCombination_apply]
  simp only [LinearMap.finsupp_sum_apply]
  rfl
theorem bc_zc_stable_pullbackAlgebra : isStableSubmodule (pullbackAlgebra h) (TwistedCoboundaries ψ) ∧ isStableSubmodule (pullbackAlgebra h) (ContinuousTwistedCocycles ψ) ∧ TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := by
  refine ⟨(isStable_pullbackAlgebra_iff h).2 fun k m c o => ?_, (isStable_pullbackAlgebra_iff h).2 fun k m c o => ?_, span_le.2 (Set.singleton_subset_iff.2 (character_sub_one_mem_Zc h.1))⟩ <;> obtain ⟨κ, rfl, a, b⟩ := (h.2.2 k m).2
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 o
    convert o using 1
    exact funext fun y => by simp [← b]
  · exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp a, fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, ← b]⟩
variable {l : V → ℂ_[p]} {θ : V →* ℂ_[p][ε]} (hθ : ∀ y, θ y = ⟨ψ y, ψ y * l y⟩)
def pairToDualNumber : ((V → ℂ_[p]) × (V → ℂ_[p])) →ₗ[ℂ_[p]] V → ℂ_[p][ε] := ⟨⟨fun c y => (c.1 y, c.2 y), fun _ _ => rfl⟩, fun _ _ => rfl⟩
variable (θ) in
def dualCocyclePairs : Submodule ℂ_[p] ((V → ℂ_[p]) × (V → ℂ_[p])) := ((ContinuousTwistedCocycles θ).restrictScalars ℂ_[p]).comap pairToDualNumber
include hθ
theorem mem_dual_cocycles_iff_isCupProductPrimitive {d : V → ℂ_[p][ε]} : d ∈ ContinuousTwistedCocycles θ ↔ fst ∘ d ∈ ContinuousTwistedCocycles ψ ∧ IsCupProductPrimitive₂ 1 ψ l (fst ∘ d) (snd ∘ d) := by
  have e1 : ∀ y, (θ y).fst = ψ y := fun y => by rw [hθ]; rfl
  have e2 : ∀ y, (θ y).snd = ψ y * l y := fun y => by rw [hθ]; rfl
  simp only [mem_Zc_iff_continuous_cocycle, IsCupProductPrimitive₂]
  refine ⟨fun o => ⟨⟨TrivSqZeroExt.continuous_fst.comp o.1, fun a b => by simp [o.2, e1]⟩, TrivSqZeroExt.continuous_snd.comp o.1, fun a b => by simp [o.2, e1, e2]; ring⟩,
    fun o => ⟨o.1.1.prodMk o.2.1, fun a b => TrivSqZeroExt.ext (by simpa [e1] using o.1.2 a b) ((o.2.2 a b).trans (by simp [e1, e2]; ring))⟩⟩
theorem mem_dualCocyclePairs_iff (c b) : (c, b) ∈ dualCocyclePairs θ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ IsCupProductPrimitive₂ 1 ψ l c b := mem_dual_cocycles_iff_isCupProductPrimitive hθ
theorem zero_mk_mem_dualCocyclePairs_iff (b) : (0, b) ∈ dualCocyclePairs θ ↔ b ∈ ContinuousTwistedCocycles ψ := by simp [mem_dualCocyclePairs_iff hθ, IsCupProductPrimitive₂, mem_Zc_iff_continuous_cocycle]
theorem sub_mem_cocycles_of_mem_dualCocyclePairs {c b b'} (u : (c, b) ∈ dualCocyclePairs θ) (v : (c, b') ∈ dualCocyclePairs θ) : b - b' ∈ ContinuousTwistedCocycles ψ := (zero_mk_mem_dualCocyclePairs_iff hθ _).1 (by simpa using sub_mem u v)
include h
theorem exists_cohomology_action_of_direction_invariant (hl : ∀ k ∈ N, l ∘ k = l) {k} (m : k ∈ N) : ∃ A, IsActionOnCohomology θ k A := by
  obtain ⟨κ, rfl, a, b⟩ := (h.2.2 k m).2
  exact kl_ex κ a fun y => by rw [hθ, hθ, ← b, show l (κ y) = l y from congrFun (hl _ m) y]
theorem vanishesOnStepBlock_of_kw (hl : ∀ k ∈ N, l ∘ k = l) {T : (V → V) → ℂ_[p]} (hT : ∀ k ∈ N, ∀ A, IsActionOnCohomology θ k A → (LinearMap.trace _ _ A).snd = T k) (w : Kw N ψ S' S l) : vanishesOnStepBlock N ψ S' S T := fun b b' s o => by
  choose! A hA using fun k => exists_cohomology_action_of_direction_invariant h hθ hl (k := k)
  refine .trans (Finsupp.sum_congr fun k m => Finsupp.sum_congr fun k' m' => ?_) (w θ A b b' hθ hA s o)
  rw [hT _ ((h.2.2 k' (s (.inr m'))).1 k (s (.inl m))) (A k * A k') (induced_cohomology_map_comp (hA k' (s (.inr m'))) (hA k (s (.inl m))))]
variable [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)]
omit h in
theorem snd_trace_eq_trace_commutator {σ : End ℂ_[p] (V → ℂ_[p])} (σ1 : ∀ c ∈ ContinuousTwistedCocycles ψ, (c, σ c) ∈ dualCocyclePairs θ) {β : ℂ_[p]} (hβ : β • (fun y => ψ y - 1) + l * ψ = σ fun y => ψ y - 1) {π : (V → ℂ_[p]) →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ} {ι : IR.TwistedFirstCohomology ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ}
    (π1 : ∀ v, π (ι v) = v) (π0 : ∀ c ∈ ContinuousTwistedCocycles ψ, π c = 0 ↔ c ∈ TwistedCoboundaries ψ) {k : V → V} (dk : ∀ c ∈ ContinuousTwistedCocycles ψ, (c ∘ k, σ c ∘ k) ∈ dualCocyclePairs θ) {A} (a : IsActionOnCohomology θ k A) :
    (LinearMap.trace _ _ A).snd = LinearMap.trace _ _ (π ∘ₗ (LinearMap.funLeft _ _ k * σ - σ * LinearMap.funLeft _ _ k) ∘ₗ (ContinuousTwistedCocycles ψ).subtype ∘ₗ ι) := by
  let P := pairToDualNumber (p := p) (V := V)
  let Γ := dualCocyclePairs θ
  have g := mem_dualCocyclePairs_iff hθ
  have g0 := zero_mk_mem_dualCocyclePairs_iff hθ
  have g1 := @sub_mem_cocycles_of_mem_dualCocyclePairs _ _ _ _ _ _ _ _ hθ
  have π2 : ∀ c ∈ ContinuousTwistedCocycles ψ, c - ι (π c) ∈ TwistedCoboundaries ψ := fun c m => (π0 _ (sub_mem m (ι _).2)).1 (by rw [map_sub, π1, sub_self])
  let G : Γ →ₗ[ℂ_[p]] IR.TwistedFirstCohomology θ := ((TwistedCoboundaries θ).submoduleOf (ContinuousTwistedCocycles θ)).mkQ.restrictScalars ℂ_[p] ∘ₗ (show Γ →ₗ[ℂ_[p]] ContinuousTwistedCocycles θ from P.restrict (p := Γ) (q := (ContinuousTwistedCocycles θ).restrictScalars ℂ_[p]) fun _ => id)
  let t : IR.TwistedFirstCohomology ψ →ₗ[ℂ_[p]] IR.TwistedFirstCohomology θ := G ∘ₗ ((LinearMap.id.prod σ).restrict σ1) ∘ₗ ι
  have e1 : ∀ y, (θ y).fst = ψ y := fun y => by rw [hθ]; rfl
  have e2 : ∀ y, (θ y).snd = ψ y * l y := fun y => by rw [hθ]; rfl
  have G0 : ∀ c : Γ, G c = 0 ↔ c.1.1 ∈ TwistedCoboundaries ψ ∧ c.1.2 - σ c.1.1 ∈ TwistedCoboundaries ψ := fun ⟨⟨c, b⟩, o⟩ => by
    refine (Submodule.Quotient.mk_eq_zero _).trans (mem_span_singleton.trans ⟨fun ⟨r, e⟩ => ?_, fun ⟨u, v⟩ => ?_⟩)
    · obtain rfl : r.fst • (fun y => ψ y - 1) = c := funext fun y => .trans (by simp [e1]) (congrArg fst (congrFun e y))
      refine ⟨smul_mem _ _ (mem_span_singleton_self _), mem_span_singleton.2 ⟨r.snd - r.fst * β, funext fun y => ?_⟩⟩
      have : _ = b y := congrArg snd (congrFun e y)
      simp [← hβ, ← this, e1, e2]; ring
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 u
    obtain ⟨r', e⟩ := mem_span_singleton.1 v
    dsimp only at e
    obtain rfl := eq_sub_iff_add_eq.1 e
    refine ⟨inl r + inr (r' + r * β), funext fun y => TrivSqZeroExt.ext (.trans ?_ rfl : _ = r * (ψ y - 1)) (.trans ?_ rfl : _ = r' * (ψ y - 1) + σ (r • fun y => ψ y - 1) y)⟩
    · simp [e1]
    · simp [← hβ, e1, e2]; ring
  have G1 : ∀ v w, t v + (ε : ℂ_[p][ε]) • t w = G (⟨_, σ1 _ (ι v).2⟩ + ⟨_, (g0 _).2 (ι w).2⟩) := fun v w => by
    rw [map_add]
    refine congrArg (t v + ·) ((Submodule.Quotient.mk_smul _ (ε : ℂ_[p][ε]) (⟨_, σ1 _ (ι w).2⟩ : ContinuousTwistedCocycles θ)).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun y => ?_))))
    exact TrivSqZeroExt.ext (zero_mul _) ((DualNumber.snd_mul _ _).trans (show 0 * _ + 1 * (ι w).1 y = (ι w).1 y by simp))
  have G2 : ∀ c : Γ, t (π c.1.1) + (ε : ℂ_[p][ε]) • t (π (c.1.2 - σ c.1.1)) = G c := fun c => by
    have m := ((g _ _).1 c.2).1
    rw [G1, eq_comm, ← sub_eq_zero, ← map_sub, G0]
    refine ⟨by simpa using π2 _ m, ?_⟩
    convert π2 _ (g1 c.2 (σ1 _ m)) using 1
    simp; ring
  refine snd_trace_dualNumber_eq_trace t (fun v w e => ?_) (fun m => ?_) A (π ∘ₗ LinearMap.funLeft _ _ k ∘ₗ (ContinuousTwistedCocycles ψ).subtype ∘ₗ ι) _ fun v => ?_
  · rw [G1, G0] at e
    exact ⟨(π1 v).symm.trans ((π0 _ (ι v).2).2 (by simpa using e.1)), (π1 w).symm.trans ((π0 _ (ι w).2).2 (by simpa using e.2))⟩
  · obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨_, _, G2 ⟨(fst ∘ d.1, snd ∘ d.1), d.2⟩⟩
  obtain ⟨d, e, f⟩ := a ⟨_, σ1 _ (ι v).2⟩
  exact f.trans ((congrArg Submodule.Quotient.mk (Subtype.ext e)).trans (G2 ⟨_, dk _ (ι v).2⟩).symm)
theorem exists_form_vanishing_of_constant_deformation (hl : ∀ k ∈ N, l ∘ k = l) (lf : ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ b, IsCupProductPrimitive₂ 1 ψ l c b) (s' : IsStableCocycleSubmodule N ψ C') (s : IsStableCocycleSubmodule N ψ C) (le : C' ≤ C) (q : HasInvariantPrimitives N 1 ψ (span _ {l}) C' C C') :
    ∃ τ : End ℂ_[p] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ k ∈ N, ∀ A, IsActionOnCohomology θ k A → (LinearMap.trace _ _ A).snd = τ (LinearMap.funLeft _ _ k)) ∧ τ 1 = 0 ∧ ∀ u ∈ stepAnnihilator (pullbackAlgebra h) C (ContinuousTwistedCocycles ψ), ∀ v ∈ stepAnnihilator (pullbackAlgebra h) C (ContinuousTwistedCocycles ψ), τ (u * v) = 0 := by
  obtain ⟨S, q⟩ := q
  replace q := q l (mem_span_singleton_self l)
  rw [one_mul] at q
  obtain ⟨-, z, bz⟩ := bc_zc_stable_pullbackAlgebra h
  let P := pairToDualNumber (p := p) (V := V)
  let Γ := dualCocyclePairs θ
  have g := mem_dualCocyclePairs_iff hθ
  have g0 := zero_mk_mem_dualCocyclePairs_iff hθ
  have g1 := @sub_mem_cocycles_of_mem_dualCocyclePairs _ _ _ _ _ _ _ _ hθ
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : End ℂ_[p] (V → ℂ_[p]), (∀ c ∈ ContinuousTwistedCocycles ψ, (c, σ c) ∈ Γ) ∧ ∀ c ∈ C, σ c = S l c := by
    obtain ⟨r, hr⟩ := (((LinearMap.fst _ _ _).domRestrict Γ).codRestrict (ContinuousTwistedCocycles ψ) fun c => ((g _ _).1 c.2).1).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 fun c => let ⟨b, o⟩ := lf c c.2; ⟨⟨_, (g _ b).2 ⟨c.2, o⟩⟩, rfl⟩)
    obtain ⟨t, ht⟩ := ((LinearMap.snd _ _ _).domRestrict Γ ∘ₗ r).exists_extend
    obtain ⟨π, hπ⟩ := (LinearMap.id (R := ℂ_[p]) (M := C)).exists_extend
    have : ∀ c ∈ ContinuousTwistedCocycles ψ, (c, t c) ∈ Γ := fun c m => by
      convert (r ⟨c, m⟩).2 using 1
      exact Prod.ext (congrArg Subtype.val (LinearMap.congr_fun hr ⟨c, m⟩)).symm (LinearMap.congr_fun ht ⟨c, m⟩)
    refine ⟨t + (S l - t) ∘ₗ C.subtype ∘ₗ π, fun c m => ?_, fun c m => by simp [show π c = ⟨c, m⟩ from LinearMap.congr_fun hπ ⟨c, m⟩]⟩
    simpa using add_mem (this c m) ((g0 _).2 (g1 ((g _ _).2 ⟨s.2.1 (π c).2, (q _ (π c).2).1⟩) (this _ (s.2.1 (π c).2))))
  let δ : End ℂ_[p] (End ℂ_[p] (V → ℂ_[p])) := LinearMap.mulRight _ σ - LinearMap.mulLeft _ σ
  have dk : ∀ k ∈ N, ∀ c ∈ ContinuousTwistedCocycles ψ, (c ∘ k, σ c ∘ k) ∈ Γ := fun k m c o => by
    obtain ⟨A, a⟩ := exists_cohomology_action_of_direction_invariant h hθ hl m
    obtain ⟨d, e, -⟩ := a ⟨_, σ1 c o⟩
    exact (e ▸ d.2 : P (c, σ c) ∘ k ∈ ContinuousTwistedCocycles θ)
  have dl : ∀ a ∈ pullbackAlgebra h, ∀ c ∈ ContinuousTwistedCocycles ψ, δ a c ∈ ContinuousTwistedCocycles ψ ⊓ ((if c ∈ C then C' else ⊤) ⊓ if c ∈ C' then TwistedCoboundaries ψ else ⊤) := fun a m c o => by
    refine mem_comap (f := LinearMap.applyₗ c ∘ₗ δ) |>.1 (SetLike.le_def.1 (span_le.2 ?_) m)
    rintro _ ⟨k, m, rfl⟩
    refine ⟨g1 (dk k m c o) (σ1 _ (z _ (funLeft_mem_pullbackAlgebra h m) c o)), ?_⟩
    by_cases n : c ∈ C
    · have := neg_mem ((q c n).2.2.2 k m)
      rw [hl k m, ← σ2 _ n, ← σ2 _ (s.2.2 k m c n), neg_sub] at this
      rwa [if_pos n]
    · simp [n, mt (@le c) n]
  obtain ⟨π, hπ⟩ := ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ.exists_extend
  obtain ⟨ι, hι⟩ := ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ.exists_rightInverse_of_surjective (range_mkQ _)
  replace hπ : ∀ c : ContinuousTwistedCocycles ψ, π c = Submodule.Quotient.mk c := LinearMap.congr_fun hπ
  have π0 : ∀ c ∈ ContinuousTwistedCocycles ψ, π c = 0 ↔ c ∈ TwistedCoboundaries ψ := fun c m => by rw [hπ ⟨c, m⟩, Submodule.Quotient.mk_eq_zero]; rfl
  have π1 : ∀ v, π (ι v) = v := fun v => (hπ _).trans (LinearMap.congr_fun hι v)
  have π2 : ∀ c ∈ ContinuousTwistedCocycles ψ, c - ι (π c) ∈ TwistedCoboundaries ψ := fun c m => (π0 _ (sub_mem m (ι _).2)).1 (by rw [map_sub, π1, sub_self])
  refine ⟨LinearMap.trace _ _ ∘ₗ LinearMap.llcomp _ _ _ _ π ∘ₗ LinearMap.lcomp _ _ ((ContinuousTwistedCocycles ψ).subtype ∘ₗ ι) ∘ₗ δ, fun k m A a => ?_, by simp [δ], fun u a v b => ?_⟩
  · obtain ⟨β, hβ⟩ := mem_span_singleton.1 ((q _ (s.1 (mem_span_singleton_self _))).2.2.1 rfl)
    rw [← σ2 _ (s.1 (mem_span_singleton_self _)), eq_sub_iff_add_eq] at hβ
    exact snd_trace_eq_trace_commutator hθ σ1 hβ π1 π0 (dk k m) a
  rw [mem_stepAnnihilator] at a b
  have d := dl _ (mul_mem a.1 b.1)
  have d0 : ∀ c ∈ ContinuousTwistedCocycles ψ, δ (u * v) c ∈ C := fun c o => by
    have := (dl u a.1 _ (z v b.1 c o)).2.1
    rw [if_pos (b.2 c o)] at this
    convert add_mem (a.2 _ (dl v b.1 c o).1) (le this) using 1
    simp [δ]
  have d1 : ∀ c ∈ C, δ (u * v) c ∈ C' := fun c o => by simpa only [if_pos o, SetLike.mem_coe] using (d c (s.2.1 o)).2.1
  have d2 : ∀ c ∈ C', δ (u * v) c ∈ TwistedCoboundaries ψ := fun c o => by simpa only [if_pos o, SetLike.mem_coe] using (d c (s'.2.1 o)).2.2
  have d3 : ∀ c ∈ ContinuousTwistedCocycles ψ, π (δ (u * v) (ι (π c))) = π (δ (u * v) c) := fun c o => by
    have := d2 _ (s'.1 (π2 c o))
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, π0 _ (bz this)]
    exact this
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨3, LinearMap.ext fun w => ?_⟩).eq_zero
  have e0 := d0 _ (ι w).2
  have e2 := d2 _ (d1 _ e0)
  change π (δ (u * v) (ι (π (δ (u * v) (ι (π (δ (u * v) (ι w)))))))) = 0
  rw [d3 _ (s.2.1 e0), d3 _ (s'.2.1 (d1 _ e0)), π0 _ (bz e2)]
  exact e2
omit hθ
theorem eq_zero_of_vanishesOnStepBlock (s : IsStableCocycleSubmodule N ψ C) {τ : End ℂ_[p] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {T : (V → V) → ℂ_[p]} (e : ∀ k ∈ N, T k = τ (LinearMap.funLeft _ _ k))
    (h1 : ∀ u ∈ stepAnnihilator (pullbackAlgebra h) C (ContinuousTwistedCocycles ψ), ∀ v ∈ stepAnnihilator (pullbackAlgebra h) C (ContinuousTwistedCocycles ψ), τ (u * v) = 0) (h2 : ∀ S' S, C ≤ S' → IsSimpleStep₃ N ψ S' S → vanishesOnStepBlock N ψ S' S T) {k} (m : k ∈ N) : T k = 0 := by
  refine (e k m).trans (form_eq_zero_of_vanishes_on_blocks (bc_zc_stable_pullbackAlgebra h).1 ((isStable_pullbackAlgebra_iff h).2 s.2.2) (bc_zc_stable_pullbackAlgebra h).2.1 s.1 s.2.1 τ h1 (fun S' S c a u a' u' o => ?_) (funLeft_mem_pullbackAlgebra h m))
  obtain ⟨b, v, rfl⟩ := (mem_pullbackAlgebra_iff h).1 u
  obtain ⟨b', v', rfl⟩ := (mem_pullbackAlgebra_iff h).1 u'
  refine .trans ?_ (h2 S' S c.1 ((isSimpleStep_iff_pullbackAlgebra h).2 ⟨s.1.trans c.1, c.2⟩) b b' (Set.union_subset v v') fun T' T t n => ?_)
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k m => Finset.sum_congr rfl fun k' m' => by rw [e _ ((h.2.2 k' (v' m')).1 k (v m))]; rfl
  · have := o T' T ((isSimpleStep_iff_pullbackAlgebra h).1 t) fun q => n (by rw [an_eq_stepAnnihilator h, q, ← an_eq_stepAnnihilator h])
    rw [an_eq_stepAnnihilator h]
    exact ⟨⟨v, this.1⟩, v', this.2⟩
end ProPGrothendieck.VirtuallySolubleAction

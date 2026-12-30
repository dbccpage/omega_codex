import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.CharacterDerivatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.TraceForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.CohomologyTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.PureChains

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Function MatrixRepresentation MonoidAlgebra TrivSqZeroExt Module Submodule MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Γ Λ ι : Type} [Group Γ] [Fintype Λ] [Fintype ι]
section
variable {V : Type} [Group V] (r : Γ →* MulAut V)
def t0n (g : Γ) : V → V := r g⁻¹
variable (p) in
def precompRepresentation : Γ →* End ℂ_[p] (V → ℂ_[p]) := ⟨⟨fun g => LinearMap.funLeft _ _ (t0n r g), by ext; simp [t0n]⟩, fun _ _ => by ext; simp [t0n]⟩
theorem t0_rn : Set.range (t0n r) = Set.range fun k => ⇑(r k) := (Equiv.inv Γ).surjective.range_comp fun k => ⇑(r k)
theorem mem_compatibleAlgebraSubmodule_iff_actsInto {S' S b} : b ∈ compatibleAlgebraSubmodule (t0n r) S' S ↔ actsIntoSubmodule (precompRepresentation p r) S' S b := by
  rw [compatibleAlgebraSubmodule, show combinationAction ∘ₗ c0M (t0n r) = (lift ℂ_[p] _ Γ (precompRepresentation p r)).toLinearMap from LinearMap.ext_on_range c0_s1 fun g => by simp [monoidRingMap_single_one, combinationAction]; rfl]; rfl
variable [TopologicalSpace V] {r} {ψ : Pt p V} {S' S : Submodule ℂ_[p] (V → ℂ_[p])}
theorem t0_S : IsStableCocycleSubmodule (Set.range (t0n r)) ψ S ↔ TwistedCoboundaries ψ ≤ S ∧ S ≤ ContinuousTwistedCocycles ψ ∧ isStableSubmodule₂ (precompRepresentation p r) S := and_congr_right' (and_congr_right' Set.forall_mem_range)
theorem t0_C : IsSimpleStep₃ (Set.range (t0n r)) ψ S' S ↔ TwistedCoboundaries ψ ≤ S' ∧ S ≤ ContinuousTwistedCocycles ψ ∧ isSimpleStableStep (precompRepresentation p r) S' S := by
  simp only [IsSimpleStep₃, t0_S]
  exact ⟨fun h => ⟨h.1.1, h.2.1.2.1, h.1.2.2, h.2.1.2.2, h.2.2.1, fun T t a b => h.2.2.2 T ⟨h.1.1.trans a.le, b.trans h.2.1.2.1, t⟩ a b⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, e.le.trans b, c⟩, ⟨a.trans e.le, b, d⟩, e, fun T t => f T t.2.2⟩⟩
variable (r ψ) in
def cohomologyCharacter : Γ → ℂ_[p] := t0t (precompRepresentation p r) (ContinuousTwistedCocycles ψ) - t0t (precompRepresentation p r) (TwistedCoboundaries ψ)
variable (r ψ) in
def isStepCharacter (P : (_ _ : Submodule ℂ_[p] (V → ℂ_[p])) → Prop) (χ : Γ → ℂ_[p]) : Prop := ∃ S' S, IsSimpleStep₃ (Set.range (t0n r)) ψ S' S ∧ P S' S ∧ χ = t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S'
variable [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (h : isPointPreservingMonoid p (Set.range (t0n r))) (c : Continuous ψ)
include h c
omit [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] in
theorem isStableSubmodule_coboundaries_cocycles : isStableSubmodule₂ (precompRepresentation p r) (TwistedCoboundaries ψ) ∧ isStableSubmodule₂ (precompRepresentation p r) (ContinuousTwistedCocycles ψ) ∧ TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := ⟨(t0_S.1 (stable_coboundaries_and_cocycles h c).1).2.2, (t0_S.1 (stable_coboundaries_and_cocycles h c).2).2.2, (stable_coboundaries_and_cocycles h c).2.1⟩
theorem t0_on {g A} (o : IsActionOnCohomology ψ (t0n r g) A) : LinearMap.trace _ _ A = cohomologyCharacter r ψ g :=
  t0_q (isStableSubmodule_coboundaries_cocycles h c).1 (isStableSubmodule_coboundaries_cocycles h c).2.1 (isStableSubmodule_coboundaries_cocycles h c).2.2 (mkQ_surjective ((TwistedCoboundaries ψ).submoduleOf _)) (fun _ => Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf _)) fun v => let ⟨_, a, b⟩ := o v; (congrArg (mkQ _) (Subtype.ext a.symm)).trans b.symm
theorem t0_I {σ : ι → MatrixRepresentation Γ ℂ_[p]} (I : ∀ j, (σ j).IsAbsolutelyIrreducible₂) (e : cohomologyCharacter r ψ = ∑ j, (σ j).ch) (s : IsSimpleStep₃ (Set.range (t0n r)) ψ S' S) {j} (o : (σ j).ch = t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S') (b) :
    memOtherKernels (constituentAnnihilators (t0n r) ψ) (compatibleAlgebraSubmodule (t0n r) S' S) b ↔ ∀ i, (σ i).ch ≠ (σ j).ch → (σ i).ev (.id _) b = 0 := by
  have k {T' T} (t : IsSimpleStep₃ (Set.range (t0n r)) ψ T' T) {i} (o : (σ i).ch = _) b : (σ i).ev (.id _) b = 0 ↔ b ∈ compatibleAlgebraSubmodule (t0n r) T' T := have := finiteDimensional_of_le t.2.1.2.1; (ev_eq_zero_iff_actsIntoSubmodule (I i) (t0_C.1 t).2.2 o b).trans (mem_compatibleAlgebraSubmodule_iff_actsInto r).symm
  refine ⟨fun q i n => ?_, ?_⟩
  · obtain ⟨T', T, u, v, w, z⟩ := exists_isSimpleStableStep_character_eq (isStableSubmodule_coboundaries_cocycles h c).1 (isStableSubmodule_coboundaries_cocycles h c).2.1 I e (isStableSubmodule_coboundaries_cocycles h c).2.2 i
    have t := t0_C.2 ⟨u, v, w⟩
    obtain ⟨y, y1, y2⟩ := t0_k0 (I j) (I i) n
    have := NeZero.mk (I j).1
    exact (k t z b).2 (q _ ⟨T', T, t, rfl⟩ fun m => one_ne_zero (y1.symm.trans ((k s o y).2 (m ▸ (k t z y).1 y2))))
  · rintro q _ ⟨T', T, t, rfl⟩ n
    obtain ⟨i, z⟩ := t0_st (isStableSubmodule_coboundaries_cocycles h c).1 (isStableSubmodule_coboundaries_cocycles h c).2.1 I e (t0_C.1 t).2.2 (t0_C.1 t).1 (t0_C.1 t).2.1
    exact (k t z b).1 (q i fun m => n (Submodule.ext fun y => by rw [← k t z, ← k s o]; exact ⟨t0_ker (I j) m.symm, t0_ker (I i) m⟩))
theorem characterTypeDim_isStepCharacter_eq {P} (hP : ∀ S' S T' T, IsSimpleStep₃ (Set.range (t0n r)) ψ S' S → IsSimpleStep₃ (Set.range (t0n r)) ψ T' T → t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S' = t0t (precompRepresentation p r) T - t0t (precompRepresentation p r) T' → P S' S → P T' T) {n M m} (s : IsStableCocycleSubmodule (Set.range (t0n r)) ψ M)
    (q : hasPureChain (Set.range (t0n r)) ψ P n M m) : characterTypeDim (isStepCharacter r ψ P) (t0t (precompRepresentation p r) M - t0t (precompRepresentation p r) (TwistedCoboundaries ψ)) = m := by
  induction n generalizing M m with
  | zero =>
    obtain ⟨rfl, rfl⟩ := q
    exact (t0_v (ρ := (Empty.elim : _ → MatrixRepresentation Γ ℂ_[p])) (by simp) (by simp) _).trans (by simp [dimOfCharacterType])
  | succ n i =>
    obtain ⟨C, t, m, u, v, w, x, rfl⟩ := q
    have := finiteDimensional_of_le s.2.1
    have := finiteDimensional_of_le u.2.1
    rw [← sub_add_sub_cancel' (t0t (precompRepresentation p r) C) _ (t0t (precompRepresentation p r) M), (characterTypeDim_add (t0_y (isStableSubmodule_coboundaries_cocycles h c).1 (t0_S.1 u).2.2 u.1) (t0_y (t0_S.1 u).2.2 (t0_S.1 s).2.2 v)).2, i u x, characterTypeDim_sub_eq_ite (t0_S.1 u).2.2 (t0_S.1 s).2.2 v fun T' T a b d => ?_]
    have d := t0_C.2 ⟨u.1.trans a, b.trans s.2.1, d⟩
    exact .trans ⟨fun ⟨_, _, a, b, e⟩ => hP _ _ _ _ a d e.symm b, fun a => ⟨_, _, d, a, rfl⟩⟩ (w _ _ b a d)
end
theorem continuous_eval_C_eq {I : Type} {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (z) : e (C z) = zC p z :=
  congrFun (PadicInt.denseRange_intCast.equalizer (c.comp WithPiTopology.continuous_C) continuous_padicInt_to_padicComplex₂ (funext fun n => by simp)) z
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O W : Subgroup Q} {h h' : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {r : Γ →* MulAut O}
variable (W) in
def isDirectionBasis (l : Λ → Q → ℤ_[p]) : Prop := (∀ a, IsZeroExtendedHom W (l a) ∧ IsZeroExtendedHom W (zC p ∘ l a)) ∧ ∀ m : Q → ℂ_[p], IsZeroExtendedHom W m → ∃ c : Λ → ℂ_[p], ∀ y, m y = ∑ a, c a * zC p (l a y)
variable (χ r) in
def t0T (T : Γ → SurfacePowerSeriesRing p h) : Prop := ∀ g (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) →
  ∃ A, IsActionOnCohomology ψ (t0n r g) A ∧ LinearMap.trace _ _ A = ev (T g)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (hr : isPointPreservingMonoid p (Set.range (t0n r))) {T : Γ → SurfacePowerSeriesRing p h} (hT : t0T χ r T)
  {φ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h'} (cφ : Continuous φ) {e : SurfacePowerSeriesRing p h' →+* ℂ_[p]} (ce : Continuous e) {ψ : Pt p O} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (he : ∀ y, e (φ (χ y)) = ψ y) (n1 : ψ ≠ 1)
include p2 hQ u hr hT cφ ce he n1
omit hr hT cφ ce [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] in
theorem exists_eval_map_X_ne_zero : ∃ i, e (φ (X i)) ≠ 0 := not_forall.1 fun o => n1 (MonoidHom.ext fun y => (he y).symm.trans (kl_one (exists_foxVector p2 hQ u) (e.comp φ) o y))
theorem t0_H : cohomologyCharacter r ψ = e ∘ φ ∘ T := funext fun g => by
  obtain ⟨A, a, b⟩ := hT g _ (e.comp φ) ψ (ce.comp cφ) (MonoidHom.ext fun y => (he y).symm) ((exists_eval_map_X_ne_zero p2 hQ u he n1).imp fun _ => Ne.isUnit)
  exact (t0_on hr (((ce.comp cφ).comp u.2.2.1).congr he) a).symm.trans b
theorem killsDirection_iff_sum_eq_zero {l : Λ → Q → ℤ_[p]} {D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h'} (hD : ∀ a, Continuous (D a) ∧ isDerivationAlong₃ (.id _) (D a) ∧ ∀ y : O, D a (φ (χ y)) = C (l a y) * φ (χ y)) {σ : ι → MatrixRepresentation Γ ℂ_[p]} {δ}
    (G : isCharacterSumWithDerivatives (e ∘ φ ∘ T) (fun a g => e (D a (φ (T g)))) σ δ) {S' S} (s : IsSimpleStep₃ (Set.range (t0n r)) ψ S' S) {j} (o : (σ j).ch = t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S') (c : Λ → ℂ_[p]) (m : O → ℂ_[p]) (q : ∀ y, m y = ∑ a, c a * zC p (l a y)) :
    Kw (Set.range (t0n r)) ψ S' S m ↔ ∀ g, ∑ a, c a * δ j a g = 0 := by
  have cψ : Continuous ψ := ((ce.comp cφ).comp u.2.2.1).congr he
  obtain ⟨w, z⟩ : ∃ w : SurfacePowerSeriesRing p h' →+* DualNumber ℂ_[p], ∀ x, (w x).fst = e x ∧ (w x).snd = ∑ a, c a * e (D a x) := exists_dualNumber_hom_of_derivations (fun a => (hD a).2.1.cp e (.id _)) c
  have cw : Continuous w := Continuous.prodMk (ce.congr fun y => (z y).1.symm) ((continuous_finsetSum _ fun a _ => continuous_const.mul (ce.comp (hD a).1)).congr fun y => (z y).2.symm)
  have t : ∀ y, (w.comp φ).toMonoidHom.comp χ y = ⟨ψ y, ψ y * m y⟩ := fun y => TrivSqZeroExt.ext ((z _).1.trans (he y)) ((z _).2.trans (show _ = ψ y * m y by
    rw [q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [(hD a).2.2, map_mul, continuous_eval_C_eq ce, he]; ring))
  have k : ∀ g, ∃ A, IsActionOnCohomology ((w.comp φ).toMonoidHom.comp χ) (t0n r g) A ∧ (LinearMap.trace _ _ A).snd = ∑ a, c a * e (D a (φ (T g))) := fun g => by
    obtain ⟨A, a, b⟩ := hT g _ (w.comp φ) _ (cw.comp cφ) rfl ((exists_eval_map_X_ne_zero p2 hQ u he n1).imp fun i n => isUnit_iff_isUnit_fst.2 (Ne.isUnit fun o => n ((z _).1.symm.trans o)))
    exact ⟨A, a, (congrArg snd b).trans (z _).2⟩
  refine (killsDirection_iff_vanishes_on_memOtherKernels (fun g k => by ext; simp [t0n]) t k).2.trans (.trans (forall₂_congr fun b b' => ?_) (G.2.2 c j))
  rw [t0_I hr cψ G.1 ((t0_H p2 hQ u hr hT cφ ce he n1).trans G.2.1) s o, t0_I hr cψ G.1 ((t0_H p2 hQ u hr hT cφ ce he n1).trans G.2.1) s o, ← and_imp, ← forall_and]
  refine imp_congr (forall_congr' fun _ => imp_and.symm) (Eq.congr_left ?_)
  induction b * b' using induction_linear with
  | zero => simp
  | add _ _ u v => rw [map_add, map_add, u, v]
  | single => rw [linearExtension_single_eq_mul, semilinearExtension_single]; rfl
theorem t0_pt {l : Λ → Q → ℤ_[p]} (hl : isDirectionBasis W l) {D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h'} (hD : ∀ a, Continuous (D a) ∧ isDerivationAlong₃ (.id _) (D a) ∧ ∀ y : O, D a (φ (χ y)) = C (l a y) * φ (χ y)) {σ : ι → MatrixRepresentation Γ ℂ_[p]} {δ}
    (G : isCharacterSumWithDerivatives (e ∘ φ ∘ T) (fun a g => e (D a (φ (T g)))) σ δ) {S' S} (s : IsSimpleStep₃ (Set.range (t0n r)) ψ S' S) {j} (o : (σ j).ch = t0t (precompRepresentation p r) S - t0t (precompRepresentation p r) S') : R2' W (Set.range (t0n r)) ψ S' S ↔ t0M (δ j) := by
  have k := killsDirection_iff_sum_eq_zero p2 hQ u hr hT cφ ce he n1 hD G s o
  have ho : ∀ c : Λ → ℂ_[p], IsZeroExtendedHom W fun y => ∑ a, c a * zC p (l a y) := fun c => ⟨continuous_finsetSum _ fun a _ => continuous_const.mul (hl.1 a).2.1, fun y m => Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hl.1 a).2.2.1 y m),
    fun y m z n => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => (congrArg _ ((hl.1 a).2.2.2 y m z n)).trans (mul_add ..)⟩
  have q : ∀ (α β : ℂ_[p]) (c c' : Λ → ℂ_[p]) (y), α * ∑ a, c a * zC p (l a y) + β * ∑ a, c' a * zC p (l a y) = ∑ a, (α * c a + β * c' a) * zC p (l a y) := by simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [t0_m]
  refine ⟨fun ⟨m, m', a, b, d⟩ => ?_, fun ⟨c, c', d⟩ => ⟨_, _, ho c, ho c', fun α β w => d α β ((k (fun a => α * c a + β * c' a) _ fun y => q α β c c' y).1 (by exact w))⟩⟩
  obtain ⟨c, a⟩ := hl.2 m a
  obtain ⟨c', b⟩ := hl.2 m' b
  exact ⟨c, c', fun α β w => d α β ((k (fun a => α * c a + β * c' a) _ fun y => (show α * m y + β * m' y = _ by rw [a, b]).trans (q α β c c' y)).2 w)⟩
theorem step_class_iff {l : Λ → Q → ℤ_[p]} (hl : isDirectionBasis W l) {D : Λ → SurfacePowerSeriesRing p h' →+ SurfacePowerSeriesRing p h'} (hD : ∀ a, Continuous (D a) ∧ isDerivationAlong₃ (.id _) (D a) ∧ ∀ y : O, D a (φ (χ y)) = C (l a y) * φ (χ y)) {σ : ι → MatrixRepresentation Γ ℂ_[p]} {δ}
    (G : isCharacterSumWithDerivatives (e ∘ φ ∘ T) (fun a g => e (D a (φ (T g)))) σ δ) (j) : isStepCharacter r ψ (R2' W (Set.range (t0n r)) ψ) (σ j).ch ↔ t0M (δ j) := by
  have cψ : Continuous ψ := ((ce.comp cφ).comp u.2.2.1).congr he
  refine ⟨fun ⟨_, _, a, b, c⟩ => (t0_pt p2 hQ u hr hT cφ ce he n1 hl hD G a c).1 b, fun m => ?_⟩
  obtain ⟨S', S, a, b, c, d⟩ := exists_isSimpleStableStep_character_eq (isStableSubmodule_coboundaries_cocycles hr cψ).1 (isStableSubmodule_coboundaries_cocycles hr cψ).2.1 G.1 ((t0_H p2 hQ u hr hT cφ ce he n1).trans G.2.1) (isStableSubmodule_coboundaries_cocycles hr cψ).2.2 j
  exact ⟨S', S, t0_C.2 ⟨a, b, c⟩, (t0_pt p2 hQ u hr hT cφ ce he n1 hl hD G (t0_C.2 ⟨a, b, c⟩) d).2 m, d⟩
end ProPGrothendieck.VirtuallySolubleAction

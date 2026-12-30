import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap Module
open scoped Classical
section
variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F] (π : E →ₗ[K] F) {B N : Submodule K E} (h : ∀ x ∈ N, π x = 0 → x ∈ B)
include h
theorem injective_mod_iff_det_sum_smul_ne_zero {I : Type} [Fintype I] (f : I → End K E) (a : ∀ i, ∀ x ∈ N, f i x ∈ N) (b : ∀ i, ∀ x ∈ B, f i x ∈ B) : ∃ (n : ℕ) (M : I → Matrix (Fin n) (Fin n) K), ∀ c : I → K,
    ((∀ x ∈ N, ∑ i, c i • f i x ∈ B → x ∈ B) ↔ (∑ i, c i • M i).det ≠ 0) ∧ ((∑ i, c i • M i).det ≠ 0 → ∀ y ∈ N, ∃ x ∈ N, ∑ i, c i • f i x - y ∈ B) := by
  have : FiniteDimensional K (N ⧸ ker (π ∘ₗ N.subtype)) := (quotKerEquivRange _).symm.finiteDimensional
  have : FiniteDimensional K (N ⧸ B.comap N.subtype) := .of_surjective _ (factor_surjective (p := ker (π ∘ₗ N.subtype)) fun x o => h x x.2 o)
  let g := fun i => mapQ (B.comap N.subtype) (B.comap N.subtype) ((f i).restrict (a i)) fun x o => b i _ o
  let e := finBasis K (N ⧸ B.comap N.subtype)
  refine ⟨_, fun i => toMatrix e e (g i), fun c => ?_⟩
  have k : ∀ x y : N, (∑ i, c i • g i) (mkQ _ x) = mkQ _ y ↔ ∑ i, c i • f i x - y ∈ B := fun x y => by
    rw [show (∑ i, c i • g i) (mkQ _ x) = mkQ _ (∑ i, c i • (f i).restrict (a i) x) by simp [g, map_sum]; rfl]
    exact (Submodule.Quotient.eq _).trans (by simp)
  rw [show ∑ i, c i • toMatrix e e (g i) = toMatrix e e (∑ i, c i • g i) by simp, det_toMatrix, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  refine ⟨⟨fun o => (isUnit_iff_ker_eq_bot _).2 (ker_eq_bot'.2 ((mkQ_surjective _).forall.2 fun x q => (Quotient.mk_eq_zero _).2 (o x x.2 (by simpa using (k x 0).1 q)))),
    fun o x m q => (Quotient.mk_eq_zero (B.comap N.subtype) (x := ⟨x, m⟩)).1 (ker_eq_bot'.1 ((isUnit_iff_ker_eq_bot _).1 o) (mkQ _ ⟨x, m⟩) ((k ⟨x, m⟩ 0).2 (by simpa using q)))⟩, fun o y m => ?_⟩
  obtain ⟨x, q⟩ := (mkQ_surjective _).exists.1 (range_eq_top.1 ((isUnit_iff_range_eq_top _).1 o) (mkQ _ ⟨y, m⟩))
  exact ⟨x, x.2, (k x _).1 q⟩
end
variable {p : ℕ} [Fact p.Prime] {O Γ J : Type} [Group O] [TopologicalSpace O] (Y : SplittingPointData p O O Γ)
namespace SplittingPointData
def e0 : SplittingPointData p O O Empty := ⟨Y.j, nofun, nofun, Y.ω, Y.ψ, Y.χ, Y.A, Y.C', Y.C, Y.D, Y.cj, nofun, nofun, Y.e, nofun, Y.n1, Y.n2, ⟨Y.sA.1, Y.sA.2.1, by simp⟩, ⟨Y.s'.1, Y.s'.2.1, by simp⟩, ⟨Y.sC.1, Y.sC.2.1, by simp⟩,
  ⟨Y.sD.1, Y.sD.2.1, by simp⟩, Y.le, Y.inj, fun _ => nofun⟩
def df (g : Γ) : End ℂ_[p] (CoordinateBilinearMap₂ p O O) := ⟨⟨fun S => S.compl₁₂ (funLeft _ _ (Y.a g)) (funLeft _ _ (Y.k g)) - S.compr₂ (funLeft _ _ (Y.k g)), fun _ _ => ext₂ fun _ _ => add_sub_add_comm _ _ _ _⟩, fun c _ => ext₂ fun _ _ => (smul_sub c _ _).symm⟩
end SplittingPointData
def mp (A C D : Submodule ℂ_[p] (O → ℂ_[p])) : Submodule ℂ_[p] (CoordinateBilinearMap₂ p O O) := A.compatibleMaps (C.compatibleMaps D)
namespace SplittingPointData
def H : Submodule ℂ_[p] (CoordinateBilinearMap₂ p O O) := mp Y.A Y.C (ContinuousTwistedCocycles (Y.ψ * Y.χ)) ⊓ (mp (TwistedCoboundaries Y.ω) Y.C (TwistedCoboundaries (Y.ψ * Y.χ)) ⊓ mp Y.A (TwistedCoboundaries Y.χ) (TwistedCoboundaries (Y.ψ * Y.χ)))
theorem mH {S} : S ∈ Y.H ↔ Y.e0.IsPrimitiveSection 0 S := ⟨fun h v m c n => by
  simp only [zero_smul, add_zero, sub_zero]
  exact ⟨pr_zero_iff_mem_cocycles.2 (h.1 m n), h.2.1 (sub_one_mem_coboundaries _) n, h.2.2 m (sub_one_mem_coboundaries _), nofun⟩, fun s => ⟨fun _ m _ n => (Y.e0.s0 s m n).1, fun _ m _ n => (Y.e0.s0 s (Y.sA.1 m) n).2 (.inl m), fun _ m _ n => (Y.e0.s0 s m (Y.sC.1 n)).2 (.inr n)⟩⟩
theorem dm {A C D} (g) (a : ∀ v ∈ A, v ∘ Y.a g ∈ A) (c : ∀ v ∈ C, v ∘ Y.k g ∈ C) (d : ∀ v ∈ D, v ∘ Y.k g ∈ D) : ∀ S ∈ mp A C D, Y.df g S ∈ mp A C D := fun _ s v m w n => D.sub_mem (s (a v m) (c w n)) (d _ (s m n))
variable (ω : ∀ g y, Y.ω (Y.a g y) = Y.ω y)
include ω
theorem dH {ε S} (s : Y.e0.IsPrimitiveSection ε S) (g) : Y.df g S ∈ Y.H := Y.mH.2 fun v m c n => by
  have m' := Y.sA.2.2 _ ⟨g, rfl⟩ v m
  have n' := Y.sC.2.2 _ ⟨g, rfl⟩ c n
  obtain ⟨a1, a2, a3, -⟩ := s v m c n
  obtain ⟨b1, b2, b3, -⟩ := s _ m' _ n'
  simp only [zero_smul, add_zero, sub_zero]
  refine ⟨pr_zero_iff_mem_cocycles.2 (pr_zero_iff_mem_cocycles.1 ((congrArg (IsCupProductPrimitive₂ Y.ψ Y.χ · _ _) (sub_eq_zero.2 (congrArg (ε • ·) (Y.aj v g)))).mp (pr_sub₂ b1 (Y.pk a1 g)))), Set.mem_of_eq_of_mem ?_ (sub_mem b2 ((Y.bk g a2).symm ▸ a2)), Set.mem_of_eq_of_mem ?_ (sub_mem b3 ((Y.bk g a3).symm ▸ a3)), nofun⟩
  · exact (congrArg (S · _ - _) (funext fun y => congrArg (· - 1) (ω g y))).trans (add_sub_add_right_eq_sub _ _ _).symm
  change S (v ∘ Y.a g) ((⇑Y.χ - 1) ∘ Y.k g) - S v (⇑Y.χ - 1) ∘ Y.k g = S (v ∘ Y.a g) (⇑Y.χ - 1) - ε • ((v ∘ Y.a g) ∘ Y.j * ⇑Y.χ) - (S v (⇑Y.χ - 1) ∘ Y.k g - ε • ((v ∘ Y.j) ∘ Y.k g * ⇑Y.χ ∘ Y.k g))
  rw [aj, show ⇑Y.χ ∘ Y.k g = Y.χ from funext fun y => (Y.kψ g y).2, show (⇑Y.χ - 1) ∘ Y.k g = ⇑Y.χ - 1 from funext fun y => congrArg (· - 1) (Y.kψ g y).2, sub_sub_sub_cancel_right]
end SplittingPointData
variable {Y} {X : PointCoordinates p O O J J} [Fintype J] (h : X.CoordinatesDeterminePrimitives Y) (j : Y.j = .id O) {I : Type} [Fintype I] (g : I → Γ)
def SplittingPointData.CombinationGivesUniqueness (Y : SplittingPointData p O O Γ) (g : I → Γ) (c : I → ℂ_[p]) : Prop := ∀ S ∈ Y.H, ∑ i, c i • Y.df (g i) S ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ)) → S ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ))
include h j
omit h in
theorem uniqueSolution_j : Y.ω = Y.ψ ∧ Y.a = Y.k := ⟨by rw [Y.e, j]; rfl, funext fun g => DFunLike.ext' (by simpa [j] using Y.ja g)⟩
theorem exists_matrices_uniqueness_iff_det_ne_zero {N} (l : N ≤ Y.H) (a : ∀ g, ∀ x ∈ N, Y.df g x ∈ N) : ∃ (n : ℕ) (M : I → Matrix (Fin n) (Fin n) ℂ_[p]), ∀ c : I → ℂ_[p], ((∀ x ∈ N, ∑ i, c i • Y.df (g i) x ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ)) → x ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ))) ↔ (∑ i, c i • M i).det ≠ 0) ∧
    ((∑ i, c i • M i).det ≠ 0 → ∀ y ∈ N, ∃ x ∈ N, ∑ i, c i • Y.df (g i) x - y ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ))) := by
  obtain ⟨u, e⟩ := exists_leftInverse_on_submodule (funLeft ℂ_[p] ℂ_[p] X.z) (ContinuousTwistedCocycles Y.ω) h.2.1
  obtain ⟨b, f⟩ := exists_leftInverse_on_submodule (funLeft ℂ_[p] ℂ_[p] X.x) (ContinuousTwistedCocycles Y.χ) h.2.2.1
  refine injective_mod_iff_det_sum_smul_ne_zero (F := CoordinateBilinearMap₂ p J J) ⟨⟨fun S => (S.compl₁₂ u b).compr₂ (funLeft _ _ X.x), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun S s o v m c n => ?_) _ (fun i => a _) fun i => Y.dm _ (Y.sA.2.2 _ ⟨_, rfl⟩) (Y.sC.2.2 _ ⟨_, rfl⟩) fun v m => (Y.bk _ m).symm ▸ m
  change S v c ∈ TwistedCoboundaries (Y.ψ * Y.χ)
  rw [← PointCoordinates.lx h ((l s).1 m n), show S v c ∘ X.x = 0 from (congrArg₂ (S · · ∘ X.x) (e v (Y.sA.2.1 m)).symm (f c (Y.sC.2.1 n)).symm).trans (congr_fun₂ o _ _), map_zero]
  exact zero_mem _
omit h in
theorem character_action_apply_eq (g y) : Y.ω (Y.a g y) = Y.ω y := by rw [(uniqueSolution_j j).1, (uniqueSolution_j j).2]; exact (Y.kψ g y).1
theorem exists_algebraic_uniqueness_combination {c} (u : Y.CombinationGivesUniqueness g c) : ∃ c' : I → PadicAlgCl p, Y.CombinationGivesUniqueness g (algebraMap _ _ ∘ c') := by
  obtain ⟨n, M, k⟩ := exists_matrices_uniqueness_iff_det_ne_zero h j g le_rfl fun g S s => Y.dH (character_action_apply_eq j) (Y.mH.1 s) g
  obtain ⟨c', o⟩ := (DenseRange.piMap fun _ : I => UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_mem_open (s := {c : I → ℂ_[p] | (∑ i, c i • M i).det ≠ 0}) (isOpen_ne_fun (by fun_prop) continuous_const) ⟨c, (k c).1.1 u⟩
  exact ⟨c', (k _).1.2 o⟩
theorem exists_solution_combination_mem_coboundaries (cχ : Continuous Y.χ) {w} (μ : X.μ w = 1) {c} (u : Y.CombinationGivesUniqueness g c) : ∃ S, Y.e0.IsPrimitiveSection 1 S ∧ ∑ i, c i • Y.df (g i) S ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ)) := by
  obtain ⟨n, M, k⟩ := exists_matrices_uniqueness_iff_det_ne_zero h j g le_rfl fun g S s => Y.dH (character_action_apply_eq j) (Y.mH.1 s) g
  obtain ⟨l1, e1⟩ := exists_linearMap_sub_one_eq_one Y.n1
  obtain ⟨l2, e2⟩ := exists_linearMap_sub_one_eq_one Y.n2
  let q : End ℂ_[p] (O → ℂ_[p]) := .id - l1.smulRight (⇑Y.ω - 1)
  obtain ⟨S, e⟩ : ∃ S : CoordinateBilinearMap₂ p O O, ∀ v c, S v c = X.L (X.κ (q v) (c - l2 c • (⇑Y.χ - 1)) • w) + X.Q (q v) (c - l2 c • (⇑Y.χ - 1)) - l1 v • c + l2 c • (q v * Y.χ) :=
    ⟨(X.κ.compr₂ (X.L ∘ₗ toSpanSingleton _ _ w) + X.Q).compl₁₂ q (.id - l2.smulRight (⇑Y.χ - 1)) - l1.smulRight .id + (l2.smulRight (mulRight ℂ_[p] ⇑Y.χ ∘ₗ q)).flip, fun _ _ => rfl⟩
  have s : Y.e0.IsPrimitiveSection 1 S := fun v m c n => by
    have m' : q v ∈ ContinuousTwistedCocycles Y.ψ := (uniqueSolution_j j).1 ▸ Y.sA.2.1 (sub_mem m (smul_mem _ _ (Y.sA.1 (sub_one_mem_coboundaries _))))
    have t := h.1 _ m' _ (Y.sC.2.1 (sub_mem n (smul_mem _ (l2 c) (Y.sC.1 (sub_one_mem_coboundaries _)))))
    obtain ⟨b, b1, b2⟩ := (t.2 (_ • w)).2 (by rw [map_smul, μ, smul_eq_mul, mul_one])
    have z := mem_continuousTwistedCocycles_iff₂.1 (Y.sC.2.1 n)
    have z' := mem_continuousTwistedCocycles_iff₂.1 m'
    change IsCupProductPrimitive₂ Y.ψ Y.χ (_ • v ∘ Y.j) c _ ∧ S (⇑Y.ω - 1) c + _ ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ S v (⇑Y.χ - 1) - _ • (v ∘ Y.j * ⇑Y.χ) ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ _
    rw [e, e, e, ← b2, ← t.1 b b1, e1, e2, show q (⇑Y.ω - 1) = 0 from sub_eq_zero.2 ((congrArg (· • _) e1).trans (one_smul _ _)).symm, j]
    refine ⟨⟨(b1.1.sub (z.1.const_smul _)).add ((z'.1.mul cχ).const_smul _), fun x y => ?_⟩, by simp, Set.mem_of_eq_of_mem (funext fun y => ?_) (smul_mem _ (-l1 v) (sub_one_mem_coboundaries _)), nofun⟩
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, b1.2, z.2, z'.2]; simp [q, (uniqueSolution_j j).1]; ring
    simp [q, (uniqueSolution_j j).1]; ring
  obtain ⟨T, t, f⟩ := (k c).2 ((k c).1.1 u) _ (sum_mem fun i _ => smul_mem _ (c i) (Y.dH (character_action_apply_eq j) s (g i)))
  refine ⟨S - T, fun v m c n => ?_, by simpa [smul_sub] using neg_mem f⟩
  obtain ⟨a1, a2, a3, -⟩ := s v m c n
  exact ⟨sub_zero ((1 : ℂ_[p]) • v ∘ Y.j) ▸ pr_sub₂ a1 (pr_zero_iff_mem_cocycles.2 (t.1 m n)), Set.mem_of_eq_of_mem (sub_add_eq_add_sub _ _ _) (sub_mem a2 (t.2.1 (sub_one_mem_coboundaries _) n)), Set.mem_of_eq_of_mem (sub_right_comm _ _ _) (sub_mem a3 (t.2.2 m (sub_one_mem_coboundaries _))), nofun⟩
theorem splitting_iff_forall_difference_mem {c S A C D} (u : Y.CombinationGivesUniqueness g c) (s : Y.e0.IsPrimitiveSection 1 S) (t : ∑ i, c i • Y.df (g i) S ∈ mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ))) (a : IsStableCocycleSubmodule (Set.range (Y.k ·)) Y.ψ A) (b : IsStableCocycleSubmodule (Set.range (Y.k ·)) Y.χ C) (d : IsStableCocycleSubmodule (Set.range (Y.k ·)) (Y.ψ * Y.χ) D)
    (lA : A ≤ Y.A) (lC : C ≤ Y.C) : HasInvariantPrimitives (Set.range (Y.k ·)) Y.ψ Y.χ A (TwistedCoboundaries Y.χ) C D ↔ ∀ g, Y.df g S ∈ mp A C D := by
  obtain ⟨e1, e2⟩ := uniqueSolution_j j
  have dv : ∀ g S v c, Y.df g S v c = S (v ∘ Y.k g) (c ∘ Y.k g) - S v c ∘ Y.k g := fun g S v c => congrArg (fun a : Γ → O →* O => S (v ∘ a g) (c ∘ Y.k g) - S v c ∘ Y.k g) e2
  have s' : ∀ v ∈ A, ∀ c ∈ C, IsCupProductPrimitive₂ Y.ψ Y.χ v c (S v c) ∧ S (⇑Y.ψ - 1) c + c ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ S v (⇑Y.χ - 1) - v * Y.χ ∈ TwistedCoboundaries (Y.ψ * Y.χ) := fun v m c n => by simpa [SplittingPointData.e0, j, e1, -map_sub] using s v (lA m) c (lC n)
  refine ⟨fun ⟨S', q⟩ => ?_, fun o => ⟨S, fun v m c n => ⟨(s' v m c n).1, fun e _ => e ▸ (s' v m c n).2.1, fun e => e ▸ (s' v m c n).2.2, ?_⟩⟩⟩
  · obtain ⟨r, r1⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
    obtain ⟨r', r2⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
    replace r1 : ∀ v ∈ A, (r v).1 = v := fun v m => congrArg Subtype.val (LinearMap.congr_fun r1 ⟨v, m⟩)
    replace r2 : ∀ v ∈ C, (r' v).1 = v := fun v m => congrArg Subtype.val (LinearMap.congr_fun r2 ⟨v, m⟩)
    obtain ⟨T, e⟩ : ∃ T : CoordinateBilinearMap₂ p O O, ∀ v c, T v c = S (r v) (r' c) - S' (r v) (r' c) := ⟨(S - S').compl₁₂ (A.subtype ∘ₗ r) (C.subtype ∘ₗ r'), fun _ _ => rfl⟩
    have b1 := a.1 (sub_one_mem_coboundaries _)
    have b2 := b.1 (sub_one_mem_coboundaries _)
    have mT : T ∈ Y.H := Y.mH.2 fun v _ c _ => by
      change IsCupProductPrimitive₂ Y.ψ Y.χ _ c _ ∧ T (⇑Y.ω - 1) c + _ ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ T v (⇑Y.χ - 1) - _ ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ _
      simp only [zero_smul, add_zero, sub_zero, e, e1, r1 _ b1, r2 _ b2]
      exact ⟨pr_zero_iff_mem_cocycles.2 (pr_zero_iff_mem_cocycles.1 (sub_self (r v).1 ▸ pr_sub₂ (s' _ (r v).2 _ (r' c).2).1 (q _ (r v).2 _ (r' c).2).1)), Set.mem_of_eq_of_mem (add_sub_add_right_eq_sub _ _ _).symm (sub_mem (s' _ b1 _ (r' c).2).2.1 ((q _ b1 _ (r' c).2).2.1 rfl (e1 ▸ Y.n1))),
        Set.mem_of_eq_of_mem (sub_sub_sub_cancel_right _ _ _).symm (sub_mem (s' _ (r v).2 _ b2).2.2 ((q _ (r v).2 _ b2).2.2.1 rfl)), nofun⟩
    have st := fun g => Y.dm g (e2 ▸ a.2.2 _ ⟨g, rfl⟩) (b.2.2 _ ⟨g, rfl⟩) (d.2.2 _ ⟨g, rfl⟩)
    have k1 : ∀ g, Y.df g S - Y.df g T ∈ mp A C D := fun g => by
      rw [← map_sub, ← sub_add_cancel (S - T) S', map_add]
      exact add_mem (st g _ fun v m c n => show S v c - T v c - S' v c ∈ D by rw [e, r1 v m, r2 c n]; simp) fun v m c n => Set.mem_of_eq_of_mem (s := (D : Set _)) (dv g S' v c) ((q v m c n).2.2.2 _ ⟨g, rfl⟩).1
    have lB : mp Y.A Y.C (TwistedCoboundaries (Y.ψ * Y.χ)) ≤ mp A C D := fun _ o _ m _ n => d.1 (o (lA m) (lC n))
    obtain ⟨n, M, k⟩ := exists_matrices_uniqueness_iff_det_ne_zero h j g (N := Y.H ⊓ mp A C D) inf_le_left fun g S s => ⟨Y.dH (character_action_apply_eq j) (Y.mH.1 s.1) g, st g S s.2⟩
    obtain ⟨T', t', f⟩ := (k c).2 ((k c).1.1 fun x m => u x m.1) (∑ i, c i • Y.df (g i) T) ⟨sum_mem fun i _ => smul_mem _ _ (Y.dH (character_action_apply_eq j) (Y.mH.1 mT) _), by
      simpa [smul_sub] using sub_mem (lB t) (sum_mem (t := Finset.univ) fun i _ => smul_mem _ (c i) (k1 (g i)))⟩
    exact fun g => (sub_mem_iff_left _ (st g T ((sub_mem_iff_right _ t'.2).1 (lB (u _ (sub_mem t'.1 mT) (by simpa [smul_sub] using f)))))).1 (k1 g)
  rintro _ ⟨g, rfl⟩
  rw [← dv]
  refine ⟨o g m n, ?_⟩
  split_ifs with w
  exacts [(Y.dH (character_action_apply_eq j) s g).2.2 (lA m) w, trivial]
omit h in
theorem exists_in_of_ft (f : TensorHasNoCommonConstituent (Set.range (Y.k ·)) Y.ψ Y.χ Y.C) (eA : Y.A = ContinuousTwistedCocycles Y.ψ) : ∃ (T : Finset (O → O)) (g : T → Γ) (c : T → ℂ_[p]), Y.CombinationGivesUniqueness g c := by
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := f
  obtain ⟨e1, e2⟩ := uniqueSolution_j j
  choose g e using fun k : b.support => b1 k.2
  obtain ⟨r, r1⟩ := Y.A.subtype.exists_leftInverse_of_injective Y.A.ker_subtype
  obtain ⟨r', r2⟩ := Y.C.subtype.exists_leftInverse_of_injective Y.C.ker_subtype
  replace r1 : ∀ v ∈ Y.A, (r v).1 = v := fun v m => congrArg Subtype.val (LinearMap.congr_fun r1 ⟨v, m⟩)
  replace r2 : ∀ v ∈ Y.C, (r' v).1 = v := fun v m => congrArg Subtype.val (LinearMap.congr_fun r2 ⟨v, m⟩)
  refine ⟨_, g, (b ·), fun S s o v m c n => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (TwistedCoboundaries (Y.ψ * Y.χ)) _).1 fun l q => ?_⟩
  rw [mem_dualAnnihilator] at q
  have t := b3 ((S.compl₁₂ (Y.A.subtype ∘ₗ r) (Y.C.subtype ∘ₗ r')).compr₂ l) (LinearMap.ext fun c => q _ (s.2.1 (Set.mem_of_eq_of_mem (r1 _ (Y.sA.1 (e1 ▸ sub_one_mem_coboundaries _))) (e1 ▸ sub_one_mem_coboundaries _)) (r' c).2))
    (LinearMap.ext fun v => q _ (s.2.2 (r v).2 (Set.mem_of_eq_of_mem (r2 _ (Y.sC.1 (sub_one_mem_coboundaries _))) (sub_one_mem_coboundaries _)))) v (eA ▸ m) c n
  have w := q _ (add_mem (o m n) (b2 _ (s.1 m n)))
  simp only [Finsupp.sum, ← Finset.sum_coe_sort b.support, compr₂_apply, compl₁₂_apply, comp_apply, subtype_apply, r1 v m, r2 c n, LinearMap.sum_apply, ← Finset.sum_add_distrib, map_sum] at t w
  refine t.symm.trans (Eq.trans (Finset.sum_congr rfl fun k _ => ?_) w)
  rw [r1 _ (e k ▸ e2 ▸ Y.sA.2.2 _ ⟨g k, rfl⟩ v m), r2 _ (e k ▸ Y.sC.2.2 _ ⟨g k, rfl⟩ c n), ← smul_eq_mul, ← map_smul]
  change _ = l (b k • (S (v ∘ Y.a _) (c ∘ Y.k _) - S v c ∘ Y.k _) + _)
  rw [e2, show ⇑(Y.k (g k)) = k from e k, smul_sub, sub_add_cancel]
end ProPGrothendieck.VirtuallySolubleAction

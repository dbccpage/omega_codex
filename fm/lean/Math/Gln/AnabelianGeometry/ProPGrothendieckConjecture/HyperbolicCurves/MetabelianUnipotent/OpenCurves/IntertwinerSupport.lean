import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.TriangularSemilinearAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Surjectivity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A : Cu X Q) (l : Q → ℂ_[p]) {r : ℕ}
  (R : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧) (V : Fin r → A.P) (T : Set (Fin r)) (f : Fin r → ℂ_[p]⟦X⟧)
def actsTriangularlyOnRows (s : X.Au) : Prop := ∀ κ (g : Fin r → X.Au), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ c ∈ ExponentialSumRing (Set.range l) ∧
    (∀ n, a n ∈ ExponentialSumRing (Set.range l) ∧ (j ∈ T ∨ n ∈ T → a n = 0)) ∧ ∀ d, IsFormalCocycle l d → c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (f j) * R (ga (X.res s) ∘ d ∘ κ.symm) j - f j * ga (X.res s) (R d j)) =
      ∑ n with n < j, a n * ga (X.res s) (R d n)
def rowConditions : Prop := IsCohomologyCoordinates l R ∧ (∀ κ, IsTrivialOnHoms p ⊤ κ → ∃ c ∈ ExponentialSumRing (Set.range l), ∃ N, IsActionMatrix l R κ c N ∧ ∀ j k, N j k ∈ ExponentialSumRing (Set.range l)) ∧ (∀ j, f j ∈ ExponentialSumRing (Set.range l) ∧ f j ≠ 0) ∧ HoldsNearIdentity₃ X (actsTriangularlyOnRows A l R V T f)
variable {A l R V T f}
theorem isFormalCocycle_galois_transform {d : Q → ℂ_[p]⟦X⟧} (F : IsFormalCocycle l d) {κ : MulAut Q} (c : Continuous κ.symm) (σ : padicAbsGaloisGroup p) (w : ∀ u, l (κ u) = cyclotomicScalar σ * σ • l u) : IsFormalCocycle l (ga σ ∘ d ∘ κ.symm) :=
  ⟨fun k => by
    simp only [Function.comp_apply, k2_co]
    exact continuous_const.mul ((galoisExtendCompletion_continuous σ).comp ((F.1 k).comp c)), fun a b => by
    have := w (κ.symm a)
    rw [κ.apply_symm_apply] at this
    simp only [Function.comp_apply, map_mul, F.2, this, ← galoisSeries_exp]
    exact (map_add (seriesGaloisRingEquiv σ) _ _).trans (congrArg _ (map_mul (seriesGaloisRingEquiv σ) _ _))⟩
theorem intertwinerSupport_cocycle_family (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (ro : rowConditions A l R V T f) {H : Subgroup X.Au} (κ : H →* MulAut Q) (G : ∀ s : H, A.IsCompatibleAutomorphismPair s (κ s)) (w : ∀ (s : H) u, l (κ s u) = cyclotomicScalar (X.res s) * X.res s • l u)
    (D : Subgroup H) (tv : ∀ s ∈ D, IsTrivialOnHoms p ⊤ (κ s)) (g : X.Au → Fin r → X.Au) (hg : ∀ (s : H) j, g s j ∈ A.J ∧ s.1 • (V j).1 = g s j • (V j).1) (t : ∀ s : H, actsTriangularlyOnRows A l R V T f s)
    {L : Set ℂ_[p]} (o : Set.range l ⊆ L) (st : ∀ (s : H) f, seriesGaloisRingEquiv (X.res s) f ∈ ExponentialSumRing L ↔ f ∈ ExponentialSumRing L) :
    triangularSemilinearCoordinates (ExponentialSumRing L) D (fun s => seriesGaloisRingEquiv (X.res s)) {d | IsFormalCocycle l d} R (fun s d => d ∘ (κ s).symm) (fun s d => ga (X.res s) ∘ d ∘ (κ s).symm)
      (fun s j => zC p (X.χ s) • ex (l (A.π (g s j))) * ga (X.res s) (f j)) (fun _ => f) T := by
  have ci : ∀ s, Continuous (κ s).symm := fun s => by simpa using (G s⁻¹).1
  refine ⟨ro.1.2, fun s m => ⟨fun d F => ?_, ?_⟩, fun d => by rw [map_one]; rfl, fun x y d => by rw [map_mul]; rfl, fun e γ d => funext fun u => congrArg (ga _ ∘ d) (show ((κ γ)⁻¹ * (κ e)⁻¹) u = ((κ e)⁻¹ * (κ (e * γ * e⁻¹))⁻¹) u by simp [mul_assoc]),
    fun s d F => isFormalCocycle_galois_transform F (ci s) _ (w s), fun s j => ⟨mul_mem ?_
    ((st s _).2 (seriesRing_mono o (ro.2.2.1 j).1)), seriesRing_mono o (ro.2.2.1 j).1, mul_ne_zero (smul_ne_zero (cyclotomicScalar_ne_zero (X.res s)) (right_ne_zero_of_mul_eq_one (expSeries_neg_mul _)))
      ((map_ne_zero_iff _ (seriesGaloisRingEquiv _).injective).2 (ro.2.2.1 j).2), (ro.2.2.1 j).2⟩, fun s j => ?_⟩
  · have := isFormalCocycle_galois_transform F (ci s) 1 fun u => by simp [(tv s m).2 l hl u trivial, cyclotomicScalar, k2_1]
    rwa [show ga (1 : padicAbsGaloisGroup p) = id from funext fun _ => k2_g1] at this
  · obtain ⟨c, a, N, b, e⟩ := ro.2.1 _ (tv s m)
    exact ⟨c, seriesRing_mono o a, N, b, fun j k => seriesRing_mono o (e j k)⟩
  · rw [smul_eq_C_mul, mul_comm]
    exact exp_mul_C_mem_exponentialRing (o ⟨_, rfl⟩) _
  · obtain ⟨c, a, c0, c1, a1, e⟩ := t s _ _ (G s) (hg s) j
    exact ⟨c, a, c0, seriesRing_mono o c1, fun n => ⟨seriesRing_mono o (a1 n).1, (a1 n).2⟩, e⟩
theorem exists_matrix_of_map_exp_sub_one_eq_zero (co : IsCohomologyCoordinates l R) {a : ℕ} (S : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧) (z : S (ex ∘ l - 1) = 0) :
    ∃ (C : Matrix (Fin a) (Fin r) ℂ_[p]⟦X⟧) (δ : ℂ_[p]⟦X⟧), δ ≠ 0 ∧ ∀ d, IsFormalCocycle l d → δ • S d = C *ᵥ R d := by
  obtain ⟨b, b1, b2⟩ := co.2
  obtain ⟨N, hN⟩ : ∃ N : Matrix _ _ _, N = .of fun j k => R (b k) j := ⟨_, rfl⟩
  have s : ∀ {a} (S : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧) (w : Fin r → ℂ_[p]⟦X⟧), S (∑ k, w k • b k) = (Matrix.of fun j k => S (b k) j) *ᵥ w := fun S w =>
    funext fun j => by simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨(.of fun j k => S (b k) j) * N.adjugate, N.det, hN ▸ b2, fun d m => ?_⟩
  obtain ⟨c, c0, e, q⟩ := (co.1 _ (sub_mem ((formalCocycleModule l).smul_mem N.det m) (sum_mem (t := .univ) fun k _ => (formalCocycleModule l).smul_mem ((N.adjugate *ᵥ R d) k) (b1 k)))).1 (by
    rw [map_sub, s, ← hN, Matrix.mulVec_mulVec, Matrix.mul_adjugate, map_smul, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self])
  have := congrArg S q
  rwa [map_smul, map_smul, z, smul_zero, smul_eq_zero, or_iff_right c0, map_sub, s, map_smul, Matrix.mulVec_mulVec, sub_eq_zero] at this
theorem isCohomologyCoordinates_exp_sub_one (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (co : IsCohomologyCoordinates l R) : R (ex ∘ l - 1) = 0 := (co.1 _ (exp_sub_one_mem_formalCocycleModule hl)).2 ⟨1, one_ne_zero, 1, rfl⟩
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem intertwiner_support_subset_matched_relation (y8 : Y8) (hp : p ≠ 2) {A₀ : Cu X P} {u : (Q → ℂ_[p]) → P → ℂ_[p]} (tg₀ : A₀.IsProPGroupOfCurve₂) (tg : A.IsProPGroupOfCurve₂) (uq : IsInjectiveLinearOnHoms A₀ A u) {Γ : Subgroup X.Au} (gq₀ : A₀.IsStableHomTrivialSubgroup Γ) (gq : A.IsStableHomTrivialSubgroup Γ) (ai : A.CommutatorsSpanMatricesOnFreeLines Γ) (fo : A.HasCommonWeightOneKernel l) (wv : A.HasWeight₂ ⊤ 1 l)
    {a : ℕ} {R₀ : (P → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧} {V₀ T₀ f₀} (ro₀ : rowConditions A₀ (u l) R₀ V₀ T₀ f₀) (ro : rowConditions A l R V T f) (hT' : ∀ j, j ∈ T) {S₁ : Set X.Ω} (f₁ : S₁.Finite)
    (β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧) (b1 : ∀ c, IsFormalCocycle l c → IsFormalCocycle (u l) (β c)) (b2 : β (ex ∘ l - 1) = ex ∘ u l - 1)
    (b3 : ∀ s ∈ Γ ⊓ X.PointwiseFixingSubgroup S₁, ∀ μ κ, A₀.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → ∃ e : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex e • β c ∘ μ + b • (ex ∘ u l - 1)) :
    3 ≤ r ∧ ∀ W : Fin a → Fin r → Prop, (∀ i j, W i j → i ∈ T₀) → (∀ z : Fin r → Fin a, (∀ j n, Q2' A₀ A u l ![V₀ (z j), V₀ (z n)] ![V j, V n]) → ∀ j, W (z j) j) →
      ∀ i d, IsFormalCocycle l d → (∀ j, W i j → R d j = 0) → R₀ (β d) i = 0 := by
  refine ⟨(ai ∅ l r R 0 Set.finite_empty fo ro.1 (by simp)).1, fun W r1 r2 => ?_⟩
  have hl := wv.1
  have wv₀ := weight_map_of_isInjectiveLinearOnHoms hp tg uq wv
  have hl₀ := wv₀.1
  obtain ⟨-, u₀, n₀, -⟩ := galoisActionAndLayers_holds p X hp P A₀ tg₀
  obtain ⟨-, u₁, n₁, -⟩ := galoisActionAndLayers_holds p X hp Q A tg
  obtain ⟨S, fS, hT⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and (n₀ ⊤).1 (n₁ ⊤).1) (nearOne_and (nearOne_and gq₀ gq) (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S₁) from ⟨S₁, f₁, fun _ => id⟩))) (nearOne_and (nearOne_and wv₀.2 wv.2) (nearOne_and ro₀.2.2.2 ro.2.2.2)))
    (nearOne_and (nearOne_forall fun j => (n₀ ⊤).2.2 (V₀ j)) (nearOne_forall fun j => (n₁ ⊤).2.2 (V j)))
  choose! g₀ g1 g2 using fun s o => (hT s o).2.1
  choose! g g3 g4 using fun s o => (hT s o).2.2
  choose μ' gμ _ using fun s : X.PointwiseFixingSubgroup S => (hT s s.2).1.1.1.1
  choose κ' gκ _ using fun s : X.PointwiseFixingSubgroup S => (hT s s.2).1.1.1.2
  obtain ⟨μ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup S →* MulAut P, ⇑k = μ' := ⟨.mk' μ' fun a b => u₀ _ _ _ (gμ _) (galoisAction_mul (gμ a) (gμ b)), rfl⟩
  obtain ⟨κ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup S →* MulAut Q, ⇑k = κ' := ⟨.mk' κ' fun a b => u₁ _ _ _ (gκ _) (galoisAction_mul (gκ a) (gκ b)), rfl⟩
  let D := Γ.subgroupOf (X.PointwiseFixingSubgroup S)
  have : D.Normal := ⟨fun n m g => ((hT g g.2).1.1.2.1.1.2 n).1 m⟩
  have w₀ : ∀ s v, u l (μ s v) = cyclotomicScalar (X.res s) * X.res s • u l v := fun s v => by rw [(hT s s.2).1.2.1.1 _ (gμ s) v trivial, pow_one]; rfl
  have w : ∀ s v, l (κ s v) = cyclotomicScalar (X.res s) * X.res s • l v := fun s v => by rw [(hT s s.2).1.2.1.2 _ (gκ s) v trivial, pow_one]; rfl
  have z1 : l 1 = 0 := by simpa using map_mul_of_trivial_cocycle hl 1 1
  have z0 : u l 1 = 0 := by simpa using map_mul_of_trivial_cocycle hl₀ 1 1
  let L : AddSubgroup ℂ_[p] :=
    { carrier := Set.range fun z : Q × P => l z.1 + u l z.2
      zero_mem' := ⟨1, by simp [z1, z0]⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp only [Prod.fst_mul, Prod.snd_mul, map_mul_of_trivial_cocycle hl, map_mul_of_trivial_cocycle hl₀]; ring⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp only [Prod.fst_inv, Prod.snd_inv, additive_cocycle_inv hl trivial, additive_cocycle_inv hl₀ trivial]; ring⟩ }
  have L₀ : Set.range (u l) ⊆ L := by rintro _ ⟨a, rfl⟩; exact ⟨(1, a), by simp [z1]⟩
  have L₁ : Set.range l ⊆ L := by rintro _ ⟨a, rfl⟩; exact ⟨(a, 1), by simp [z0]⟩
  have Ls : ∀ s a b, l (κ s a) + u l (μ s b) = cyclotomicScalar (X.res s) * X.res s • (l a + u l b) := fun s a b => by rw [w, w₀, ← mul_add]; exact congrArg _ (map_add (galoisExtendCompletion _) _ _).symm
  have st : ∀ (s : X.PointwiseFixingSubgroup S) f, seriesGaloisRingEquiv (X.res s) f ∈ ExponentialSumRing L ↔ f ∈ ExponentialSumRing (L : Set ℂ_[p]) := fun s f =>
    k2_rr' _ (by rintro _ ⟨a, rfl⟩; exact ⟨(_, _), Ls s _ _⟩) (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨((κ s).symm a.1, (μ s).symm a.2), rfl⟩, by simp [← Ls]⟩)
  obtain ⟨C, δ, d0, hC⟩ := exists_matrix_of_map_exp_sub_one_eq_zero ro.1 (R₀ ∘ₗ β) (by rw [LinearMap.comp_apply, b2, isCohomologyCoordinates_exp_sub_one hl₀ ro₀.1])
  refine intertwiner_coord_eq_zero_of_support y8 (intertwinerSupport_cocycle_family hl₀ ro₀ μ gμ w₀ D (fun s m => (hT s s.2).1.1.2.1.1.1 m _ (gμ s)) g₀ (fun s j => ⟨(g1 s s.2 j).1, g2 s s.2 j⟩) (fun s => (hT s s.2).1.2.2.1) L₀ st)
    (intertwinerSupport_cocycle_family hl ro κ gκ w D (fun s m => (hT s s.2).1.1.2.1.2.1 m _ (gκ s)) g (fun s j => ⟨(g3 s s.2 j).1, g4 s s.2 j⟩) (fun s => (hT s s.2).1.2.2.2) L₁ st) hT' st β b1 C d0 hC
    (fun s m => ?_) (fun M o => (ai S l r R M fS fo ro.1 fun s m k c N G q => ?_).2) W r1 fun z hz => r2 z fun j n => ?_
  · obtain ⟨e, q⟩ := b3 _ ⟨D.inv_mem m, (hT _ s⁻¹.2).1.1.2.2⟩ _ _ (gμ s⁻¹) (gκ s⁻¹)
    refine ⟨ex e, right_ne_zero_of_mul_eq_one (expSeries_neg_mul e), fun d F => ?_⟩
    obtain ⟨b, q⟩ := q d F
    rw [map_inv, map_inv] at q
    have := congrArg R₀ q
    rwa [map_add, map_smul, map_smul, isCohomologyCoordinates_exp_sub_one hl₀ ro₀.1, smul_zero, add_zero] at this
  · rw [← Subgroup.subgroupOf_map_subtype, ← Subgroup.map_commutator] at m
    obtain ⟨s, m, rfl⟩ := m
    obtain rfl := u₁ _ _ _ (gκ s) G
    exact o s m c N q.2
  obtain ⟨F, P1, G, Q1, P0, Q0, q⟩ := hz j n
  have f0 := ro₀.2.2.1
  have f1 := ro.2.2.1
  obtain ⟨_, ⟨b, rfl⟩, y⟩ := k2_ind j_l1 hp (V j).2.1 L (isCompact_range (((continuousOn_univ.1 hl.2.1).comp continuous_fst).add ((continuousOn_univ.1 hl₀.2.1).comp continuous_snd)))
    (mul_mem (seriesRing_mono L₀ (f0 (z n)).1) (mul_mem (seriesRing_mono L₁ (f1 j).1) P1)) (mul_mem (seriesRing_mono L₀ (f0 (z j)).1) (mul_mem (seriesRing_mono L₁ (f1 n).1) Q1)) (mul_ne_zero (f0 _).2 (mul_ne_zero (f1 _).2 P0))
    (mul_ne_zero (f0 _).2 (mul_ne_zero (f1 _).2 Q0)) (fun s => u l (A₀.π (g₀ s (z j))) + -l (A.π (g s j)) + -u l (A₀.π (g₀ s (z n))) + l (A.π (g s n)))
    ⟨S, fS, fun s o => map_mul_mul_eq_expSeries_mul_of_cross_eq (seriesGaloisRingEquiv (X.res s)) (cyclotomicScalar_ne_zero (X.res s)) (by
      have : f₀ (z j) * (cyclotomicScalar (X.res s) • ex _ * seriesGaloisRingEquiv (X.res s) (f₀ (z n))) * (cyclotomicScalar (X.res s) • ex _ * seriesGaloisRingEquiv (X.res s) (f j)) * f n * seriesGaloisRingEquiv (X.res s) F * G =
        f₀ (z n) * (cyclotomicScalar (X.res s) • ex _ * seriesGaloisRingEquiv (X.res s) (f₀ (z j))) * (cyclotomicScalar (X.res s) • ex _ * seriesGaloisRingEquiv (X.res s) (f n)) * f j * F * seriesGaloisRingEquiv (X.res s) G := q ⟨s, o⟩
      rw [map_mul, map_mul]
      linear_combination this)⟩
  refine ⟨b.1, b.2, nearOne_mono (nearOne_and y (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S) from ⟨S, fS, fun _ => id⟩)) fun s ⟨y, o⟩ v v' b => ?_⟩
  rw [k2_pi A₀ (b 0).1 (g1 s o (z j)).1 ((b 0).2.1.symm.trans (g2 s o _)), k2_pi A₀ (b 1).1 (g1 s o (z n)).1 ((b 1).2.1.symm.trans (g2 s o _)),
    k2_pi A (b 0).2.2.1 (g3 s o j).1 ((b 0).2.2.2.symm.trans (g4 s o _)), k2_pi A (b 1).2.2.1 (g3 s o n).1 ((b 1).2.2.2.symm.trans (g4 s o _)), ← y, sub_eq_add_neg, sub_eq_add_neg]
end
end ProPGrothendieck.HyperbolicCurves

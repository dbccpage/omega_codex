import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SmallTowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Main

noncomputable section
namespace ProPGrothendieck.SO.A.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SurfaceGroupFreeCover AbsoluteGrothendieck.UniformWeights
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
theorem false_of_forall_Fix_imp_Ext [T2Space G] [TotallyDisconnectedSpace G] {g : ℕ} {a b : Fin g → (⊤ : Subgroup G)} {N : Subgroup G} {U : ℕ → Subgroup G} {c : ℕ} (hP : ProP p G) (hS : SurfSys p ⊤ g a b) (hT : IsCofinalOpenNormalTower N U)
    (hne : ∀ i, U (i + 1) ≠ U i) (hBB : BB p N c) (hNZ : ∃ (i g' : ℕ) (a' b' : Fin g' → U i) (l l' : G → ℤ_[p]), SurfSys p (U i) g' a' b' ∧ IsContinuousHomKilling p (U i) N l ∧ IsContinuousHomKilling p (U i) N l' ∧ SecondMomentModules.om p a' b' l l' ≠ 0)
    (H : ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [MeasureValuedCocycles.Pf Φ] (φ : Φ →* G), ProP p Φ → IsFreeProP p (⊤ : Subgroup Φ) → Continuous φ → Function.Surjective φ → ∀ β : ℕ → Φ → ℤ_[p],
      Fam (N.comap φ) (fun i => (U i).comap φ) β → Fix (N.comap φ) (fun i => (U i).comap φ) β → SurfaceGroupFreeCover.Ext (N.comap φ) ((U 0).comap φ) (β 0)) : False := by
  let s : ProPSurfaceGroupDuality.Gen g 0 → G := Sum.elim (fun i => (a i : G)) (Sum.elim (fun i => (b i : G)) Fin.elim0)
  obtain ⟨Φ, _, _, _, _, _, _, x, pr, hC⟩ := surfaceGroupFreeCoverExists_holds₂ p G g s hP hS.2
  obtain ⟨i, g', a', b', l, l', hS', hl, hl', hom⟩ := hNZ
  have hC' := hC
  obtain ⟨hPΦ, ⟨e, hF⟩, hc, hs, hx, hker⟩ := hC'
  have hxk : pr (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have hxR : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ N.comap pr := by rw [Subgroup.mem_comap, hxk]; exact N.one_mem
  obtain ⟨u, hu⟩ := surfaceQuotient_relator_obstruction p G Φ g s x pr (U i) g' a' b' hP hC (hT.2.2.2.1 i).2.1 hS'
  obtain ⟨⟨z, hz1, hz2⟩, hz3⟩ := hu l l' hl.1 hl'.1
  have hNU : N.comap pr ≤ (U i).comap pr := Subgroup.comap_mono (hT.2.2.2.1 i).2.2.2
  have hz0 : z 1 = 0 := by
    have := hz2 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one, map_one, hl.2 1 N.one_mem] at this
    linear_combination -this
  have hInv : Inv (N.comap pr) ((U i).comap pr) z := by
    refine ⟨⟨hz1.mono hNU, fun y hy y' hy' => ?_⟩, fun v hv r hr => ?_⟩
    · rw [hz2 y (hNU hy) y' (hNU hy'), hl.2 _ hy]; ring
    · have e1 := hz2 (v * r) (Subgroup.mul_mem _ hv (hNU hr)) v⁻¹ (Subgroup.inv_mem _ hv)
      have e2 := hz2 v hv r (hNU hr)
      have e3 := hz2 v hv v⁻¹ (Subgroup.inv_mem _ hv)
      have e4 := hl.1.2 (pr v) hv (pr r) (hNU hr)
      rw [mul_inv_cancel, hz0] at e3
      rw [hl'.2 _ hr] at e2
      rw [hl.2 _ hr] at e4
      rw [e1, e2, map_mul, e4]
      linear_combination -e3
  obtain ⟨lam, h1, h2, h3⟩ := surfaceQuotient_integral_classes p G Φ g s x pr N U c hP (le_trans (by norm_num) hS.1) hC hT hne hBB
    ⟨i, z, hInv, by rw [hz3 z hz1 hz2]; exact mul_ne_zero u.ne_zero hom⟩
  have : MeasureValuedCocycles.Pf Φ := {}
  obtain ⟨χ, k1, k2⟩ := H Φ pr hPΦ ⟨_, _, hF⟩ hc hs lam h1 h2
  rw [hT.2.2.1, Subgroup.comap_top] at k1
  exact h3 ((k2 _ hxR).symm.trans (as_ishom_rel p x χ k1))
variable {A : Type} [AddCommGroup A] [Module ℤ_[p] A] [TopologicalSpace A] [IsTopologicalAddGroup A] (sc : ∀ a : A, Continuous fun r : ℤ_[p] => r • a)
include sc
theorem exists_induced_cocycle {V : Subgroup G} [V.Normal] (o : IsOpen (V : Set G)) (α : G →* Module.End ℤ_[p] A) (tr : ∀ v ∈ V, α v = 1) {l : G → ℤ_[p]} (c : Continuous l) (h : ∀ y ∈ V, ∀ z ∈ V, l (y * z) = l y + l z) (a : A) :
    ∃ φ : G → A, Continuous φ ∧ (∀ y z, φ (y * z) = φ y + α y (φ z)) ∧ ∀ n ∈ V, φ n = ∑ᶠ x : G ⧸ V, l (x.out⁻¹ * n * x.out) • α x.out a := by
  have := V.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (G ⧸ V)
  have := QuotientGroup.discreteTopology o
  have m : ∀ (y : G) (x : G ⧸ V), (y * x : G ⧸ V).out⁻¹ * y * x.out ∈ V := fun y x => by
    rw [mul_assoc, ← QuotientGroup.eq]; simp
  have e : ∀ (y : G) (x : G ⧸ V), α (y * x : G ⧸ V).out a = α y (α x.out a) := fun y x => by
    rw [← mul_one (α _), ← tr _ (m y x), ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]
  refine ⟨fun y => ∑ x : G ⧸ V, l ((y * x : G ⧸ V).out⁻¹ * y * x.out) • α (y * x : G ⧸ V).out a, continuous_finsetSum _ fun x _ => ?_, fun y z => ?_, fun n w => ?_⟩
  · exact (continuous_prod_of_discrete_left.2 fun q => (sc (α (q * x).out a)).comp (c.comp (show Continuous fun y : G => (q * x).out⁻¹ * y * x.out by fun_prop)) :
      Continuous fun z : (G ⧸ V) × G => l ((z.1 * x).out⁻¹ * z.2 * x.out) • α (z.1 * x).out a).comp (QuotientGroup.continuous_mk.prodMk continuous_id)
  · beta_reduce
    rw [← Equiv.sum_comp (Equiv.mulLeft (z : G ⧸ V)) fun x => l ((y * x : G ⧸ V).out⁻¹ * y * x.out) • α (y * x : G ⧸ V).out a, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← e y, ← add_smul, ← h _ (m y _) _ (m z x), QuotientGroup.mk_mul, mul_assoc (y : G ⧸ V)]
    congr 2
    group
  · rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun x _ => by rw [(QuotientGroup.eq_one_iff n).2 w, one_mul]
omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] in
theorem exists_continuous_linear_factor [T2Space A] {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [ContinuousSMul ℤ_[p] M] [T2Space M] {N : Subgroup G} (cl : IsClosed (N : Set G)) {π : G → M} (h : SurfaceGroupFreeCover.IsContinuousHomOn N π)
    (s : ∀ m, ∃ z ∈ N, π z = m) {β : G → A} (b : SurfaceGroupFreeCover.IsContinuousHomOn N β) (k : ∀ z ∈ N, π z = 0 → β z = 0) : ∃ f : M →ₗ[ℤ_[p]] A, Continuous f ∧ ∀ z ∈ N, f (π z) = β z := by
  choose r r1 r2 using s
  have e : ∀ z ∈ N, β (r (π z)) = β z := fun z m => by
    have w := mul_mem (r1 (π z)) (inv_mem m)
    have a := h.2 _ w _ m
    have c := b.2 _ w _ m
    rw [inv_mul_cancel_right] at a c
    rw [c, k _ w (by simpa [r2] using a), zero_add]
  have : CompactSpace N := isCompact_iff_compactSpace.1 cl.isCompact
  have q : Continuous fun z : N => π z := h.1.domRestrict
  have c : Continuous fun m => β (r m) := (q.isClosedMap.isQuotientMap q fun m => ⟨⟨_, r1 m⟩, r2 m⟩).continuous_iff.2 (b.1.domRestrict.congr fun z => (e z z.2).symm)
  let f : M →+ A := .mk' (fun m => β (r m)) fun m m' => by rw [← b.2 _ (r1 m) _ (r1 m'), ← e _ (mul_mem (r1 m) (r1 m')), h.2 _ (r1 m) _ (r1 m'), r2, r2]
  exact ⟨⟨f, fun t m => PadicInt.denseRange_natCast.induction_on (p := fun t => f (t • m) = t • f m) t (isClosed_eq (c.comp (by fun_prop)) (sc _)) fun n => by simp [Nat.cast_smul_eq_nsmul]⟩, c, e⟩
end ProPGrothendieck.SO.A.B

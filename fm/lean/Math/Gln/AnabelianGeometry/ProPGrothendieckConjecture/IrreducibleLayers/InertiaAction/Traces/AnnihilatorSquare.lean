import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.IR.J2
open Topology Module Submodule
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem th_alg {K A : Type} [Field K] [Ring A] [Algebra K A] (I : Submodule K A) [Module.Finite K (A ⧸ I)] {Y : Set A} (y : Y.Finite) : ∃ M : Submodule K A, M.FG ∧ ∀ w ∈ Submonoid.closure Y, w ∈ M ⊔ I * I := by
  obtain ⟨E, c⟩ := I.exists_isCompl
  have e : E.FG := Module.Finite.iff_fg.1 (Module.Finite.equiv (I.quotientEquivOfIsCompl E c))
  let N := (span K Y * E ⊔ E) ⊔ span K {1}
  have n : N.FG := (((fg_span y).mul e).sup e).sup (fg_span_singleton _)
  have := Module.Finite.iff_fg.2 n
  have r : (N ⊓ I).FG := Module.Finite.iff_fg.1 inferInstance
  have k : N ≤ E ⊔ ⊤ * (N ⊓ I) := fun x m => by
    obtain ⟨i, a, z, b, rfl⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := x)))
    exact add_mem (mem_sup_right (one_mul i ▸ mul_mem_mul mem_top ⟨by simpa using sub_mem m (mem_sup_left (mem_sup_right b)), a⟩)) (mem_sup_left b)
  refine ⟨E ⊔ E * (N ⊓ I), e.sup (e.mul r), fun w m => (?_ : E ⊔ ⊤ * (N ⊓ I) ≤ _) ?_⟩
  · rw [← c.sup_eq_top, Submodule.sup_mul]
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le ((mul_le_mul' le_rfl inf_le_right).trans le_sup_right) (le_sup_right.trans le_sup_left))
  induction m using Submonoid.closure_induction_left with
  | one => exact k (mem_sup_right (mem_span_singleton_self _))
  | mul_left x a w _ b =>
    obtain ⟨z, b', i, o, rfl⟩ := mem_sup.1 b
    rw [mul_add]
    refine add_mem (k (mem_sup_left (mem_sup_left (mul_mem_mul (Submodule.subset_span a) b')))) (mem_sup_right ?_)
    have := mul_mem_mul (mem_top (R := K) (x := x)) o
    rw [← mul_assoc] at this
    exact (mul_le_mul' le_top le_rfl : ⊤ * ⊤ * (N ⊓ I) ≤ ⊤ * (N ⊓ I)) this
section
variable {K F V V' : Type} [Field K] [Group F] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] (O : Subgroup F) (S : Submodule K (F → K))
def thK (f : F → V) : Prop := ∀ a b : O →₀ K, (∀ h ∈ S, (a.sum fun x r => r * h x) = 0 ∧ (b.sum fun x r => r * h x) = 0) → (a.sum fun x r => b.sum fun y s => (r * s) • f (x * y)) = 0
variable {O S}
theorem th_map {f : F → V} (h : thK O S f) (l : V →ₗ[K] V') {f' : F → V'} (e : ∀ y ∈ O, f' y = l (f y)) : thK O S f' := fun a b o => by
  have := congrArg l (h a b o)
  simp only [map_finsuppSum, map_smul, map_zero] at this
  simpa only [fun x y : O => e _ (mul_mem x.2 y.2)] using this
theorem th_mv {f : F → V} (h : thK O S f) (α β γ : F → F) (a : ∀ x ∈ O, α x ∈ O ∧ β x ∈ O) (s : ∀ h ∈ S, h ∘ α ∈ S ∧ h ∘ β ∈ S) (e : ∀ x y, γ (x * y) = α x * β y) : thK O S (f ∘ γ) := fun c d o => by
  have := h (c.mapDomain fun x : O => ⟨α x, (a x x.2).1⟩) (d.mapDomain fun x : O => ⟨β x, (a x x.2).2⟩) fun h m => by
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    exact ⟨(o _ (s h m).1).1, (o _ (s h m).2).2⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul, add_smul])] at this
  refine .trans (Finsupp.sum_congr fun x _ => ?_) this
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add, add_smul])]
  simp only [Function.comp_apply, e]
variable (O S)
theorem th_core [FiniteDimensional K S] {Y : Set O} (y : Y.Finite) : ∃ Z : Set O, Z.Finite ∧ ∀ (V : Type) [AddCommGroup V] [Module K V] (f : F → V), thK O S f → ∀ w ∈ Subgroup.closure Y, f w ∈ span K ((fun z : O => f z) '' Z) := by
  let L (V : Type) [AddCommGroup V] [Module K V] (f : O → V) : MonoidAlgebra K O →ₗ[K] V := Finsupp.linearCombination K f ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have l1 : ∀ (V : Type) [AddCommGroup V] [Module K V] (f : O → V) a, L V f a = a.coeff.sum fun x r => r • f x := fun _ _ _ _ _ => rfl
  have l2 : ∀ (V : Type) [AddCommGroup V] [Module K V] (f : O → V) x r, L V f (.single x r) = r • f x := fun _ _ _ _ _ _ => by rw [l1]; simp
  let φ := L (Dual K S) fun x => LinearMap.proj x.1 ∘ₗ S.subtype
  have := Module.Finite.equiv φ.quotKerEquivRange.symm
  obtain ⟨M, m, h⟩ := th_alg φ.ker ((y.union y.inv).image (MonoidAlgebra.of K O))
  obtain ⟨T, t, rfl⟩ := fg_def.1 m
  refine ⟨⋃ a ∈ T, a.coeff.support, t.biUnion fun _ _ => Finset.finite_toSet _, fun V _ _ f k w o => ?_⟩
  have := h (MonoidAlgebra.of K O w) (by rw [← MonoidHom.map_mclosure, ← Subgroup.closure_toSubmonoid]; exact ⟨w, o, rfl⟩)
  have q : ∀ a ∈ φ.ker, ∀ h ∈ S, (a.coeff.sum fun x r => r * h x) = 0 := fun a m h s => by
    simpa [φ, l1, Finsupp.sum] using LinearMap.congr_fun (LinearMap.mem_ker.1 m) ⟨h, s⟩
  have := (sup_le (span_le.2 fun a m => ?_) (mul_le.2 fun a m b n => ?_) : _ ≤ (span K ((fun z : O => f z) '' ⋃ a ∈ T, a.coeff.support)).comap (L V fun z => f z)) this
  · simpa [l2] using this
  · rw [SetLike.mem_coe, mem_comap, l1]
    exact sum_mem fun x s => smul_mem _ _ (Submodule.subset_span ⟨x, Set.mem_biUnion m s, rfl⟩)
  rw [mem_comap, MonoidAlgebra.mul_def]
  simp only [map_finsuppSum, l2]
  exact (k _ _ fun h s => ⟨q a m h s, q b n h s⟩).symm ▸ zero_mem _
end
theorem th_of : OpenSubgroupIsSurfaceGroup₂ → AdmissibleSpaceThickening := by
  intro sf p _ g n X O p2 S ⟨fd, s1, s2⟩
  obtain ⟨_, _, ⟨T⟩, -⟩ := sf p g n X O p2
  have : Pf O := (have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact; {} : Pf O.toSubgroup)
  obtain ⟨Z, z, hZ⟩ := th_core O.toSubgroup S (((Set.finite_range T.a).union (Set.finite_range T.b)).union (Set.finite_range fun i => T.c i (.ofAdd 1)))
  replace hZ : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (f : X.F → V), thK O.toSubgroup S f → ContinuousOn f O → ∀ w : O, f w ∈ span ℚ_[p] ((fun z : O => f z) '' Z) := fun V _ _ f k c w =>
    have := FiniteDimensional.span_of_finite ℚ_[p] (z.image fun z : O => f z)
    ((Submodule.closed_of_finiteDimensional _).preimage c.domRestrict).closure_subset_iff.2 (hZ V f k) (T.dense w)
  let S' : Submodule ℚ_[p] (X.F → ℚ_[p]) := ⟨⟨⟨{f | Continuous f ∧ (∀ y ∉ O, f y = 0) ∧ thK O.toSubgroup S f}, fun {f f'} a b => ⟨a.1.add b.1, fun y m => by simp [a.2.1 y m, b.2.1 y m], fun c d o => by
    simp only [Pi.add_apply, smul_add, Finsupp.sum_add, a.2.2 c d o, b.2.2 c d o, add_zero]⟩⟩, continuous_const, fun _ _ => rfl, fun _ _ _ => by simp⟩,
    fun c f a => ⟨a.1.const_smul c, fun y m => by simp [a.2.1 y m], th_map a.2.2 (c • LinearMap.id) fun _ _ => rfl⟩⟩
  refine ⟨S', ⟨?_, fun f m => ⟨m.1, m.2.1, fun x o => ⟨⟨m.1.comp (continuous_const_mul x), fun y u => m.2.1 _ (mt (mul_mem_cancel_left o).1 u),
      th_mv m.2.2 (x * ·) id (x * ·) (fun y u => ⟨mul_mem o u, u⟩) (fun h u => ⟨((s1 h u).2.2 x o).1, u⟩) fun _ _ => (mul_assoc ..).symm⟩, m.1.comp (continuous_mul_const x), fun y u => m.2.1 _ (mt (mul_mem_cancel_right o).1 u),
      th_mv m.2.2 id (· * x) (· * x) (fun y u => ⟨u, mul_mem u o⟩) (fun h u => ⟨u, ((s1 h u).2.2 x o).2⟩) fun _ _ => mul_assoc ..⟩⟩, ?_⟩, fun f => Iff.rfl, fun f c k l => ?_⟩
  · have := z.to_subtype
    refine .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (fun x : Z => x.1.1) ∘ₗ S'.subtype) ((injective_iff_map_eq_zero _).2 fun f o => Subtype.ext (funext fun y => by_cases (fun m => ?_) (f.2.2.1 y)))
    have u := hZ ℚ_[p] f.1 f.2.2.2 f.2.1.continuousOn ⟨y, m⟩
    rwa [span_eq_bot.2 (by rintro _ ⟨x, u, rfl⟩; exact congrFun o ⟨x, u⟩), mem_bot] at u
  · have := (isCompact_univ (X := X.F)).eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e y => y⁻¹ * KernelConj X.M e y ∈ O) fun y _ =>
      (O.isOpen.preimage (continuous_snd.inv.mul (CuspidalExtension.continuous_kernelConj_apply X.M continuous_fst continuous_snd))).mem_nhds (by simp)
    filter_upwards [this, s2] with e a b f m
    have i : ∀ y, KernelConj X.M e y ∈ O ↔ y ∈ O := fun y => ⟨fun u => inv_mem_iff.1 ((mul_mem_cancel_right u).1 (a y trivial)), fun u => (mul_mem_cancel_left (inv_mem u)).1 (a y trivial)⟩
    exact ⟨m.1.comp (CuspidalExtension.continuous_kernelConj_apply X.M continuous_const continuous_id), fun y u => m.2.1 _ (mt (i y).1 u),
      th_mv m.2.2 _ _ _ (fun y u => ⟨(i y).2 u, (i y).2 u⟩) (fun h u => ⟨b h u, b h u⟩) (map_mul (KernelConj X.M e))⟩
  have v := hZ _ f k c
  have := FiniteDimensional.span_of_finite ℚ_[p] (z.image fun z : O => f z)
  generalize span ℚ_[p] ((fun z : O => f z) '' Z) = M at v this
  let b := finBasis ℚ_[p] M
  choose μ hμ using fun i => (b.coord i).exists_extend
  replace hμ : ∀ i (y : O), μ i (f y) = b.coord i ⟨_, v y⟩ := fun i y => LinearMap.congr_fun (hμ i) ⟨_, v y⟩
  have e : (O : Set X.F).indicator (l ∘ f) = ∑ i, l (b i) • (algebraMap ℚ_[p] ℂ_[p] ∘ (O : Set X.F).indicator (μ i ∘ f)) := funext fun y => by
    by_cases m : y ∈ (O : Set X.F)
    · have := congrArg (fun x : M => l x) (b.sum_repr ⟨_, v ⟨y, m⟩⟩)
      simp only [Set.indicator_of_mem m, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hμ _ ⟨y, m⟩, ← this, coe_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [coe_smul, ← algebraMap_smul ℂ_[p], map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
    · simp [Set.indicator_of_notMem m]
  rw [e]
  refine sum_mem fun i _ => smul_mem _ _ (Submodule.subset_span ⟨_, ⟨continuous_indicator (by simp [O.isClopen.frontier_eq]) ?_, fun y m => Set.indicator_of_notMem m _, th_map k (μ i) fun y m => Set.indicator_of_mem m _⟩, rfl⟩)
  rw [O.isClosed.closure_eq, continuousOn_iff_continuous_domRestrict]
  exact ((b.coord i).continuous_of_finiteDimensional.comp (c.domRestrict.subtype_mk v)).congr fun y => (hμ i y).symm
end ProPGrothendieck.IR.J2

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.StabiliserMonoid
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ : Pt p V} {σ : MulAut V} {S' S : Submodule ℂ_[p] (V → ℂ_[p])}
variable (N ψ) in
def stabiliserAutSubgroup : Subgroup (MulAut V) where
  carrier := {σ | Continuous σ ∧ Continuous σ.symm ∧ (∀ y, ψ (σ y) = ψ y) ∧ ∀ k, σ ∘ k ∘ σ.symm ∈ N ↔ k ∈ N}
  mul_mem' a b := ⟨a.1.comp b.1, b.2.1.comp a.2.1, fun y => (a.2.2.1 _).trans (b.2.2.1 y), fun k => (a.2.2.2 _).trans (b.2.2.2 k)⟩
  one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl, fun _ => .rfl⟩
  inv_mem' {σ} a := ⟨a.2.1, a.1, fun y => by simpa using (a.2.2.1 (σ⁻¹ y)).symm, fun k => (a.2.2.2 _).symm.trans (iff_of_eq (congrArg (· ∈ N) (funext fun y => by simp)))⟩
variable (g : σ ∈ stabiliserAutSubgroup N ψ)
include g
theorem stable_comap_funLeft_symm (s : IsStableCocycleSubmodule N ψ S) : IsStableCocycleSubmodule N ψ (S.comap (LinearMap.funLeft _ _ σ.symm)) := by
  refine ⟨span_le.2 (Set.singleton_subset_iff.2 (s.1 (subset_span (funext fun y => congrArg (· - 1) ((inv_mem g).2.2.1 y))))), fun c m => ?_, fun k m c o => ?_⟩
  · have := mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)
    exact mem_Zc_iff_continuous_cocycle.2 ⟨(this.1.comp g.1).congr fun y => congrArg c (σ.symm_apply_apply y), fun y z => by simpa [LinearMap.funLeft_apply, g.2.2.1] using this.2 (σ y) (σ z)⟩
  · refine Submodule.mem_comap.2 ?_
    convert s.2.2 _ ((g.2.2.2 k).2 m) _ o using 1
    exact funext fun y => by simp [LinearMap.funLeft_apply]
theorem cn_comap_aut (s : IsSimpleStep₃ N ψ S' S) : IsSimpleStep₃ N ψ (S'.comap (LinearMap.funLeft _ _ σ.symm)) (S.comap (LinearMap.funLeft _ _ σ.symm)) := by
  let E := orderIsoMapComap (LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] σ.symm.toEquiv)
  refine ⟨stable_comap_funLeft_symm g s.1, stable_comap_funLeft_symm g s.2.1, E.symm.strictMono s.2.2.1, fun T t a b => E.eq_symm_apply.2 (s.2.2.2 _ ?_ (E.symm_apply_lt.1 a) (E.le_symm_apply.1 b))⟩
  convert stable_comap_funLeft_symm (inv_mem g) t using 1
  exact map_equiv_eq_comap_symm _ _
theorem mem_an_comap_aut_iff (b) : b ∈ an N (S'.comap (LinearMap.funLeft _ _ σ.symm)) (S.comap (LinearMap.funLeft _ _ σ.symm)) ↔ Finsupp.equivMapDomain σ.toEquiv.conj b ∈ an N S' S := by
  refine and_congr ⟨fun o => σ.toEquiv.conj.surjective.forall.2 fun k m => (g.2.2.2 k).2 (o (by simpa [-Equiv.conj_symm] using m)), fun o k m => (g.2.2.2 k).1 (o (a := σ.toEquiv.conj k) (by simpa [-Equiv.conj_symm] using m))⟩
    ((LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] σ.symm.toEquiv).surjective.forall.trans (forall_congr' fun c => imp_congr_right fun _ => ?_)).symm
  rw [Submodule.mem_comap, Finsupp.sum_equivMapDomain, map_finsuppSum]
  exact iff_of_eq (congrArg (· ∈ S') (Finsupp.sum_congr fun k _ => funext fun y => by simp [LinearMap.funLeft_apply]))
theorem exists_pow_vanishesOnStepBlock_conj [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (h : isCharacterStabiliserMonoid N ψ) (s : IsSimpleStep₃ N ψ S' S) : ∃ r ≠ 0, ∀ T, vanishesOnStepBlock N ψ S' S T → vanishesOnStepBlock N ψ S' S fun k => T (⇑(σ ^ r) ∘ k ∘ (σ ^ r).symm) := by
  obtain ⟨i, -, j, -, l, e⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo (f := fun n : ℕ => stepAnnihilator (pullbackAlgebra h) (S'.comap (LinearMap.funLeft _ _ (σ ^ n).symm)) (S.comap (LinearMap.funLeft _ _ (σ ^ n).symm)))
    (fun n _ => by exact ⟨_, _, (isSimpleStep_iff_pullbackAlgebra h).1 (cn_comap_aut (pow_mem g n) s), rfl⟩) (finite_stepAnnihilators (bc_zc_stable_pullbackAlgebra h).1 (bc_zc_stable_pullbackAlgebra h).2.1 (bc_zc_stable_pullbackAlgebra h).2.2)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' l.le
  have g' := pow_mem g r
  have k : ∀ b, Finsupp.equivMapDomain (σ ^ r).toEquiv.conj b ∈ an N S' S ↔ b ∈ an N S' S := (Finsupp.equivCongrLeft (σ ^ i).toEquiv.conj).surjective.forall.2 fun b => by
    refine .trans ?_ (mem_an_comap_aut_iff (pow_mem g i) b)
    rw [an_eq_stepAnnihilator h (S := comap _ _), e, ← an_eq_stepAnnihilator h, mem_an_comap_aut_iff (pow_mem g _), pow_add, Finsupp.equivCongrLeft_apply, ← Finsupp.equivMapDomain_trans]
    rfl
  refine ⟨r, by omega, fun T w b b' m o => ?_⟩
  have := w (Finsupp.equivMapDomain (σ ^ r).toEquiv.conj b) (Finsupp.equivMapDomain (σ ^ r).toEquiv.conj b')
    ((σ ^ r).toEquiv.conj.surjective.forall.2 fun k n => (g'.2.2.2 k).2 (m (by simpa [-Equiv.conj_symm] using n))) fun T' T t n => by
      rw [← mem_an_comap_aut_iff g', ← mem_an_comap_aut_iff g']
      exact o _ _ (cn_comap_aut g' t) fun q => n (Set.ext ((Finsupp.equivCongrLeft (σ ^ r).toEquiv.conj).surjective.forall.2 fun b => (mem_an_comap_aut_iff g' b).symm.trans (q ▸ (k b).symm)))
  simp only [Finsupp.sum_equivMapDomain, ← Equiv.conj_comp] at this
  exact this
end
section
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem log_mem_of_pow_preserves {κ : MulAut Q} {W K : Submodule ℂ_[p] (Q → ℂ_[p])} [FiniteDimensional ℂ_[p] W] (c : ∀ φ ∈ W, Continuous φ) (s : ∀ n : ℕ, ∀ φ ∈ W, φ ∘ ⇑(κ ^ n) ∈ W) {m L} (mW : m ∈ W) (LW : L ∈ W)
    (t : ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (m ((κ ^ p ^ n) y) - m y)) atTop (𝓝 (L y))) (l : ∀ (i : ℕ) y, Tendsto (fun n : ℕ => ((κ ^ i) ^ p ^ n) y) atTop (𝓝 y))
    {r : ℕ} (r0 : r ≠ 0) (k : ∀ φ ∈ K, φ ∘ ⇑(κ ^ r) ∈ K) (mK : m ∈ K) : L ∈ K := by
  let b := finBasis ℂ_[p] W
  have ev : Continuous fun z : W × Q => z.1.1 z.2 := (continuous_finsetSum Finset.univ fun i _ => ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).mul ((c _ (b i).2).comp continuous_snd)).congr fun z => by
    conv_rhs => rw [← b.sum_repr z.1]
    simp [-Basis.sum_repr]
  have d : ∀ n j : ℕ, ((p : ℂ_[p]) ^ n)⁻¹ • (m ∘ ⇑(κ ^ j) - m) ∈ W := fun n j => smul_mem _ _ (sub_mem (s j m mW) mW)
  have t' : Tendsto (fun n : ℕ => (⟨_, d n (p ^ n)⟩ : W)) atTop (𝓝 ⟨L, LW⟩) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 t)
  have k' : ∀ j : ℕ, m ∘ ⇑(κ ^ (r * j)) ∈ K := fun j => by
    induction j with
    | zero => exact mK
    | succ j i => rw [mul_add, mul_one, pow_add]; exact k _ i
  have := (K ⊓ W).closed_of_finiteDimensional.mem_of_tendsto (b := atTop) (x := (r : ℂ_[p]) • L) (tendsto_pi_nhds.2 fun y => by
    have := tendsto_finsetSum (Finset.range r) fun i _ => (ev.tendsto _).comp (t'.prodMk_nhds (l i y))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    refine this.congr fun n => ?_
    have := Finset.sum_range_sub (fun i => ((p : ℂ_[p]) ^ n)⁻¹ * m ((κ ^ (i * p ^ n)) y)) r
    rw [zero_mul, ← mul_sub] at this
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [add_comm, add_mul, one_mul, pow_add, pow_mul, ← mul_sub]
    rfl) (.of_forall fun n => ⟨smul_mem _ _ (sub_mem (k' (p ^ n)) mK), d n _⟩)
  exact (smul_mem_iff _ (Nat.cast_ne_zero.2 r0)).1 this.1
variable (p) in
def ktH (O : Subgroup Q) : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {m | IsZeroExtendedHom O m}
  add_mem' a b := ⟨a.1.add b.1, fun y n => by simp [a.2.1 y n, b.2.1 y n], fun x u y v => by simp only [Pi.add_apply, a.2.2 x u y v, b.2.2 x u y v]; ring⟩
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun y n => by simp [a.2.1 y n], fun x u y v => by simp [a.2.2 x u y v, mul_add]⟩
omit [Group Q] [TopologicalSpace Q] in
theorem bracket_mem_of_preserves {K H : Submodule ℂ_[p] (Q → ℂ_[p])} (le : K ≤ H) (c : ∀ l ∈ H, ∀ m ∈ H, ∃ a b : ℂ_[p], a • l + b • m ∈ K ∧ ¬ (a = 0 ∧ b = 0)) {I : Type} (L : I → (Q → ℂ_[p]) → Q → ℂ_[p])
    (h : ∀ i, ∀ u ∈ H, L i u ∈ H ∧ (u ∈ K → L i u ∈ K) ∧ ∀ m ∈ H, ∀ t : ℂ_[p], L i (u + t • m) = L i u + t • L i m) (i j) {m} (o : m ∈ H) : br (L i) (L j) m ∈ K := by
  by_cases n : m ∈ K
  · exact sub_mem ((h i _ (h j m o).1).2.1 ((h j m o).2.1 n)) ((h j _ (h i m o).1).2.1 ((h i m o).2.1 n))
  have : ∀ i, ∃ u ∈ K, ∃ t : ℂ_[p], L i m = u + t • m := fun i => by
    obtain ⟨a, b, e, f⟩ := c _ (h i m o).1 m o
    have : a ≠ 0 := by rintro rfl; exact n ((smul_mem_iff _ fun z => f ⟨rfl, z⟩).1 (by simpa using e))
    exact ⟨_, smul_mem _ a⁻¹ e, -(a⁻¹ * b), by simp [this, smul_smul]⟩
  choose u v t e using this
  have : ∀ i j, L i (L j m) - (t j * t i) • m ∈ K := fun i j => by
    rw [e j, (h i _ (le (v j))).2.2 m o, e i, smul_add, smul_smul, ← add_assoc, add_sub_cancel_right]
    exact add_mem ((h i _ (le (v j))).2.1 (v j)) (smul_mem _ _ (v i))
  simpa [br, mul_comm] using sub_mem (this i j) (this j i)
theorem exists_pow_trivial_mod_characteristic₂ [IsTopologicalGroup Q] [CompactSpace Q] {κ : MulAut Q} (c : ∀ n : ℕ, Continuous (κ ^ n :)) (g : leG p κ) {M : Subgroup Q} (m : IsOpenCharacteristicSubgroup M) : ∃ r ≠ 0, ∀ y, (κ ^ r) y * y⁻¹ ∈ M := by
  have := M.quotient_finite_of_isOpen m.1
  obtain ⟨n, e⟩ := (eventually_all.2 fun q : Q ⧸ M => le_nr g m q.out).exists
  refine ⟨p ^ n, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun y => ?_⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul M y
  have := mul_mem (e y) (m.2 (MulAut.conj y) (IsTopologicalGroup.continuous_conj y) _ (mul_mem w.2 (inv_mem (m.2 _ (c (p ^ n)) _ w.2))))
  simpa [hw, mul_assoc] using this
end
end ProPGrothendieck.VirtuallySolubleAction

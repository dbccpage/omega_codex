import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_eval_ne_zero_of_countable_polynomials (f : ℕ → Finset (Polynomial ℤ_[p])) (h : ∀ n, ∀ g ∈ f n, g ≠ 0) : ∃ t, ∀ n, ∀ g ∈ f n, g.eval t ≠ 0 := by
  have : (𝓝[≠] (0 : ℤ_[p])).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.mem_nonunits.1 PadicInt.p_nonunit))
    (.of_forall fun k => pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)))
  have := Module.punctured_nhds_neBot ℤ_[p] ℤ_[p]
  obtain ⟨t, m⟩ := (dense_iInter_of_isOpen (f := fun n => Set.univ \ (((f n).biUnion fun g => g.roots.toFinset : Finset ℤ_[p]) : Set ℤ_[p]))
    (fun n => isOpen_univ.sdiff (Finset.finite_toSet _).isClosed) fun n => dense_univ.sdiff_finset _).nonempty
  exact ⟨t, fun n g a o => (Set.mem_iInter.1 m n).2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, a, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h n g a)).2 o)⟩))⟩
variable {V : Type} [Group V] [TopologicalSpace V] [CompactSpace V] {l : V →* Multiplicative ℤ_[p]}
theorem op_im (c : Continuous l) (D : Subgroup V) (d : IsClosed (D : Set V)) {y} (m : y ∈ D) (t : ℤ_[p]) : ofAdd (t * (l y).toAdd) ∈ D.map l :=
  PadicInt.denseRange_natCast.induction_on (p := fun t => ofAdd (t * (l y).toAdd) ∈ D.map l) t
    ((d.isCompact.image c).isClosed.preimage (continuous_ofAdd.comp (continuous_mul_const _))) fun n => by
      rw [← nsmul_eq_mul, ofAdd_nsmul]; exact pow_mem (Subgroup.mem_map_of_mem l m) n
theorem op_mem (c : Continuous l) (D : Subgroup V) (d : IsClosed (D : Set V)) (k : l.ker ≤ D) {y z} (m : y ∈ D) (t : ℤ_[p]) (e : (l z).toAdd = t * (l y).toAdd) : z ∈ D := by
  rw [← Subgroup.comap_map_eq_self k]
  have := op_im c D d m t
  rwa [← e] at this
theorem op_fin (c : Continuous l) {x y} (h : l x = ofAdd 1) (n : (l y).toAdd ≠ 0) : {ψ : Pt p V | Continuous ψ ∧ l.ker ≤ ψ.ker ∧ ψ y = 1}.Finite := by
  refine Set.Finite.of_injOn (f := fun ψ => ψ x) (fun ψ m => ?_) (fun ψ m ψ' m' e => MonoidHom.ext fun z => ?_) (Polynomial.nthRoots (p ^ (l y).toAdd.valuation) (1 : ℂ_[p])).toFinset.finite_toSet
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (pow_pos hp.out.pos _), ← map_pow]
    refine op_mem c ψ.ker (isClosed_eq m.1 continuous_const) m.2.1 m.2.2 (PadicInt.unitCoeff n)⁻¹.1 ?_
    rw [Units.eq_inv_mul_iff_mul_eq]
    simpa [h] using (PadicInt.unitCoeff_spec n).symm
  · exact op_mem c (ψ.eqLocus ψ') (isClosed_eq m.1 m'.1) (fun w o => (m.2.1 o).trans (m'.2.1 o).symm) e (l z).toAdd (by simp [h])
omit hp
theorem op_holds : LineForCountablyManyWalls := by
  rintro p _ V _ _ _ ⟨a1, a2, a3, n, x, χ, a4⟩ R hR ⟨y, hy⟩
  have u : IsUniversalCharacterBasis x χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨ψ, -, cψ, hψ⟩ := exists_point_of_holdsOffThinSubset hy
  rcases n with _ | n
  · exact absurd (mem_closed_subgroup_of_generators_mem₄ u ψ.ker (isClosed_eq cψ continuous_const) (fun i => i.elim0) y) hψ
  have c0 : ∀ y, constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₄ u (constantCoeff.toMonoidHom.comp χ).ker (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp a4.1) continuous_const)
    fun i => show constantCoeff (χ (x i)) = 1 by simp [a4.2.1]
  obtain ⟨c, hc⟩ : ∃ c : V → Fin (n + 1) → ℤ_[p], ∀ y i, c y i = coeff (Finsupp.single i 1) (χ y) := ⟨_, fun _ _ => rfl⟩
  have c1 : ∀ y z, c (y * z) = c y + c z := fun y z => funext fun i => by
    simp [hc, coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, c0, add_comm]
  have c2 : ∀ k i, c (x k) i = if k = i then 1 else 0 := fun k i => by
    simp [hc, a4.2.1, coeff_one, coeff_X, Finsupp.single_left_inj, eq_comm]
  have c3 : ∀ i, Continuous (c · i) := fun i => by simp only [hc]; exact (WithPiTopology.continuous_coeff _ _).comp a4.1
  obtain ⟨L, L0⟩ : ∃ L : (Fin (n + 1) → ℤ_[p]) → V →* Multiplicative ℤ_[p], ∀ a y, L a y = ofAdd (∑ i, c y i * a i) :=
    ⟨fun a => .mk' _ fun y z => by simp [c1, add_mul, Finset.sum_add_distrib], fun _ _ => rfl⟩
  have L1 : ∀ a, Continuous (L a) := fun a => (continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (c3 i).mul continuous_const)).congr fun y => (L0 a y).symm
  have L2 : ∀ a k, L a (x k) = ofAdd (a k) := fun a k => by simp [L0, c2]
  choose S s1 s2 using hR
  let P (y : V) : Polynomial ℤ_[p] := ∑ i : Fin (n + 1), Polynomial.monomial i (c y i)
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_countable_polynomials (fun m => (S m).image P) fun m => Finset.forall_mem_image.2 fun y o z => s1 m y o fun l cl => by
    have : ∀ i, c y i = 0 := fun i => by
      simpa [P, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · i) z
    rw [show l y = L (fun i => (l (x i)).toAdd) y from mem_closed_subgroup_of_generators_mem₄ u (l.eqLocus _) (isClosed_eq cl (L1 _)) (fun i => (L2 (fun i => (l (x i)).toAdd) i).symm) y, L0]
    simp [this]
  have h : L (fun i => t ^ i.1) (x 0) = ofAdd 1 := by simp [L2]
  refine ⟨L fun i => t ^ i.1, L1 _, fun s => ?_, fun m => (Set.Finite.biUnion (S m).finite_toSet fun y o => op_fin (y := y) (L1 _) h ?_).subset ?_⟩
  · obtain ⟨w, -, e⟩ := op_im (L1 _) ⊤ isClosed_univ (Subgroup.mem_top (x 0)) s.toAdd
    exact ⟨w, by rw [e, h]; simp⟩
  · simpa [L0, P, Polynomial.eval_finsetSum] using ht m _ (Finset.mem_image_of_mem P o)
  · rintro ψ ⟨b1, b2, b3⟩
    by_contra o
    exact b3 (s2 m ψ b1 (fun b k => b2 (k _ (L1 _))) fun y k e => o (Set.mem_biUnion k ⟨IsLocallyConstant.continuous b1, b2, e⟩))
theorem op_of : BoundedRingNoetherianFactorial → LineForCountablyManyWalls := fun _ => op_holds
end ProPGrothendieck.VirtuallySolubleAction

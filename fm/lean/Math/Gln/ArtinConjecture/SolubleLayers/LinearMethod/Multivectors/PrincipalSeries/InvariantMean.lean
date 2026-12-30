import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.Volume
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {M M' X : Type} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup M'] [Module ℂ_[p] M']

section
variable {H H' R : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {f : H → M}
  [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
  [CommRing R] [Algebra ℂ_[p] R] [Module R M] [Module R M'] [IsScalarTower ℂ_[p] R M] [IsScalarTower ℂ_[p] R M']

theorem lin_avg (h : IsLocallyConstant f) (l : M →ₗ[R] M') : l (avg p f) = avg p fun g => l (f g) :=
  (Periodic.of_locConst h).map_avg (l.restrictScalars ℂ_[p])

theorem mul_avg {f : H → R} (h : IsLocallyConstant f) (a : R) : a * avg p f = avg p fun g => a * f g := lin_avg h (.mulLeft R a)

theorem avg_shift {f' : H → M} (h : IsLocallyConstant f) (a b : H) (e : ∀ g, f' g = f (a * g * b)) : avg p f' = avg p f :=
  funext e ▸ (Periodic.of_locConst h).avg_mul a b

theorem sum_avg {I : Type} [Fintype I] {f : I → H → M} (h : ∀ i, IsLocallyConstant (f i)) : (avg p fun g => ∑ i, f i g) = ∑ i, avg p (f i) := by
  have l : IsLocallyConstant fun g i => f i g := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (eventually_all.2 fun i => (h i).eventually_eq g).mono fun _ => funext
  have := lin_avg (p := p) (R := ℂ_[p]) l (∑ i, .proj i)
  simp only [LinearMap.sum_apply] at this
  exact this.symm.trans (Finset.sum_congr rfl fun i _ => lin_avg l _)

theorem fubini {f : H → H' → M} (h : IsLocallyConstant f.uncurry) : (avg p fun a => avg p (f a)) = avg p fun b => avg p (f · b) := by
  have P := Periodic.of_locConst h
  let U := (periods f.uncurry).comap (.inl H H')
  let V := (periods f.uncurry).comap (.inr H H')
  have := U.fintypeOfIndexNeZero (by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero)
  have := V.fintypeOfIndexNeZero (by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero)
  have u : ∀ b, U ≤ periods (f · b) := fun b u m a => by simpa using m (a, b)
  have v : ∀ a, V ≤ periods (f a) := fun a u m b => by simpa using m (a, b)
  rw [avg_eq (U := U) fun _ m a => congrArg (avg p) (funext fun b => u b m a), avg_eq (U := V) fun _ m b => congrArg (avg p) (funext fun a => v a m b)]
  simp only [avg_eq (u _), avg_eq (v _), ← Finset.smul_sum]
  rw [smul_comm, Finset.sum_comm]
end

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {N c : ℕ} {U J : Subgroup (GL (Fin N) K)}

def HasCongruenceLevel (c : ℕ) (f : GL (Fin N) K → X) : Prop := ∀ u ∈ CongruenceSubgroupOfDepth K N c, ∀ g, f (g * u) = f g

namespace HasCongruenceLevel
variable {f : GL (Fin N) K → X} (h : HasCongruenceLevel c f)
include h

theorem eventually : ∀ᶠ n in atTop, HasCongruenceLevel n f := (eventually_ge_atTop c).mono fun _ le u m => h u (Kc_antitone le m)

theorem lc {Y : Type} [TopologicalSpace Y] (φ : Y → GL (Fin N) K) (k : Continuous φ := by fun_prop) : IsLocallyConstant fun y => f (φ y) :=
  IsLocallyConstant.comp_continuous (g := f) ((IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one, eventually_map]; exact (isOpen_congruenceSubgroupOfDepth.eventually_mem (one_mem _)).mono fun u m => h u m g) k

theorem shift {n y} (k : ∀ u ∈ CongruenceSubgroupOfDepth K N n, y⁻¹ * u * y⁻¹⁻¹ ∈ CongruenceSubgroupOfDepth K N c) : HasCongruenceLevel n fun g => f (g * y) :=
  fun u m g => by simpa [mul_assoc] using h _ (k u m) (g * y)

theorem K0 {k} (m : k ∈ K0 K N) : HasCongruenceLevel c fun g => f (g * k) := h.shift fun _ => conj_mem (Subgroup.inv_mem _ m)
end HasCongruenceLevel

theorem avg_cell (o : IsOpen (U : Set (GL (Fin N) K))) (le : U ≤ J) (hJ : J ≤ K0 K N) {f : J → M} (r : ∀ u : J, u.1 ∈ U → ∀ g, f (g * u) = f g)
    {a} (l : ∀ b : J, b.1 ∈ UpperBorel K N → f b = a) (z : ∀ g : J, g.1 ∉ cell U → f g = 0) : avg p f = share U J • a := by
  classical
  have := Subgroup.fintypeOfIndexNeZero (relIndex_ne o hJ)
  let x : J ⧸ U.subgroupOf J := (1 : J)
  have e : ∀ q : J ⧸ U.subgroupOf J, f q.out = if q ∈ (MulAction.orbit ((UpperBorel K N).subgroupOf J) x).toFinset then a else 0 := fun q => by
    split_ifs with m <;> rw [Set.mem_toFinset] at m
    · obtain ⟨b, rfl⟩ := m
      exact (apply_out (U := U.subgroupOf J) r (b * 1)).trans (by rw [mul_one, l b b.2])
    refine z _ fun ⟨b, u, hu, e⟩ => m ⟨⟨q.out * ⟨u, le hu⟩⁻¹, by simp [Subgroup.mem_subgroupOf, e]⟩, Eq.trans (QuotientGroup.eq.2 ?_) q.out_eq⟩
    simpa [Subgroup.mem_subgroupOf, mul_assoc]
  rw [avg_eq (U := U.subgroupOf J) r, Finset.sum_congr rfl fun q _ => e q, Finset.sum_ite_mem_eq, Finset.sum_const, ← Set.ncard_eq_toFinset_card',
    ← MulAction.index_stabilizer, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, inv_mul_eq_div, share, inf_comm, ← Subgroup.subgroupOf_map_subtype,
    ← Subgroup.relIndex_comap, show MulAction.stabilizer ((UpperBorel K N).subgroupOf J) x = (U.subgroupOf J).subgroupOf _ from
      congrArg (Subgroup.subgroupOf · ((UpperBorel K N).subgroupOf J)) (MulAction.stabilizer_quotient (U.subgroupOf J))]
  rfl

variable {f : GL (Fin N) K → M} (l : ∀ (b : UpperBorel K N) g, f (b * g) = delta b • f g)
include l

theorem mean_cell (o : IsOpen (U : Set (GL (Fin N) K))) (le : U ≤ K0 K N) (r : ∀ u ∈ U, ∀ g, f (g * u) = f g) (z : ∀ g ∉ cell U, f g = 0) :
    (avg p fun k : K0 K N => f k) = share U (K0 K N) • f 1 :=
  avg_cell o le le_rfl (fun u m g => r u m g) (fun ⟨b, k⟩ m => by simpa [delta_K0 (b := ⟨b, m⟩) k] using l ⟨b, m⟩ 1) fun g => z g

theorem mean_cell_shift (r : HasCongruenceLevel c f) (z : ∀ g ∉ cell (CongruenceSubgroupOfDepth K N c), f g = 0) {y} (h : ∀ u ∈ CongruenceSubgroupOfDepth K N c, y * u * y⁻¹ ∈ K0 K N) :
    (avg p fun k : K0 K N => f (k * y)) = share (CongruenceSubgroupOfDepth K N c) (K0 K N) • f 1 := by
  obtain ⟨b, k, m, e⟩ := iwasawa y⁻¹
  obtain rfl := inv_eq_iff_eq_inv.1 e
  have le : cj b (CongruenceSubgroupOfDepth K N c) ≤ K0 K N := fun u a => by simpa [mul_assoc] using mul_mem (mul_mem m (h _ (mem_borelConjugate_iff.1 a))) (inv_mem m)
  rw [avg_shift (r.lc fun k : K0 K N => k * b.1⁻¹) 1 ⟨k, m⟩⁻¹ (by simp [mul_assoc]),
    mean_cell (f := fun g => f (g * b.1⁻¹)) (by simp [mul_assoc, l]) (isOpen_borelConjugate b isOpen_congruenceSubgroupOfDepth) le
      (fun u a g => by simpa [mul_assoc] using r _ (mem_borelConjugate_iff.1 a) (g * b.1⁻¹))
      fun g n => z _ fun ⟨a, u, m, e⟩ => n ⟨a * b, b.1⁻¹ * u * b, by simpa [mem_borelConjugate_iff, mul_assoc], by simp [mul_inv_eq_iff_eq_mul.1 e, mul_assoc]⟩,
    scales b _ isOpen_congruenceSubgroupOfDepth congruenceSubgroupOfDepth_le_K0 le, mul_comm, mul_smul, ← l, one_mul, mul_inv_cancel]

theorem mean_invariant (r : HasCongruenceLevel c f) (y) : (avg p fun k : K0 K N => f (k * y)) = avg p fun k : K0 K N => f k := by
  obtain ⟨c, r, h⟩ := (r.eventually.and (eventually_conj y 0)).exists
  obtain ⟨n, x, hx⟩ := exists_reps K N c
  classical
  let ψ i g := if g ∈ cell (CongruenceSubgroupOfDepth K N c) then f (g * x i) else 0
  have e : ∀ g, f g = ∑ i, ψ i (g * (x i).1⁻¹) := fun g => by
    obtain ⟨i, a, b⟩ := hx g
    rw [Fintype.sum_eq_single i fun j n => if_neg (mt (b j) n)]; simp [ψ, a]
  have lv : ∀ i, HasCongruenceLevel c (ψ i) := fun i u m g => if_congr (cell_right m) (r.K0 (x i).2 u m g) rfl
  have : ∀ y, (∀ u ∈ CongruenceSubgroupOfDepth K N c, y * u * y⁻¹ ∈ K0 K N) → (avg p fun k : K0 K N => f (k * y)) = ∑ i, share (CongruenceSubgroupOfDepth K N c) (K0 K N) • ψ i 1 := fun y h => by
    simp only [e, mul_assoc]
    rw [sum_avg fun i => (lv i).lc fun k : K0 K N => k * (y * (x i).1⁻¹)]
    exact Finset.sum_congr rfl fun i _ => mean_cell_shift (by simp [ψ, cell_left, mul_assoc, l]) (lv i) (fun _ n => if_neg n)
      fun u m => by simpa [mul_assoc] using h _ (conj_mem (x i)⁻¹.2 m)
  simpa using (this y fun u m => congruenceSubgroupOfDepth_le_K0 (h u m)).trans (this 1 fun u m => by simpa using congruenceSubgroupOfDepth_le_K0 m).symm

end ArtinSoluble.L.Multivectors.PS

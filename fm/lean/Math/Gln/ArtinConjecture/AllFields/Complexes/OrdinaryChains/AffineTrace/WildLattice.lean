import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.Cx.AffTr
open Kron Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {g : ℕ} {Q : Type} [AddCommGroup Q] [TopologicalSpace Q]

variable (p) in
theorem exists_sum : ∃ σ : C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] C(ℤ_[p], ℤ_[p]), ∀ f x, σ f (x + 1) - σ f x = f x := by
  have H (f : C(ℤ_[p], ℤ_[p])) : ∃ F : C(ℤ_[p], ℤ_[p]), F 0 = 0 ∧ ∀ x, F (x + 1) - F x = f x := by
    have h := PadicInt.fwdDiff_mahlerSeries (p := p) (a := fun | 0 => 0 | k + 1 => (fwdDiff 1)^[k] f 0)
      ((tendsto_add_atTop_iff_nat 1).1 (PadicInt.fwdDiff_tendsto_zero f))
    generalize PadicInt.mahlerSeries (p := p) (E := ℤ_[p]) _ = F at h
    have : (⟨fun x => F (x + 1) - F x, by fun_prop⟩ : C(ℤ_[p], ℤ_[p])) = f :=
      (PadicInt.mahlerEquiv ℤ_[p]).injective (DFunLike.ext _ _ fun k => h (k + 1))
    exact ⟨F, h 0, DFunLike.congr_fun this⟩
  choose σ z d using H
  have k (f) (n : ℕ) : σ f n = ∑ i ∈ .range n, f i := by simpa [d, z] using (Finset.sum_range_sub (fun i : ℕ => σ f i) n).symm
  have ex {f f' : C(ℤ_[p], ℤ_[p])} (h : ∀ n : ℕ, f n = f' n) : f = f' :=
    DFunLike.coe_injective (PadicInt.denseRange_natCast.equalizer f.2 f'.2 (funext h))
  refine ⟨LinearMap.mkContinuous ⟨⟨σ, fun _ _ => ex (by simp [k, Finset.sum_add_distrib])⟩, fun _ _ => ex (by simp [k, Finset.mul_sum])⟩ 1 fun f => ?_, d⟩
  rw [one_mul]
  refine ((σ f).norm_le (norm_nonneg _)).2 fun x => PadicInt.denseRange_natCast.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun n => ?_
  rw [k]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => f.norm_coe_le_norm _

structure Chart (e : Q →+ Fin g → ℚ_[p]) where
  ι : (Fin g → ℤ_[p]) →ₜ+ Q
  n : C(Q, Fin g → ℤ_[p])
  L : AddSubgroup Q
  n_ι : ∀ a x, n (ι a + x) = n x + a
  n_ker : ∀ y, e y = 0 → ∀ x, n (y + x) = n x
  test : IsTest .univ (L : Set Q)
  mem : ∀ a, ι a ∈ L
  std : e '' L = {x | ‖x‖ ≤ 1}
  index : ∀ M : AddSubgroup Q, IsOpen (M : Set Q) → (∀ a, ι a ∈ M) → ¬ p ∣ M.relIndex L

variable {e : Q →+ Fin g → ℚ_[p]}
def Chart.t (C : Chart e) (i : Fin g) : Q := C.ι (Pi.single i 1)

theorem Chart.ι_mem (C : Chart e) {M : AddSubgroup Q} (c : IsClosed (M : Set Q)) (h : ∀ i, C.t i ∈ M) (a) : C.ι a ∈ M := by
  rw [← Finset.univ_sum_single a, map_sum]
  refine sum_mem fun i _ => PadicInt.denseRange_natCast.induction_on (p := fun x => C.ι (Pi.single i x) ∈ M) (a i)
    (c.preimage (C.ι.continuous.comp (continuous_single (A := fun _ => ℤ_[p]) i))) fun n => ?_
  rw [← nsmul_one, Pi.single_smul, map_nsmul]; exact nsmul_mem (h i) n

variable [NonarchimedeanAddGroup Q]

theorem relIndex_ne {M L : AddSubgroup Q} (o : IsOpen (M : Set Q)) (c : IsCompact (L : Set Q)) : M.relIndex L ≠ 0 :=
  have : CompactSpace L := isCompact_iff_compactSpace.1 c
  have := AddSubgroup.quotient_finite_of_isOpen (M.addSubgroupOf L) (o.preimage continuous_subtype_val)
  AddSubgroup.index_ne_zero_of_finite

variable (p) in
def ratio (A B : AddSubgroup Q) : ℚ_[p] := A.relIndex B / B.relIndex A

theorem ratio_mul {A B C : AddSubgroup Q} (a : IsTest .univ (A : Set Q)) (b : IsTest .univ (B : Set Q)) (c : IsTest .univ (C : Set Q)) :
    ratio p A B * ratio p B C = ratio p A C := by
  obtain ⟨M, o, la, lb, lc⟩ : ∃ M : AddSubgroup Q, IsOpen (M : Set Q) ∧ M ≤ A ∧ M ≤ B ∧ M ≤ C :=
    ⟨A ⊓ (B ⊓ C), a.2.inter (b.2.inter c.2), by simp only [← le_inf_iff, le_rfl]⟩
  have k {A B : AddSubgroup Q} (a : IsTest .univ (A : Set Q)) (la : M ≤ A) (lb : M ≤ B) : ratio p A B = M.relIndex B / M.relIndex A := by
    have h := M.relIndex_mul_relIndex (A ⊓ B) A (le_inf la lb) inf_le_left
    rw [← h, ← M.relIndex_mul_relIndex (A ⊓ B) B (le_inf la lb) inf_le_right, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (left_ne_zero_of_mul (h.trans_ne (relIndex_ne o a.1)))),
      AddSubgroup.inf_relIndex_left, AddSubgroup.inf_relIndex_right, ratio]
  rw [k a la lb, k b lb lc, k a la lc, mul_comm, div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (relIndex_ne o b.1))]

variable [T2Space Q] [LocallyCompactSpace Q]

theorem exists_lattice {U : Set Q} (h : U ∈ 𝓝 0) : ∃ K : OpenAddSubgroup Q, IsCompact (K : Set Q) ∧ ↑K ⊆ U := by
  obtain ⟨C, m, s, c⟩ := local_compact_nhds h
  obtain ⟨K, k⟩ := NonarchimedeanAddGroup.is_nonarchimedean C m
  exact ⟨K, c.of_isClosed_subset K.isClosed k, k.trans s⟩

variable (q : IsOpenQuotientMap e) (tame : ∀ L : OpenAddSubgroup Q, ∀ x, e x = 0 → ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ L)
include q tame

theorem exists_section : ∃ s : (Fin g → ℚ_[p]) →ₜ+ Q, ∀ v, e (s v) = v := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have z (x : Q) : Tendsto (fun m : ℕ => e (p ^ m.factorial • x)) 𝒰 (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).comp (factorial_tendsto_atTop.mono_left le)).smul_const (e x)
    simpa only [zero_smul, Function.comp_def, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul] using this
  have H (x : Q) : ∃ y, Tendsto (fun m : ℕ => p ^ m.factorial • x) 𝒰 (𝓝 y) := by
    obtain ⟨K, c, -⟩ := exists_lattice (Q := Q) univ_mem
    obtain ⟨m, y, hy, h⟩ := ((z x).eventually_mem ((q.isOpenMap _ K.isOpen).mem_nhds ⟨0, zero_mem K, map_zero e⟩)).exists
    obtain ⟨n, d, k⟩ := tame K (p ^ m.factorial • x - y) (by rw [map_sub, h, sub_self])
    obtain ⟨N, pos, k⟩ : ∃ N : ℕ, 0 < N ∧ N • x ∈ K := ⟨n * p ^ m.factorial,
      Nat.mul_pos (Nat.pos_of_ne_zero fun h => d (h ▸ dvd_zero p)) (pow_pos hp.out.pos _),
      by simpa [smul_sub, mul_smul] using add_mem k (nsmul_mem (show y ∈ K from hy) n)⟩
    have mem (a : ℕ) : a • x ∈ (· • x) '' Set.Iio N + (K : Set Q) :=
      ⟨_, ⟨a % N, Nat.mod_lt _ pos, rfl⟩, _, nsmul_mem k (a / N), by simp only [smul_smul, ← add_smul, Nat.mod_add_div']⟩
    obtain ⟨y, -, h⟩ := (((Set.finite_Iio N).image (· • x)).isCompact.add c).ultrafilter_le_nhds' (𝒰.map fun m => p ^ m.factorial • x)
      (Ultrafilter.mem_map.2 (univ_mem' fun _ => mem _))
    exact ⟨y, h⟩
  choose w hw using H
  let W : Q →+ Q := .mk' w fun x y => tendsto_nhds_unique (hw _) (by simpa using (hw x).add (hw y))
  have ct : Continuous W := continuous_of_tendsto_nhds_zero W fun U m => by
    obtain ⟨K, k⟩ := NonarchimedeanAddGroup.is_nonarchimedean U m
    exact mem_map.2 (mem_of_superset K.mem_nhds_zero fun x h => k (K.isClosed.mem_of_tendsto (hw x) (.of_forall fun _ => nsmul_mem h _)))
  have ker (x) (h : e x = 0) : x = w x := by
    refine tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.1 fun U m => ?_) (hw x)
    obtain ⟨K, k⟩ := NonarchimedeanAddGroup.is_nonarchimedean U m
    obtain ⟨n, d, hn⟩ := tame K x h
    refine le ((eventually_ge_atTop n.totient).mono fun m l => k ?_)
    obtain ⟨a, ha⟩ := Nat.dvd_factorial ((Nat.totient_pos (n := n)).2 (Nat.pos_of_ne_zero fun h => d (h ▸ dvd_zero p))) l
    obtain ⟨b, hb⟩ := ((Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 d)).pow a).symm.dvd
    have := zsmul_mem hn b
    rwa [← natCast_zsmul, smul_smul, mul_comm, ← hb, sub_smul, natCast_zsmul, natCast_zsmul, one_pow, one_smul, ← pow_mul, ← ha] at this
  obtain ⟨s, hs⟩ : ∃ s : _ →+ Q, ∀ x, s (e x) = x - W x :=
    ⟨e.liftOfSurjective q.surjective ⟨.id Q - W, fun x h => sub_eq_zero.2 (ker x h)⟩, fun _ => AddMonoidHom.liftOfRightInverse_comp_apply ..⟩
  refine ⟨⟨s, q.continuous_comp_iff.1 ((continuous_id.sub ct).congr fun x => (hs x).symm)⟩, q.surjective.forall.2 fun x => ?_⟩
  change e (s _) = _
  rw [hs, map_sub, sub_eq_self]
  exact tendsto_nhds_unique ((q.continuous.tendsto _).comp (hw x)) (z x)

theorem nonempty_chart : Nonempty (Chart e) := by
  obtain ⟨ι, eι⟩ : ∃ ι : (Fin g → ℤ_[p]) →ₜ+ Q, ∀ a i, e (ι a) i = a i :=
    let ⟨s, h⟩ := exists_section q tame
    ⟨s.comp ⟨.mk' (fun a i => (a i).1) fun _ _ => rfl, continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩, fun _ => congrFun (h _)⟩
  obtain ⟨n, hn⟩ : ∃ n : C(ℚ_[p], ℤ_[p]), ∀ (a : ℤ_[p]) x, n (a + x) = n x + a := by
    let Z := (PadicInt.subring p).toAddSubgroup
    have : DiscreteTopology (ℚ_[p] ⧸ Z) := QuotientAddGroup.discreteTopology (Z.isOpen_of_mem_nhds (g := 0)
      (mem_of_superset (Metric.closedBall_mem_nhds _ one_pos) fun _ => mem_closedBall_zero_iff.1))
    refine ⟨⟨fun x => ⟨-(x : ℚ_[p] ⧸ Z).out + x, (QuotientAddGroup.eq (s := Z)).1 (Quotient.out_eq _)⟩,
      (((continuous_of_discreteTopology (f := fun z : ℚ_[p] ⧸ Z => -z.out)).comp QuotientAddGroup.continuous_mk).add continuous_id).subtype_mk _⟩,
      fun a x => Subtype.ext ?_⟩
    change -((a.1 + x : ℚ_[p]) : ℚ_[p] ⧸ Z).out + (a.1 + x) = -(x : ℚ_[p] ⧸ Z).out + x + a.1
    rw [add_comm a.1, QuotientAddGroup.mk_add_of_mem (s := Z) x a.2, add_assoc]
  have ce := q.continuous
  obtain ⟨K, c, sub⟩ := exists_lattice (ce.tendsto' 0 0 (map_zero e) (Metric.closedBall_mem_nhds _ one_pos))
  let L := K.1 ⊔ ι.toAddMonoidHom.range
  have mem (a) : ι a ∈ L := AddSubgroup.mem_sup_right ⟨a, rfl⟩
  have test : IsTest .univ (L : Set Q) :=
    ⟨by rw [AddSubgroup.add_normal]; exact c.add (isCompact_range ι.continuous), AddSubgroup.isOpen_mono le_sup_left K.isOpen, by simp⟩
  have ball (v) : ‖v‖ ≤ 1 ↔ ∃ a, e (ι a) = v := (pi_norm_le_iff_of_nonneg zero_le_one).trans
    ⟨fun h => ⟨fun i => ⟨v i, h i⟩, funext (eι _)⟩, fun ⟨a, h⟩ i => by rw [← h, eι]; exact (a i).2⟩
  have wild (x) (h : x ∈ L) : ∃ a, e (ι a) = e x := by
    obtain ⟨y, m, _, ⟨a, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
    obtain ⟨b, h⟩ := (ball _).1 (mem_closedBall_zero_iff.1 (sub m))
    exact ⟨b + a, by simp [h]⟩
  refine ⟨ι, ⟨fun x i => n (e x i), by fun_prop⟩, L, fun a x => funext fun i => by simp [eι, hn], fun y h x => by simp [h], test, mem,
    Set.Subset.antisymm (Set.image_subset_iff.2 fun x h => (ball _).2 (wild x h)) fun v h => let ⟨a, h⟩ := (ball v).1 h; ⟨_, mem a, h⟩, fun M o h d => ?_⟩
  have : Finite (L ⧸ M.addSubgroupOf L) := Nat.finite_of_card_ne_zero (relIndex_ne o test.1)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := L ⧸ M.addSubgroupOf L) p d
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨a, ha⟩ := wild x x.2
  obtain ⟨n, d, k⟩ := tame ⟨M, o⟩ (x - ι a) (by simp [ha])
  refine d (hx.symm.dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero ((QuotientAddGroup.eq_zero_iff (n • x)).2 ?_)))
  simpa [smul_sub, AddSubgroup.mem_addSubgroupOf] using M.add_mem k (nsmul_mem (h a) n)

end ArtinAllFields.Cx.AffTr

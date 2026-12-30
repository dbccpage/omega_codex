import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Conjugations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.KoszulRelations

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

theorem ac_psi_ker {y : W} (h : L.ab y = 0) : (L.ψ y : padicIntMvPowerSeries p L.h) = 1 := by
  rw [L.ψ_eq, h]; exact (DeterminantFactorization.w64_GR p L.h).1

theorem floor_chain_conj (w : W) {y : W} {k : L.P} (h0 : L.ab y = 0) (h : L.IsCrossedHomChain y k) :
    L.IsCrossedHomChain (w * y * w⁻¹) ((L.ψ w : padicIntMvPowerSeries p L.h) • k) := fun φ hφ => by
  have e := hφ.2 (w * y * w⁻¹) w
  rw [inv_mul_cancel_right, hφ.2, ac_psi_ker (y := w * y * w⁻¹) ((floor_map_conj L w y).trans h0)] at e
  rw [dotProduct_smul, ← h φ hφ, smul_eq_mul]
  linear_combination -e

def ac_N0 (L : SurfaceTowerFloor p ρ W) : AddSubgroup L.P where
  carrier := {k | ∃ y : W, L.ab y = 0 ∧ L.IsCrossedHomChain y k}
  zero_mem' := ⟨1, ac_ab_one L, floor_chain_one⟩
  add_mem' := by
    rintro k k' ⟨y, h0, h⟩ ⟨y', h0', h'⟩
    refine ⟨y * y', by rw [Subgroup.coe_mul, ac_ab_mul, h0, h0', add_zero], ?_⟩
    have := floor_chain_mul h h'
    rwa [ac_psi_ker h0, one_smul] at this
  neg_mem' := by
    rintro k ⟨y, h0, h⟩
    have h1 : L.ab (y⁻¹ : W) = 0 := by rw [Subgroup.coe_inv, ac_ab_inv, h0, neg_zero]
    refine ⟨y⁻¹, h1, ?_⟩
    have := floor_chain_inv h
    rwa [ac_psi_ker h1, one_smul] at this

theorem ac_N0_closed (hy : FloorHypotheses L) : IsClosed (ac_N0 L : Set L.P) := by
  have := ac_cpt hy.op
  have e : (ac_N0 L : Set L.P) = Prod.snd '' ({q : W × L.P | L.ab q.1 = 0} ∩ {q : W × L.P | L.IsCrossedHomChain q.1 q.2}) := by
    ext k
    exact ⟨fun ⟨y, a, b⟩ => ⟨(y, k), ⟨a, b⟩, rfl⟩, by rintro ⟨⟨y, k⟩, ⟨a, b⟩, rfl⟩; exact ⟨y, a, b⟩⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _
    ((isClosed_eq ((ac_abc L).comp continuous_fst) continuous_const).inter isClosed_floor_chain)

theorem ac_psi_X {w : W} {i : Fin L.h} (h : L.ab w = Pi.single i 1) : (L.ψ w : padicIntMvPowerSeries p L.h) = X i + 1 := by
  rw [L.ψ_eq, h, ac_X_grp, sub_add_cancel]; rfl

theorem ac_N0_smul (hy : FloorHypotheses L) (c : padicIntMvPowerSeries p L.h) : ∀ k ∈ ac_N0 L, c • k ∈ ac_N0 L := by
  have hcl : ∀ k : L.P, IsClosed {c : padicIntMvPowerSeries p L.h | c • k ∈ ac_N0 L} := fun k =>
    (ac_N0_closed hy).preimage (continuous_id.smul continuous_const)
  intro k hk
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on
    (p := fun c : padicIntMvPowerSeries p L.h => c • k ∈ ac_N0 L) c (hcl k) fun q => ?_
  induction q using MvPolynomial.induction_on generalizing k with
  | C a =>
    show ((MvPolynomial.C a : MvPolynomial (Fin L.h) ℤ_[p]) : padicIntMvPowerSeries p L.h) • k ∈ _
    rw [MvPolynomial.coe_C]
    refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (C a : padicIntMvPowerSeries p L.h) • k ∈ ac_N0 L) a
      ((hcl k).preimage WithPiTopology.continuous_C) fun n => ?_
    rw [map_natCast, Nat.cast_smul_eq_nsmul]
    exact (ac_N0 L).nsmul_mem hk n
  | add q q' h1 h2 =>
    show ((q + q' : MvPolynomial (Fin L.h) ℤ_[p]) : padicIntMvPowerSeries p L.h) • k ∈ _
    rw [MvPolynomial.coe_add, add_smul]
    exact (ac_N0 L).add_mem (h1 k hk) (h2 k hk)
  | mul_X q i h1 =>
    show ((q * MvPolynomial.X i : MvPolynomial (Fin L.h) ℤ_[p]) : padicIntMvPowerSeries p L.h) • k ∈ _
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_smul]
    refine h1 _ ?_
    obtain ⟨w, hw, ew⟩ := L.onto (Pi.single i 1)
    obtain ⟨y, h0, h⟩ := hk
    have h2 : (L.ψ ⟨w, hw⟩ : padicIntMvPowerSeries p L.h) • k ∈ ac_N0 L :=
      ⟨_, (floor_map_conj L ⟨w, hw⟩ y).trans h0, floor_chain_conj ⟨w, hw⟩ h0 h⟩
    rw [ac_psi_X (w := ⟨w, hw⟩) ew, add_smul, one_smul] at h2
    simpa using (ac_N0 L).sub_mem h2 ⟨y, h0, h⟩

def ac_N (hy : FloorHypotheses L) : Submodule (padicIntMvPowerSeries p L.h) L.P where
  carrier := ac_N0 L
  zero_mem' := (ac_N0 L).zero_mem
  add_mem' := (ac_N0 L).add_mem
  smul_mem' c k hk := ac_N0_smul hy c k hk

theorem ac_N_sub (hy : FloorHypotheses L) {y y' : W} {k k' : L.P} (e : L.ab y = L.ab y') (h : L.IsCrossedHomChain y k) (h' : L.IsCrossedHomChain y' k') :
    k' - k ∈ ac_N hy := by
  obtain ⟨n, hn⟩ := ac_ex hy (y⁻¹ * y')
  have h1 := floor_chain_mul h hn
  rw [mul_inv_cancel_left] at h1
  obtain ⟨c, hc⟩ := ac_uniq hy h' h1
  have n1 : n ∈ ac_N hy := ⟨_, by
    rw [Subgroup.coe_mul, ac_ab_mul, Subgroup.coe_inv, ac_ab_inv, e, neg_add_cancel], hn⟩
  have n2 : (0 : L.P) + c • L.rel ∈ ac_N hy := ⟨1, ac_ab_one L, floor_chain_add_smul_relation hy floor_chain_one c⟩
  have : k' - k = (L.ψ y : padicIntMvPowerSeries p L.h) • n + (0 + c • L.rel) := by rw [← hc]; abel
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ n1) n2

theorem ac_onto (hy : FloorHypotheses L) (k : L.P) (hk : L.d k = 0) : ∃ y : W, L.ab y = 0 ∧ L.IsCrossedHomChain y k := by
  have := ac_cpt hy.op
  choose x hx ex using fun i : Fin L.h => L.onto (Pi.single i 1)
  let y : Fin L.h → W := fun i => ⟨x i, hx i⟩
  choose c hc using fun i => ac_ex hy (y i)
  have hψ : ∀ i, (L.ψ (y i) : padicIntMvPowerSeries p L.h) = X i + 1 := fun i => ac_psi_X (ex i)
  let C : Submodule (padicIntMvPowerSeries p L.h) L.P := ac_N hy ⊔ Submodule.span (padicIntMvPowerSeries p L.h) (Set.range c)
  have hmem : ∀ z, z ∈ C ↔ ∃ n ∈ ac_N hy, ∃ α : Fin L.h → padicIntMvPowerSeries p L.h, n + ∑ i, α i • c i = z := fun z => by
    simp only [C, Submodule.mem_sup, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨by rintro ⟨n, hn, _, ⟨α, rfl⟩, e⟩; exact ⟨n, hn, α, e⟩, fun ⟨n, hn, α, e⟩ => ⟨n, hn, _, ⟨α, rfl⟩, e⟩⟩
  have hC : IsClosed (C : Set L.P) := by
    have e : (C : Set L.P) = (fun q : L.P × (Fin L.h → padicIntMvPowerSeries p L.h) => q.1 + ∑ i, q.2 i • c i) ''
        (Prod.fst ⁻¹' (ac_N0 L : Set L.P)) := by
      ext z
      exact (hmem z).trans ⟨fun ⟨n, hn, α, e⟩ => ⟨(n, α), hn, e⟩, fun ⟨q, hq, e⟩ => ⟨q.1, hq, q.2, e⟩⟩
    rw [e]
    exact (((ac_N0_closed hy).preimage continuous_fst).isCompact.image (continuous_fst.add
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_snd).smul continuous_const))).isClosed
  let H : AddSubgroup (Fin L.h → ℤ_[p]) :=
    { carrier := (fun q : W × L.P => L.ab q.1) '' ({q : W × L.P | L.IsCrossedHomChain q.1 q.2} ∩ Prod.snd ⁻¹' (C : Set L.P))
      zero_mem' := ⟨(1, 0), ⟨floor_chain_one, C.zero_mem⟩, ac_ab_one L⟩
      add_mem' := by
        rintro _ _ ⟨⟨a, z⟩, ⟨h, m⟩, rfl⟩ ⟨⟨a', z'⟩, ⟨h', m'⟩, rfl⟩
        exact ⟨(_, _), ⟨floor_chain_mul h h', C.add_mem m (C.smul_mem _ m')⟩, ac_ab_mul L a a'⟩
      neg_mem' := by
        rintro _ ⟨⟨a, z⟩, ⟨h, m⟩, rfl⟩
        exact ⟨(_, _), ⟨floor_chain_inv h, C.neg_mem (C.smul_mem _ m)⟩, ac_ab_inv L a⟩ }
  have hH : IsClosed (H : Set (Fin L.h → ℤ_[p])) :=
    ((isClosed_floor_chain.inter (hC.preimage continuous_snd)).isCompact.image ((ac_abc L).comp continuous_fst)).isClosed
  have hkC : k ∈ C := by
    rw [pi_eq_sum_univ' k]
    refine C.sum_mem fun j _ => C.smul_mem _ ?_
    obtain ⟨⟨a, z⟩, ⟨h, m⟩, e⟩ := mem_of_isClosed_of_single_mem H hH (fun i => ⟨(y i, c i), ⟨hc i,
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)⟩, ex i⟩) (L.ab (L.s j))
    have h1 := C.add_mem (Submodule.mem_sup_left (ac_N_sub hy e h (floor_chain_generator j))) m
    rwa [sub_add_cancel] at h1
  obtain ⟨n, hn, α, rfl⟩ := (hmem k).1 hkC
  have dn : L.d n = 0 := by
    obtain ⟨a, a0, ha⟩ := hn
    rw [boundary_floor_chain ha, ← L.ψ_eq, ac_psi_ker a0, sub_self]
  have hα : ∑ i, α i * X i = 0 := by
    have e : L.d (n + ∑ i, α i • c i) = L.d n + ∑ i, α i * L.d (c i) := by
      simp only [SurfaceTowerFloor.d, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [e, dn, zero_add] at hk
    rw [← hk]
    exact Finset.sum_congr rfl fun i _ => by rw [boundary_floor_chain (hc i), ← L.ψ_eq, hψ, add_sub_cancel_right]
  have h0 := sum_smul_eq_zero_of_koszul_relation (fun i => (ac_N hy).mkQ (c i)) (fun i j => by
    have h1 := ac_N_sub hy (y := y j * y i) (y' := y i * y j)
      (by rw [Subgroup.coe_mul, Subgroup.coe_mul, ac_ab_mul, ac_ab_mul, add_comm])
      (floor_chain_mul (hc j) (hc i)) (floor_chain_mul (hc i) (hc j))
    rw [hψ, hψ] at h1
    rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    convert h1 using 1
    simp only [add_smul, one_smul]
    abel) Finset.univ α hα
  simp only [← map_smul, ← map_sum] at h0
  exact (ac_N hy).add_mem hn ((Submodule.Quotient.mk_eq_zero _).1 h0)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

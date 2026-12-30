import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.TopWeight

noncomputable section
namespace ProPGrothendieck.SO.A.B
open PadicInt
open scoped Classical in
theorem j2_s2 {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (dp : TwoFormsKillEachFloor X O) (pa : IsDualityPairingFamily I) {u : MulAut Y.Q} (kO : ∀ y, u y ∈ O ↔ y ∈ O) {f₀ : Y.Q → ℤ_[p]} (hf : SurfaceGroupOuterActions.C.IsZeroExtendedHom O f₀) (dv : ∀ i, ∀ v ∈ SO.U.FrattiniTowerStep X O i, (p : ℤ_[p]) ^ i ∣ f₀ v) {μ α : Y.Q} (hμ : μ ∈ SO.U.FrattiniTowerIntersection X O) (hα : α ∈ O) (z0 : I O μ = 0) {n : ℤ_[p]} (wH : ∀ y ∈ O, y * α * (u y)⁻¹ * α⁻¹ ∈ SO.U.FrattiniTowerIntersection X O)
    (h4 : ∀ (y x : O) (i : ℕ), I (SO.U.FrattiniTowerStep X O i) μ ((x : Y.Q)⁻¹ * ((y : Y.Q) * α * (u y)⁻¹ * α⁻¹) * x) = n * ((if y⁻¹ * x ∈ RelativeTowerStep X O i then 1 else 0) - if x ∈ RelativeTowerStep X O i then 1 else 0)) (j : ℕ) : ∃ m : Y.Q → ℤ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom O m ∧ ∀ y ∈ O, (p : ℤ_[p]) ^ j ∣ n * f₀ y - (m y - m (u y)) := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen dp.1).isCompact
  obtain ⟨a, b⟩ := dp.2.1.2.2.2.1 j
  have nm : (RelativeTowerStep X O j).Normal := by first | exact a | exact b | exact b.1
  have op : IsOpen (RelativeTowerStep X O j : Set O) := (SO.U.t0_op dp.1 j).preimage continuous_subtype_val
  obtain ⟨-, l, c⟩ := (pa O dp.1).2.2.2.1 _ (SO.U.t0_le j) (SO.U.t0_op dp.1 j) μ (Subgroup.mem_iInf.1 hμ j)
  obtain ⟨Φ, p1, p2, p3⟩ := j2_sh (l := fun z => I (SO.U.FrattiniTowerStep X O j) μ z) (f := fun z => f₀ z) op (l.1.comp continuous_subtype_val) (fun y a z b => l.2.2 _ a _ b) (hf.1.comp continuous_subtype_val) (fun y z => hf.2.2 _ y.2 _ z.2) (fun v => dv j v)
    fun v m => (c v fun y o => nm.conj_mem' v m ⟨y, o⟩).symm.trans (congrFun z0 _)
  obtain ⟨m, m1, m2⟩ := j2_lift dp.1 p1 p2
  refine ⟨m, m1, fun y o => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le ?_)⟩
  have := (RelativeTowerStep X O j).quotient_finite_of_isOpen op
  have := Fintype.ofFinite (O ⧸ RelativeTowerStep X O j)
  have e := p3 (⟨y, o⟩ * ⟨α, hα⟩ * (⟨_, (kO y).2 o⟩ : O)⁻¹ * (⟨α, hα⟩ : O)⁻¹) (Subgroup.mem_iInf.1 (wH y o) j)
  have iv : ∀ g, Φ g⁻¹ = -Φ g := fun g => by linear_combination -p2 1 1 - p2 g g⁻¹ + congrArg Φ (mul_inv_cancel g) + congrArg Φ (mul_one 1)
  have s : ∀ g : O, toZModPow j (∑ x : O ⧸ RelativeTowerStep X O j, (if g⁻¹ * x.out ∈ RelativeTowerStep X O j then 1 else 0) * f₀ x.out) = toZModPow j (f₀ g) := fun g => by
    obtain ⟨v, w⟩ := QuotientGroup.mk_out_eq_mul (RelativeTowerStep X O j) g
    simp only [← QuotientGroup.eq, Quotient.out_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [w, Subgroup.coe_mul, hf.2.2 _ g.2 _ v.1.2, map_add, show toZModPow j (f₀ v) = 0 from (ker_toZModPow j).ge (Ideal.mem_span_singleton.2 (dv j _ v.2)), add_zero]
  have s1 := s 1
  simp only [inv_one, one_mul, show f₀ (1 : O) = 0 by simpa using hf.2.2 1 O.one_mem 1 O.one_mem, map_zero] at s1
  rw [p2, p2, p2, iv, iv, m2, m2 ⟨u y, _⟩, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => (congrArg (· * f₀ x.out) (h4 ⟨y, o⟩ x.out j)).trans ((mul_assoc ..).trans (congrArg _ (sub_mul ..))), ← Finset.mul_sum, Finset.sum_sub_distrib, map_mul, map_sub, s, s1] at e
  show toZModPow j _ = 0
  rw [map_sub, map_sub, map_mul]
  linear_combination -e
end ProPGrothendieck.SO.A.B

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise

theorem edge_group_conj_eq_one_of_padic_hom_near {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (O : OpenSubgroup Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (cl : Continuous l) (c g : Q)
    (inj : ∀ y : O.toSubgroup, g * y.1 * g⁻¹ ∈ Cyc c → l y = 1 → y = 1) :
    ∃ n : ℕ, ∀ l' : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l' → (∀ y, (p : ℤ_[p]) ^ n ∣ (l' y).toAdd - (l y).toAdd) →
      ∀ y : O.toSubgroup, g * y.1 * g⁻¹ ∈ Cyc c → l' y = 1 → y = 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
  have : Finite (Q ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.card (Q ⧸ N.toSubgroup) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ Nat.card_pos.ne'
  have pm : ∀ x : Q, x ^ m ∈ O.toSubgroup := fun x => hN ((QuotientGroup.eq_one_iff _).1 (by
    rw [QuotientGroup.mk_pow, hm]; exact pow_card_eq_one'))
  let Pg : Q → O.toSubgroup := fun x => ⟨(MulAut.conj g⁻¹ x) ^ m, pm _⟩
  have cP : Continuous Pg := Continuous.subtype_mk ((IsTopologicalGroup.continuous_conj g⁻¹).pow m) _
  have Pz : ∀ a : ℤ, Pg (c ^ a) = Pg c ^ a := fun a => Subtype.ext (by
    change (MulAut.conj g⁻¹ (c ^ a)) ^ m = ((MulAut.conj g⁻¹ c) ^ m) ^ a
    rw [map_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm])
  have Py : ∀ y : O.toSubgroup, Pg (g * y.1 * g⁻¹) = y ^ m := fun y => Subtype.ext (by
    change (MulAut.conj g⁻¹ (g * y.1 * g⁻¹)) ^ m = y.1 ^ m
    rw [MulAut.conj_apply]
    congr 1
    group)
  by_cases h0 : Pg c = 1
  · refine ⟨0, fun l' _ _ y hy _ => ?_⟩
    have h1 : closure (Subgroup.zpowers c : Set Q) ⊆ {x | Pg x = 1} := closure_minimal (by
      rintro _ ⟨a, rfl⟩
      change Pg (c ^ a) = 1
      rw [Pz, h0, one_zpow]) (isClosed_eq cP continuous_const)
    have h2 : y ^ m = 1 := by
      rw [← Py]
      exact h1 hy
    have h3 : m • (l y).toAdd = 0 := by
      rw [← toAdd_pow, ← map_pow, h2, map_one, toAdd_one]
    exact inj y hy (toAdd.injective ((smul_eq_zero.1 h3).resolve_left m0))
  · have hc : g * (Pg c).1 * g⁻¹ ∈ Cyc c := by
      have h1 : g * (Pg c).1 * g⁻¹ = c ^ m := by
        change g * (MulAut.conj g⁻¹ c) ^ m * g⁻¹ = c ^ m
        rw [← map_pow, MulAut.conj_apply]
        group
      rw [h1]
      exact Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) m)
    have l0 : (l (Pg c)).toAdd ≠ 0 := fun e => h0 (inj _ hc (toAdd.injective e))
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left PadicInt.prime_p l0
    refine ⟨n + 1, fun l' cl' hl' y hy e => ?_⟩
    have l0' : (l' (Pg c)).toAdd ≠ 0 := fun e0 => hn (by
      have h1 := hl' (Pg c)
      rw [e0, zero_sub] at h1
      exact (dvd_neg.1 h1))
    have key : closure (Subgroup.zpowers c : Set Q) ⊆
        {x | (l (Pg x)).toAdd * (l' (Pg c)).toAdd = (l' (Pg x)).toAdd * (l (Pg c)).toAdd} := closure_minimal (by
      rintro _ ⟨a, rfl⟩
      change (l (Pg (c ^ a))).toAdd * (l' (Pg c)).toAdd = (l' (Pg (c ^ a))).toAdd * (l (Pg c)).toAdd
      rw [Pz, map_zpow l, map_zpow l', toAdd_zpow, toAdd_zpow, zsmul_eq_mul, zsmul_eq_mul]
      ring) (isClosed_eq ((continuous_toAdd.comp (cl.comp cP)).mul continuous_const) ((continuous_toAdd.comp (cl'.comp cP)).mul continuous_const))
    have h1 : (l (Pg (g * y.1 * g⁻¹))).toAdd * (l' (Pg c)).toAdd = (l' (Pg (g * y.1 * g⁻¹))).toAdd * (l (Pg c)).toAdd := key hy
    rw [Py, map_pow l, map_pow l', e, one_pow, toAdd_one, zero_mul, toAdd_pow, nsmul_eq_mul] at h1
    have h2 : (l y).toAdd = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd (Nat.cast_eq_zero.1 h) m0
        · exact h
      · exact absurd h l0'
    exact inj y hy (toAdd.injective h2)

theorem graphAuxiliaryStatement_holds : GraphAuxiliaryStatement := by
  intro p _ Y k G _ _ _ O l ne
  classical
  have : Finite (Y.Q ⧸ O.toSubgroup) := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
  have h := fun x : Fin k × (Y.Q ⧸ O.toSubgroup) => edge_group_conj_eq_one_of_padic_hom_near O l ne.1 (G.c x.1) x.2.out (fun y => ne.2 x.1 x.2.out y)
  choose n hn using h
  let _ := Fintype.ofFinite (Fin k × (Y.Q ⧸ O.toSubgroup))
  refine ⟨Finset.univ.sup n, fun l' cl' hl' => ⟨cl', fun i g y hy e => ?_⟩⟩
  have hq : ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g ∈ O.toSubgroup := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Y.Q ⧸ O.toSubgroup))
  let q : O.toSubgroup := ⟨((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g, hq⟩
  have h1 := hn (i, (g : Y.Q ⧸ O.toSubgroup)) l' cl' (fun z => (pow_dvd_pow _ (Finset.le_sup (Finset.mem_univ _))).trans (hl' z)) (q * y * q⁻¹) (by
    have h2 : (g : Y.Q ⧸ O.toSubgroup).out * (q * y * q⁻¹ : O.toSubgroup).1 * ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ = g * y.1 * g⁻¹ := by
      change (g : Y.Q ⧸ O.toSubgroup).out * ((((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g) * y.1 * (((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g)⁻¹) * ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ = g * y.1 * g⁻¹
      group
    rw [h2]
    exact hy) (by rw [map_mul, map_mul, map_inv, e, mul_one, mul_inv_cancel])
  exact conj_eq_one_iff.1 h1

end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V

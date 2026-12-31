import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {Q : Type} [Group Q]
theorem j0_mem {A : Subgroup Q} {q x : Q} : x ∈ A.map (MulAut.conj q).toMonoidHom ↔ q⁻¹ * x * q ∈ A := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
theorem map_conj_inf_map_conj {O D : Subgroup Q} {q : Q} (hq : q ∈ O) (g : Q) : (O ⊓ D.map (MulAut.conj g).toMonoidHom).map (MulAut.conj q).toMonoidHom = O ⊓ D.map (MulAut.conj (q * g)).toMonoidHom := by
  ext x
  rw [j0_mem, Subgroup.mem_inf, Subgroup.mem_inf, j0_mem, j0_mem, show g⁻¹ * (q⁻¹ * x * q) * g = (q * g)⁻¹ * x * (q * g) by group]
  exact and_congr_left' ⟨fun h => by simpa [mul_assoc] using O.mul_mem (O.mul_mem hq h) (O.inv_mem hq), fun h => O.mul_mem (O.mul_mem (O.inv_mem hq) h) hq⟩
def subgroupConjugateSetoid (O : Subgroup Q) : Setoid (Subgroup Q) where
  r A A' := ∃ q ∈ O, A = A'.map (MulAut.conj q).toMonoidHom
  iseqv :=
    { refl := fun A => ⟨1, O.one_mem, by ext x; rw [j0_mem]; simp⟩
      symm := by
        rintro A A' ⟨q, hq, rfl⟩
        exact ⟨q⁻¹, O.inv_mem hq, by ext x; rw [j0_mem, j0_mem]; simp [mul_assoc]⟩
      trans := by
        rintro A A' A'' ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
        exact ⟨q * q', O.mul_mem hq hq', by ext x; rw [j0_mem, j0_mem, j0_mem]; simp [mul_assoc]⟩ }
theorem j0_rep {X : Type} (s : Setoid X) [Finite (Quotient s)] (D : X) : ∃ (n : ℕ) (B : Fin (n + 1) → X), B 0 = D ∧ (∀ a, ∀ a' ≠ a, ¬ s.r (B a') (B a)) ∧ ∀ A, ∃ a, s.r A (B a) := by
  have : Nonempty (Quotient s) := ⟨Quotient.mk s D⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Quotient s)).ne'
  let e₀ : Fin (n + 1) ≃ Quotient s := (Finite.equivFinOfCardEq hn).symm
  let e : Fin (n + 1) ≃ Quotient s := (Equiv.swap 0 (e₀.symm (Quotient.mk s D))).trans e₀
  have e0 : e 0 = Quotient.mk s D := by simp [e]
  have hB : ∀ a, Quotient.mk s (Function.update (fun a => (e a).out) 0 D a) = e a := fun a => by
    by_cases h : a = 0
    · rw [h, Function.update_self, e0]
    · rw [Function.update_of_ne h, Quotient.out_eq]
  refine ⟨n, Function.update (fun a => (e a).out) 0 D, Function.update_self .., fun a a' ne h => ne (e.injective ?_), fun A => ?_⟩
  · rw [← hB, ← hB]
    exact Quotient.sound h
  · obtain ⟨a, ha⟩ := e.surjective (Quotient.mk s A)
    exact ⟨a, Quotient.exact (ha.symm.trans (hB a).symm)⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem j0_one {O : Subgroup Q} (o : IsOpen (O : Set Q)) {l : O →* Multiplicative ℤ_[p]} (cl : Continuous l) {c g : Q} (tf : ∀ n : ℕ, n ≠ 0 → c ^ n ≠ 1)
    (inj : ∀ y : O, g * y.1 * g⁻¹ ∈ Cyc c → l y = 1 → y = 1) : ∃ a, ∀ m ≥ a, ∃ y : O, g * y.1 * g⁻¹ ∈ Cyc c ∧ (l y).toAdd = p ^ m := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : Finite (Q ⧸ O) := O.quotient_finite_of_isOpen o
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O) Subgroup.FiniteIndex.index_ne_zero (g⁻¹ * c * g)
  have e0 : g * (g⁻¹ * c * g) ^ n * g⁻¹ = c ^ n := by
    rw [← conj_pow]
    congr 1
    group
  have m0 : g * (⟨_, hn⟩ : O).1 * g⁻¹ ∈ Cyc c := by
    rw [e0]
    exact Subgroup.le_topologicalClosure _ (pow_mem (Subgroup.mem_zpowers c) n)
  have v0 : (l ⟨_, hn⟩).toAdd ≠ 0 := fun h => tf n n0.ne' (by
    have t : (g⁻¹ * c * g) ^ n = 1 := congrArg Subtype.val (inj _ m0 h)
    rw [← e0, t]
    simp)
  have cS : IsClosed ((fun y : O => (l y).toAdd) '' {y : O | g * y.1 * g⁻¹ ∈ Cyc c}) :=
    (((Subgroup.isClosed_topologicalClosure (Subgroup.zpowers c)).preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)).isCompact.image (continuous_toAdd.comp cl)).isClosed
  have all : ∀ s : ℤ_[p], s * (l ⟨_, hn⟩).toAdd ∈ (fun y : O => (l y).toAdd) '' {y : O | g * y.1 * g⁻¹ ∈ Cyc c} := fun s =>
    PadicInt.denseRange_natCast.induction_on s (cS.preimage (continuous_mul_const _)) fun k => ⟨⟨_, hn⟩ ^ k, by
      change g * ((⟨_, hn⟩ : O) ^ k).1 * g⁻¹ ∈ Cyc c
      rw [Subgroup.coe_pow, ← conj_pow]
      exact pow_mem m0 k, by
      change (l ((⟨_, hn⟩ : O) ^ k)).toAdd = _
      rw [map_pow, toAdd_pow, nsmul_eq_mul]⟩
  obtain ⟨u, a, hv⟩ : ∃ (u : ℤ_[p]ˣ) (a : ℕ), (l ⟨_, hn⟩).toAdd = u * (p : ℤ_[p]) ^ a := ⟨_, _, PadicInt.unitCoeff_spec v0⟩
  refine ⟨a, fun m hm => ?_⟩
  obtain ⟨y, hy, e⟩ := all (↑u⁻¹ * (p : ℤ_[p]) ^ (m - a))
  exact ⟨y, hy, e.trans (by rw [hv, mul_mul_mul_comm, Units.inv_mul, one_mul, ← pow_add, Nat.sub_add_cancel hm])⟩
end
theorem surfaceGroup_pow_ne_one {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {c : Y.Q} (c1 : c ≠ 1) (n : ℕ) (n0 : n ≠ 0) : c ^ n ≠ 1 := fun h => by
  obtain ⟨-, -, m3, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (fun N o _ => Y.pro ⟨N, o⟩) (surfaceSystem_top_of_isProPSurfaceGroup Y.sf)
  obtain ⟨e, -, rfl, -, i⟩ := m3 c
  have := i c1 (show e (Multiplicative.ofAdd (n : ℤ_[p])) = e 1 by rw [map_one, ← h, ← map_pow, ← ofAdd_nsmul, nsmul_one])
  exact n0 (Nat.cast_eq_zero.1 (Multiplicative.ofAdd.injective this))
theorem j0_holds : J0 := by
  intro p _ Y k G _ good _ O o
  have : Finite (Y.Q ⧸ O) := O.quotient_finite_of_isOpen o
  refine ⟨fun l cl inj => ?_, fun D hD => ?_⟩
  · have h : ∀ x : Fin k × Y.Q ⧸ O, ∀ᶠ m in atTop, ∃ y : O, x.2.out * y.1 * x.2.out⁻¹ ∈ Cyc (G.c x.1) ∧ (l y).toAdd = p ^ m := fun x =>
      eventually_atTop.2 (j0_one o cl (surfaceGroup_pow_ne_one Y (good.2.1.1 x.1).1.1) (inj x.1 x.2.out))
    refine (eventually_all.2 h).mono fun m hm i g => ?_
    obtain ⟨y, hy, e⟩ := hm (i, (g : Y.Q ⧸ O))
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul O g
    have lt : l (t * y * t⁻¹) = l y := by rw [map_mul, map_mul, map_inv, mul_comm (l t), mul_inv_cancel_right]
    refine ⟨t * y * t⁻¹, ?_, by rw [lt, e]⟩
    change (g : Y.Q ⧸ O).out * y.1 * (g : Y.Q ⧸ O).out⁻¹ ∈ _ at hy
    rw [ht] at hy
    simpa [mul_assoc] using hy
  · let s : Setoid {A // A ∈ LayerVertexGroups G O} := (subgroupConjugateSetoid O).comap Subtype.val
    have : Finite (Quotient s) := Finite.of_surjective (fun x : Fin (G.r + 1) × Y.Q ⧸ O => Quotient.mk s ⟨_, x.1, x.2.out⁻¹, rfl⟩) (by
      rintro ⟨⟨_, v, g, rfl⟩⟩
      obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul O g⁻¹
      refine ⟨(v, (g⁻¹ : Y.Q)), Quotient.sound ⟨t⁻¹, O.inv_mem t.2, ?_⟩⟩
      change O ⊓ (G.D v).map (MulAut.conj ((g⁻¹ : Y.Q) : Y.Q ⧸ O).out⁻¹).toMonoidHom = _
      rw [map_conj_inf_map_conj (O.inv_mem t.2), ht, mul_inv_rev, inv_inv])
    obtain ⟨n, B, b0, b1, b2⟩ := j0_rep s ⟨D, hD⟩
    exact ⟨n, fun a => (B a).1, congrArg Subtype.val b0, fun a a' ne => ⟨(B a').2, fun q hq h => b1 a a' ne ⟨q, hq, h⟩⟩, fun A hA => b2 ⟨A, hA⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S

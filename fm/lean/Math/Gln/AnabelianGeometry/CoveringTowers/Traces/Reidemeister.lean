import Gln.AnabelianGeometry.CoveringTowers.Traces.Member

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Traces

namespace Traces

theorem exists_sum_eq_sum_orbits (K : Type) {Γ S : Type} [Field K] [CharZero K] [Group Γ] [Finite Γ]
    [Fintype S] (_ : MulAction Γ S) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → S), ∀ F : S → K, (∀ (x : Γ) t, F (x • t) = F t) →
      (Nat.card Γ : K)⁻¹ * ∑ t, F t = ∑ i, F (s i) / Nat.card (MulAction.stabilizer Γ (s i)) := by
  classical
  refine ⟨MulAction.orbitRel.Quotient Γ S, inferInstance, Quotient.out, fun F hF => ?_⟩
  rw [← (MulAction.selfEquivSigmaOrbits Γ S).symm.sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_card_nsmul (b := F ω.out) (by rintro ⟨_, x, rfl⟩ -; exact hF x _),
    Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, ← MulAction.index_stabilizer,
    ← (MulAction.stabilizer Γ ω.out).card_mul_index, Nat.cast_mul, nsmul_eq_mul]
  have : ((MulAction.stabilizer Γ ω.out).index : K) ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  field_simp

abbrev twistedConjugation {Γ : Type} [Group Γ] (φ : Γ →* Γ) : MulAction Γ Γ where
  smul x s := x * s * (φ x)⁻¹
  one_smul s := show 1 * s * (φ 1)⁻¹ = s by simp
  mul_smul x y s := show x * y * s * (φ (x * y))⁻¹ = x * (y * s * (φ y)⁻¹) * (φ x)⁻¹ by simp [mul_assoc]

variable {p : ℕ} [Fact p.Prime]

theorem IsClassFunction.exists_measure {E : Type} [Group E] {N U P : Subgroup E} [hN : N.Normal]
    [(N.subgroupOf U).FiniteIndex] {t : E → PadicAlgCl p} (ht : IsClassFunction N t) (hU : U ≤ P)
    (hd : ∀ e : E, ∃ a : ℤ_[p],
      t e = a • (Nat.card ↥(P.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : E ⧸ N)}) : PadicAlgCl p))
    {e : E} (he : e ∈ Subgroup.normalizer (U : Set E)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → U) (a : ι → ℤ_[p]), ∀ f : U → PadicAlgCl p,
      Periodic (N.subgroupOf U) f → (∀ y u : U, f (⟨e * y * e⁻¹, (he y).1 y.2⟩ * u * y⁻¹) = f u) →
        ∑ i, a i • f (x i) = average (PadicAlgCl p) (N.subgroupOf U) fun u => f u⁻¹ * t (u * e) := by
  have := Fintype.ofFinite (U ⧸ N.subgroupOf U)
  let c : U →* U := .mk' (fun y => ⟨e * y * e⁻¹, (he y).1 y.2⟩) fun _ _ => Subtype.ext (by simp)
  let φ := QuotientGroup.map (N.subgroupOf U) (N.subgroupOf U) c fun y hy => hN.conj_mem y.1 hy e
  let j := QuotientGroup.map (N.subgroupOf U) N U.subtype le_rfl
  have hj : Function.Injective j := (injective_iff_map_eq_one j).2 <| QuotientGroup.forall_mk.2 fun y hy =>
    (QuotientGroup.eq_one_iff y).2 ((QuotientGroup.eq_one_iff (N := N) y.1).1 hy)
  obtain ⟨ι, _, s, hs⟩ := exists_sum_eq_sum_orbits (PadicAlgCl p) (twistedConjugation φ)
  have key (u : U) : ∃ a : ℤ_[p], t (u * e) =
      a • (Nat.card (@MulAction.stabilizer _ _ _ (twistedConjugation φ) u) : PadicAlgCl p) := by
    obtain ⟨a, ha⟩ := hd (u * e)
    have hle : (@MulAction.stabilizer _ _ _ (twistedConjugation φ) u).map j ≤
        P.map (QuotientGroup.mk' N) ⊓ .centralizer {((u * e : E) : E ⧸ N)} := by
      rintro _ ⟨⟨y⟩, hy, rfl⟩
      refine ⟨⟨y, hU y.2, rfl⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
      have hy : (y.1 : E ⧸ N) * u.1 * ((e : E ⧸ N) * y.1 * (e : E ⧸ N)⁻¹)⁻¹ = u.1 := congrArg j hy
      change (y.1 : E ⧸ N) * (u.1 * e) = u.1 * e * y.1
      conv_rhs => rw [← hy]
      group
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
    refine ⟨a * m, ?_⟩
    rw [ha, hm, Subgroup.card_map_of_injective hj, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      Nat.cast_mul, mul_comm]
  choose a ha using key
  refine ⟨ι, ‹_›, fun i => (s i).out⁻¹, fun i => a (s i).out, fun f hf hc => ?_⟩
  have hF := hf.inv.mul (ht.periodic_mul U e)
  rw [average, finsum_eq_sum_of_fintype, smul_eq_mul, Subgroup.index, hs]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, QuotientGroup.out_eq', mul_smul_comm, ← smul_mul_assoc,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  refine QuotientGroup.forall_mk.2 fun y => QuotientGroup.forall_mk.2 fun u => ?_
  refine (hF.eq (y := y * u * (c y)⁻¹) (QuotientGroup.out_eq' _)).trans
    (.trans ?_ (hF.eq (x := u) (QuotientGroup.out_eq' _).symm))
  rw [← hc y u⁻¹, ← ht.conj y (u * e)]
  simp [c, mul_assoc]

end Traces

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {N U : Subgroup X.group} {e : X.group}

variable (ρ V) in
def Traces.negLefschetz (N : Subgroup X.group) (e : X.group) : PadicAlgCl p :=
  V N e - algebraMap ℤ_[p] _ (1 + ρ.multiplier (X.proj e))

namespace IsIntegralFamily

variable (hV : IsIntegralFamily ρ X V)
include hV

theorem isClassFunction_negLefschetz [N.Normal] (hN : IsOpenIn N X.kernel) :
    IsClassFunction N (negLefschetz ρ V N) where
  periodic n hn x := by
    simp [negLefschetz, (hV.isClassFunction hN).periodic n hn, show X.proj n = 1 from hN.le hn]
  comm a b := by
    simp only [negLefschetz, (hV.isClassFunction hN).comm a, map_mul, mul_comm (ρ.multiplier (X.proj a))]

theorem exists_negLefschetz_eq [N.Normal] (hN : IsOpenIn N X.kernel) (e : X.group) :
    ∃ a : ℤ_[p], negLefschetz ρ V N e = a • (Nat.card
      ↥(X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)}) : PadicAlgCl p) := by
  obtain ⟨a, ha⟩ := hV.congruence N hN e
  refine ⟨a, ?_⟩
  rw [negLefschetz, ha, ← PadicInt.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_sub,
    add_sub_cancel_left, map_mul, map_natCast, mul_comm, Algebra.smul_def]

open Classical in
theorem eigenspaceTrace_negLefschetz [N.Normal] (hU : U ≤ X.kernel) (hN : IsOpenIn N X.kernel)
    (hNU : N ≤ U) {χ : U →* PadicAlgCl p} (hNχ : N.subgroupOf U ≤ χ.ker) (e : X.group) :
    eigenspaceTrace (negLefschetz ρ V N) N χ e =
      V.member χ e - if χ = 1 then algebraMap ℤ_[p] _ (1 + ρ.multiplier (X.proj e)) else 0 := by
  have := finiteIndex_subgroupOf hN hU
  have h (u : U) : X.proj (u * e) = X.proj e := by rw [map_mul, show X.proj u = 1 from hU u.2, one_mul]
  simp only [hV.member_eq hU hN hNU hNχ, eigenspaceTrace_eq_average, negLefschetz, h, mul_sub,
    average_sub, ← average_mul, average_character hNχ, ite_mul, one_mul, zero_mul]

end IsIntegralFamily

theorem Traces.apply_twistedConj {χ : U →* PadicAlgCl p} (he : e ∈ characterStabilizer χ) (y u : U) :
    χ (⟨e * y * e⁻¹, (characterStabilizer_le_normalizer χ he y).1 y.2⟩ * u * y⁻¹) = χ u := by
  rw [map_mul, map_mul, (mem_characterStabilizer_iff.1 he).2, mul_right_comm, ← map_mul,
    mul_inv_cancel, map_one, one_mul]

theorem IsIntegralFamily.exists_interpolates (hV : IsIntegralFamily ρ X V) {U : Subgroup X.group}
    (hU : IsOpenIn U X.kernel) {e : X.group} (he : e ∈ Subgroup.normalizer (U : Set X.group)) :
    ∃ a : Iwasawa p (Layer U), V.Interpolates U e a ∧ V.member (1 : U →* PadicAlgCl p) e =
      algebraMap ℤ_[p] _ (1 + ρ.multiplier (X.proj e) + Iwasawa.augmentation p _ a) := by
  classical
  have : CompactSpace U := isCompact_iff_compactSpace.1 (hU.isClosed X.isClosed_kernel).isCompact
  obtain ⟨a, ha⟩ := Iwasawa.exists_eval_eq_of_forall
    (fun χ => e ∈ characterStabilizer (χ.comp (Layer.mk U).toMonoidHom))
    (fun χ => V.member (χ.comp (Layer.mk U).toMonoidHom) e -
      if χ.comp (Layer.mk U).toMonoidHom = 1 then algebraMap ℤ_[p] _ (1 + ρ.multiplier (X.proj e)) else 0)
    fun M => by
      have hN := ((IsOpenIn.map_subtype (Iwasawa.preimage (Layer.mk U) M).isOpen).trans hU).normalCore
      have := finiteIndex_subgroupOf hN hU.le
      obtain ⟨ι, _, x, a, h⟩ :=
        (hV.isClassFunction_negLefschetz hN).exists_measure hU.le (hV.exists_negLefschetz_eq hN) he
      refine ⟨∑ i, a i • Iwasawa.of p (Layer.mk U (x i)), fun χ hχ hM heχ => ?_⟩
      obtain ⟨hNU, hNχ⟩ := (le_map_ker_iff (χ := χ.comp (Layer.mk U).toMonoidHom)).1
        ((Subgroup.normalCore_le _).trans (Subgroup.map_mono (Subgroup.comap_mono hM)))
      simp only [map_sum, map_smul, Iwasawa.eval_of]
      exact (h _ (periodic_of_le_ker hNχ) (apply_twistedConj heχ)).trans
        (hV.eigenspaceTrace_negLefschetz hU.le hN hNU hNχ e)
  refine ⟨a, fun χ hχ hχ₁ heχ => ?_, ?_⟩
  · rw [ha χ hχ heχ, ite_eq_right (mt Layer.comp_mk_eq_one_iff.1 hχ₁), sub_zero]
  · rw [map_add, ← Iwasawa.eval_trivial (by simp), ha 1 _ (by simpa using he)]
    simp

end MainClauses.AnabelianReciprocity.Tower

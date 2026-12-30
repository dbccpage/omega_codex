import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.SurfaceGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FaithfulAction.Main

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up Quo Up_Cut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.Cv (surfSys_of_pre rel_nil_eq_prod_commutators SurfaceRelationSolutions card_surfaceRelationSolutions)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_rel_map)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem faithfulAction_of_openSubgroupIsSurfaceGroup (hT : OpenSubgroupIsSurfaceGroup) (hUp : Up_Cut) : FaithfulActionStatement p := by
  intro F _ _ _ _ _ _ g α β U F1 _ _ _ _ _ _ q h1 hP hU hN hq s hs
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  let A : Type := Multiplicative (ZMod p)
  have hA : Nat.card A = p := by simp [A]
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℕ, r = 2 * (g - 1) ∧ 2 ≤ r := ⟨_, rfl, by omega⟩
  have hR : ∀ W : Subgroup F, IsOpen (W : Set F) →
      Nat.card {χ : W →* A // IsLocallyConstant χ} = p ^ (W.index * r + 2) := fun W hW => by
    obtain ⟨α1, β1, k, -⟩ := hT F g α β W (by omega) hP hW
    rw [card_locallyConstant_homs_eq_pow_mul_pow k A, hA, ← pow_add, hr]
    congr 1
    ring
  let V : Subgroup F := (Subgroup.zpowers (s : F ⧸ U)).comap (QuotientGroup.mk' U)
  have hUV : U ≤ V := fun u hu => by
    rw [Subgroup.mem_comap, show QuotientGroup.mk' U u = 1 from (QuotientGroup.eq_one_iff u).2 hu]
    exact one_mem _
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hUV hU
  have hV : ∀ v ∈ V, ∃ i : ℤ, s ^ (-i) * v ∈ U := fun v ⟨i, hi⟩ => ⟨i, by
    rw [zpow_neg, ← QuotientGroup.eq, QuotientGroup.mk_zpow]
    exact hi⟩
  have hi : U.index = orderOf (s : F ⧸ U) * V.index := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective U), ← Nat.card_zpowers,
      Subgroup.card_mul_index]
    rfl
  have hm : ∀ i : ℤ, s ^ i ∈ U ↔ (orderOf (s : F ⧸ U) : ℤ) ∣ i := fun i => by
    rw [orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
  generalize orderOf (s : F ⧸ U) = m at hi hm
  have hsm : s ^ (m : ℤ) ∈ U := (hm _).2 dvd_rfl
  let C : Subgroup F :=
    { carrier := {t | ∀ u u' : U, (u' : F) = t * u * t⁻¹ → q u' = q u}
      one_mem' := fun u u' h => congrArg q (Subtype.ext (by simpa using h))
      mul_mem' := fun {a b} ha hb u u' h =>
        (ha ⟨_, hN.conj_mem _ u.2 b⟩ u' (by rw [h]; simp [mul_assoc])).trans (hb u _ rfl)
      inv_mem' := fun {a} ha u u' h => (ha u' u (by rw [h]; simp [mul_assoc])).symm }
  let H : Subgroup (U →* A) :=
    { carrier := {χ | IsLocallyConstant χ}
      one_mem' := IsLocallyConstant.const 1
      mul_mem' := fun ha hb => ha.mul hb
      inv_mem' := fun ha => ha.inv }
  have cU : Nat.card H = p ^ (U.index * r + 2) := hR U hU
  have cV := hR V hVo
  have : Finite {χ : V →* A // IsLocallyConstant χ} :=
    Nat.finite_of_card_ne_zero (cV ▸ pow_ne_zero _ hp.ne_zero)
  let δ : H × A →* A := MonoidHom.mk' (fun z => z.2 ^ (m : ℤ) * (z.1.1 ⟨_, hsm⟩)⁻¹) fun z w => by
    change (z.2 * w.2) ^ (m : ℤ) * (z.1.1 _ * w.1.1 _)⁻¹ = _
    rw [mul_zpow, mul_inv, mul_mul_mul_comm]
  have hsV : s ∈ V := Subgroup.mem_zpowers _
  choose ψ p1 p2 p3 using fun z : δ.ker => ProfiniteSurfaceGroupLocal.FaithfulAction.exists_isLocallyConstant_hom_extend_with_value hU s z.1.1.1 z.1.1.2 z.1.2
    (fun j u u' h => by
      obtain ⟨t, -, ht⟩ := ((hUp p F U hU).2 F1 q hq).2.2.1 A z.1.1.1 (IsPGroup.of_card (n := 1) (by rw [hA, pow_one]))
        z.1.1.2
      rw [← ht, ← ht, C.zpow_mem (show s ∈ C from hs) j u u' h])
    (fun i h => by
      obtain ⟨t, rfl⟩ := (hm i).1 h
      rw [show (⟨_, h⟩ : U) = ⟨_, hsm⟩ ^ t from Subtype.ext (zpow_mul s m t), map_zpow, zpow_mul,
        mul_inv_eq_one.1 (show z.1.2 ^ (m : ℤ) * (z.1.1.1 ⟨_, hsm⟩)⁻¹ = 1 from z.2)]) V hV
  have k1 : Nat.card δ.ker ≤ p ^ (V.index * r + 2) := by
    rw [← cV]
    refine Nat.card_le_card_of_injective (fun z => (⟨ψ z, p1 z⟩ : {χ : V →* A // IsLocallyConstant χ})) fun z w h => ?_
    have h' : ψ z = ψ w := congrArg Subtype.val h
    refine Subtype.ext (Prod.ext (Subtype.ext (MonoidHom.ext fun u => ?_)) ?_)
    · rw [← p2 z ⟨u, hUV u.2⟩ u rfl, ← p2 w ⟨u, hUV u.2⟩ u rfl, h']
    · rw [← p3 z ⟨s, hsV⟩ rfl, ← p3 w ⟨s, hsV⟩ rfl, h']
  have k2 := δ.ker.card_mul_index
  rw [Subgroup.index_ker, Nat.card_prod, cU, hA] at k2
  have k3 : Nat.card δ.range ≤ p := (Subgroup.card_le_card_group δ.range).trans hA.le
  have k4 : p ^ (U.index * r + 2) ≤ p ^ (V.index * r + 2) :=
    Nat.le_of_mul_le_mul_right (k2 ▸ Nat.mul_le_mul k1 k3) hp.pos
  have k5 := (Nat.pow_le_pow_iff_right hp.one_lt).1 k4
  have k6 : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  rw [hi] at k5 k6
  have k7 : m = 1 := by
    have a1 : 0 < m := Nat.pos_of_mul_pos_right k6
    have a2 : 0 < V.index * r := Nat.mul_pos (Nat.pos_of_mul_pos_left k6) (by omega)
    rw [mul_assoc] at k5
    nlinarith
  simpa using (hm 1).2 (by simp [k7])


end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂

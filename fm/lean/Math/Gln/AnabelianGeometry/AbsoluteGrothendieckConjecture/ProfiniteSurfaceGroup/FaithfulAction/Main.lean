import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FaithfulAction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isLocallyConstant_hom_extend_with_value {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {U : Subgroup F} [U.Normal]
    (hU : IsOpen (U : Set F)) (s : F) {A : Type} [CommGroup A] (χ : U →* A) (hχ : IsLocallyConstant χ) (a : A)
    (h1 : ∀ (j : ℤ) (u u' : U), (u' : F) = s ^ j * u * (s ^ j)⁻¹ → χ u' = χ u)
    (h2 : ∀ (i : ℤ) (h : s ^ i ∈ U), χ ⟨_, h⟩ = a ^ i) (V : Subgroup F) (hV : ∀ v ∈ V, ∃ i : ℤ, s ^ (-i) * v ∈ U) :
    ∃ ψ : V →* A, IsLocallyConstant ψ ∧ (∀ (v : V) (u : U), (v : F) = u → ψ v = χ u) ∧
      ∀ v : V, (v : F) = s → ψ v = a := by
  choose i hi using fun v : V => hV v v.2
  have sp : ∀ (v : V) (j : ℤ) (h : s ^ (-j) * v ∈ U), a ^ i v * χ ⟨_, hi v⟩ = a ^ j * χ ⟨_, h⟩ := fun v j h => by
    have k : s ^ (i v - j) ∈ U := by
      have := U.mul_mem h (U.inv_mem (hi v))
      rwa [show s ^ (-j) * v * (s ^ (-i v) * v)⁻¹ = s ^ (i v - j) by group] at this
    rw [show (⟨_, h⟩ : U) = ⟨_, k⟩ * ⟨_, hi v⟩ from Subtype.ext (by
      change s ^ (-j) * v = s ^ (i v - j) * (s ^ (-i v) * v)
      group), map_mul, h2, ← mul_assoc, ← zpow_add, add_sub_cancel]
  let ψ : V →* A := MonoidHom.mk' (fun v => a ^ i v * χ ⟨_, hi v⟩) fun v w => by
    have k : s ^ (-i w) * (s ^ (-i v) * v) * (s ^ (-i w))⁻¹ ∈ U := Subgroup.Normal.conj_mem inferInstance _ (hi v) _
    have e : s ^ (-(i v + i w)) * ((v * w : V) : F) =
        s ^ (-i w) * (s ^ (-i v) * v) * (s ^ (-i w))⁻¹ * (s ^ (-i w) * w) := by
      rw [Subgroup.coe_mul]; group
    rw [sp (v * w) (i v + i w) (e ▸ U.mul_mem k (hi w)),
      show (⟨_, e ▸ U.mul_mem k (hi w)⟩ : U) = ⟨_, k⟩ * ⟨_, hi w⟩ from Subtype.ext e, map_mul,
      h1 (-i w) ⟨_, hi v⟩ ⟨_, k⟩ rfl, zpow_add, mul_mul_mul_comm]
  have r : ∀ (v : V) (u : U), (v : F) = u → ψ v = χ u := fun v u h => by
    have k : s ^ (-(0 : ℤ)) * v ∈ U := by simp [h]
    refine (sp v 0 k).trans ?_
    rw [zpow_zero, one_mul]
    exact congrArg χ (Subtype.ext (by simp [h]))
  refine ⟨ψ, CurveSurfaceGroup.isLocallyConstant_of_eq_one_on_open ψ (Subtype.val ⁻¹' (Subtype.val '' {u : U | χ u = 1}))
    ((hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hχ.isOpen_fiber 1)).preimage continuous_subtype_val)
    ⟨1, map_one χ, rfl⟩ fun v ⟨u, hu, h⟩ => (r v u h.symm).trans hu, r, fun v h => ?_⟩
  have k : s ^ (-(1 : ℤ)) * v ∈ U := by simp [h]
  refine (sp v 1 k).trans ?_
  rw [show (⟨_, k⟩ : U) = 1 from Subtype.ext (by simp [h]), map_one, mul_one, zpow_one]

theorem faithfulActionStatement_of_intermediate (hF : Fr_Cut) (hUp : Up_Cut) (hR : Rank_Cut) : FaithfulActionStatement p := by
  intro F _ _ _ _ _ _ g n α β x U F1 _ _ _ _ _ _ q h1 h3 hP hU hN hq s hs
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have hfr := hF F g n α β x h1 hP
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℕ, 2 * g + n - 1 = r + 1 ∧ 1 ≤ r := ⟨2 * g + n - 2, by omega, by omega⟩
  rw [hr] at hfr
  obtain ⟨e, he⟩ := hfr
  let A : Type := Multiplicative (ZMod p)
  have hA : Nat.card A = p := by simp [A]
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
  have cU : Nat.card H = p ^ (U.index * r + 1) := (hR p F r e U F1 q he hU hq).2
  obtain ⟨F2, _, _, _, _, _, _, q2, hq2⟩ := (hUp p F V hVo).1
  have cV := (hR p F r e V F2 q2 he hVo hq2).2
  have : Finite {χ : V →* A // IsLocallyConstant χ} :=
    Nat.finite_of_card_ne_zero (cV ▸ pow_ne_zero _ hp.ne_zero)
  let δ : H × A →* A := MonoidHom.mk' (fun z => z.2 ^ (m : ℤ) * (z.1.1 ⟨_, hsm⟩)⁻¹) fun z w => by
    change (z.2 * w.2) ^ (m : ℤ) * (z.1.1 _ * w.1.1 _)⁻¹ = _
    rw [mul_zpow, mul_inv, mul_mul_mul_comm]
  have hsV : s ∈ V := Subgroup.mem_zpowers _
  choose ψ p1 p2 p3 using fun z : δ.ker => exists_isLocallyConstant_hom_extend_with_value hU s z.1.1.1 z.1.1.2 z.1.2
    (fun j u u' h => by
      obtain ⟨t, -, ht⟩ := ((hUp p F U hU).2 F1 q hq).2.2.1 A z.1.1.1 (IsPGroup.of_card (n := 1) (by rw [hA, pow_one]))
        z.1.1.2
      rw [← ht, ← ht, C.zpow_mem (show s ∈ C from hs) j u u' h])
    (fun i h => by
      obtain ⟨t, rfl⟩ := (hm i).1 h
      rw [show (⟨_, h⟩ : U) = ⟨_, hsm⟩ ^ t from Subtype.ext (zpow_mul s m t), map_zpow, zpow_mul,
        mul_inv_eq_one.1 (show z.1.2 ^ (m : ℤ) * (z.1.1.1 ⟨_, hsm⟩)⁻¹ = 1 from z.2)]) V hV
  have k1 : Nat.card δ.ker ≤ p ^ (V.index * r + 1) := by
    rw [← cV]
    refine Nat.card_le_card_of_injective (fun z => (⟨ψ z, p1 z⟩ : {χ : V →* A // IsLocallyConstant χ})) fun z w h => ?_
    have h' : ψ z = ψ w := congrArg Subtype.val h
    refine Subtype.ext (Prod.ext (Subtype.ext (MonoidHom.ext fun u => ?_)) ?_)
    · rw [← p2 z ⟨u, hUV u.2⟩ u rfl, ← p2 w ⟨u, hUV u.2⟩ u rfl, h']
    · rw [← p3 z ⟨s, hsV⟩ rfl, ← p3 w ⟨s, hsV⟩ rfl, h']
  have k2 := δ.ker.card_mul_index
  rw [Subgroup.index_ker, Nat.card_prod, cU, hA] at k2
  have k3 : Nat.card δ.range ≤ p := (Subgroup.card_le_card_group δ.range).trans hA.le
  have k4 : p ^ (U.index * r + 1) ≤ p ^ (V.index * r + 1) :=
    Nat.le_of_mul_le_mul_right (k2 ▸ Nat.mul_le_mul k1 k3) hp.pos
  have k5 := (Nat.pow_le_pow_iff_right hp.one_lt).1 k4
  have k6 : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  rw [hi] at k5 k6
  have k7 : m = 1 := by
    have a1 : 0 < m := Nat.pos_of_mul_pos_right k6
    have a2 : 0 < V.index * r := Nat.mul_pos (Nat.pos_of_mul_pos_left k6) hr1
    rw [mul_assoc] at k5
    nlinarith
  simpa using (hm 1).2 (by simp [k7])

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FaithfulAction

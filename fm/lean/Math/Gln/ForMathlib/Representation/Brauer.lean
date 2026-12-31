import Gln.ForMathlib.Representation.Character
later_mathlib

open Finset Module MulAction Subgroup
open scoped BigOperators Classical Pointwise

variable {G : Type*} [Group G]

section Burnside

variable [Fintype G]

noncomputable def Subgroup.mark (T U : Subgroup G) : ℤ :=
  Nat.card {x : G ⧸ T | U ≤ stabilizer G x}

theorem Subgroup.card_mul_mark (T U : Subgroup G) :
    Nat.card T * T.mark U = #{x : G | U ≤ MulAut.conj x • T} := by
  have conjugate (x : G) : stabilizer G (x : G ⧸ T) = MulAut.conj x • T := by
    simpa using! stabilizer_smul_eq_stabilizer_map_conj x ((1 : G) : G ⧸ T)
  rw [mark, ← Nat.cast_mul, ← QuotientGroup.card_preimage_mk]
  simp [conjugate, Fintype.card_subtype]

theorem Subgroup.mark_zpowers (T : Subgroup G) (g : G) :
    T.mark (zpowers g) = T.inducedClassFun 1 g := by
  have count := congrArg (Int.cast (R := ℂ)) (T.card_mul_mark (zpowers g))
  rw [inducedClassFun, eq_inv_mul_iff_mul_eq₀ (by simp)]
  simpa [mem_pointwise_smul_iff_inv_smul_mem] using count

structure DressCongruences (f : Subgroup G → ℤ) : Prop where
  conj_eq (x : G) (U : Subgroup G) : f (MulAut.conj x • U) = f U
  dvd_sum (U : Subgroup G) :
    (Nat.card (normalizer (U : Set G)) : ℤ) ∣ ∑ n : normalizer (U : Set G), f (U ⊔ zpowers n)

theorem Subgroup.dressCongruences_mark (T : Subgroup G) : DressCongruences T.mark := by
  have fixes (x : G) (U : Subgroup G) (y : G ⧸ T) :
      U ≤ stabilizer G y ↔ MulAut.conj x • U ≤ stabilizer G (x • y) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact pointwise_smul_le_pointwise_smul_iff.symm
  refine ⟨fun x U => ?_, fun U => ?_⟩
  · exact congrArg Nat.cast (Nat.card_congr ((toPerm x).subtypeEquiv (fixes x U))).symm
  let N := normalizer (U : Set G)
  let X : SubMulAction N (G ⧸ T) := ⟨{y | U ≤ stabilizer G y}, fun n y mem =>
    (mem_normalizer_iff_map_conj_eq.1 n.2).ge.trans ((fixes n U y).1 mem)⟩
  have mark_eq (n : N) : T.mark (U ⊔ zpowers n) = Fintype.card (fixedBy X n) := by
    rw [mark, ← Nat.card_eq_fintype_card, ← Nat.card_image_of_injective Subtype.val_injective]
    congr! 3
    ext y
    simp [show y ∈ X ↔ U ≤ stabilizer G y from .rfl, and_comm, Subtype.ext_iff, Subgroup.smul_def]
  rw [sum_congr rfl fun n _ => mark_eq n, Nat.card_eq_fintype_card]
  exact_mod_cast Dvd.intro_left _ (sum_card_fixedBy_eq_card_orbits_mul_card_group N X).symm

variable {f : Subgroup G → ℤ} (hf : DressCongruences f)
include hf

theorem DressCongruences.mark_dvd {T : Subgroup G} (vanishes : ∀ U > T, f U = 0) :
    T.mark T ∣ f T := by
  let N := normalizer (T : Set G)
  have index : T.mark T = (T.subgroupOf N).index := congrArg _ <| Nat.card_congr <|
    (Equiv.subtypeEquivRight fun _ => by simp [SetLike.le_def]).trans
      (Sylow.fixedPointsMulLeftCosetsEquivQuotient T)
  have term (n : G) : f (T ⊔ zpowers n) = if n ∈ T then f T else 0 := by
    split_ifs with mem
    · rw [sup_of_le_left (zpowers_le.2 mem)]
    · exact vanishes _ (by simpa)
  refine Int.dvd_of_mul_dvd_mul_left (a := Nat.card (T.subgroupOf N)) (by simp) ?_
  calc Nat.card (T.subgroupOf N) * T.mark T = Nat.card N := by
        rw [index, ← Nat.cast_mul, card_mul_index]
    _ ∣ ∑ n : N, f (T ⊔ zpowers n) := hf.dvd_sum T
    _ = Nat.card (T.subgroupOf N) * f T := by
        simp [term, sum_ite, Fintype.card_subtype, mem_subgroupOf]

theorem DressCongruences.mem_closure_mark {S : Set (Subgroup G)} (lower : IsLowerSet S)
    (support : ∀ U ∉ S, f U = 0) : f ∈ AddSubgroup.closure (mark '' S) := by
  induction S using WellFoundedLT.induction generalizing f with | ind S ih =>
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · simpa [funext_iff] using support
  obtain ⟨T, maximal⟩ := S.toFinite.exists_maximal nonempty
  let m := f T / T.mark T
  have top : m * T.mark T = f T :=
    Int.ediv_mul_cancel (hf.mark_dvd fun U lt => support U (maximal.not_prop_of_gt lt))
  have congruences : DressCongruences (f - m • T.mark) :=
    ⟨by simp [hf.conj_eq, T.dressCongruences_mark.conj_eq], fun U => by
      simpa [← mul_sum] using (hf.dvd_sum U).sub ((T.dressCongruences_mark.dvd_sum U).mul_left m)⟩
  have outside (U) (notMem : U ∉ S) : m * T.mark U = 0 := by
    by_cases zero : f T = 0
    · simp [m, zero]
    have not_le (x : G) : ¬U ≤ MulAut.conj x • T := fun le =>
      zero (by rw [← hf.conj_eq x, support _ (mt (lower le) notMem)])
    exact mul_eq_zero_of_right m (by simpa [not_le] using T.card_mul_mark U)
  have vanishes (U) (notMem : U ∉ S \ {T}) : f U - m * T.mark U = 0 := by grind
  have rest : f - m • T.mark ∈ AddSubgroup.closure (mark '' (S \ {T})) :=
    ih _ (by simpa using maximal.1) congruences (lower.erase fun _ => maximal.eq_of_ge) vanishes
  simpa using add_mem (AddSubgroup.closure_mono (Set.image_mono Set.sdiff_subset) rest)
    (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ maximal.1)) m)

end Burnside

variable {Z : Subgroup ℂˣ}

theorem Subgroup.exists_inducedClassFun_eq_expect_of_injOn [Fintype G] [Fintype Z]
    {T : Subgroup (G × Z)} (graph : Set.InjOn Prod.fst (T : Set (G × Z))) :
    ∃ (H : Subgroup G) (ψ : H →* ℂˣ),
      ∀ g, H.inducedClassFun (ψ ·) g = 𝔼 z : Z, T.inducedClassFun 1 (g, z) * (z.1 : ℂ) := by
  let H := ((MonoidHom.fst G Z).comp T.subtype).range
  let e : T ≃* H := MonoidHom.ofInjective graph.injective
  let ψ : H →* Z := (MonoidHom.snd G Z).comp (T.subtype.comp e.symm)
  have graph_eq (t : T) : ((e t).1, ψ (e t)) = t.1 := Prod.ext rfl (by simp [ψ])
  have mem_iff (g : G) (z : Z) : (g, z) ∈ T ↔ ∃ h : g ∈ H, ψ ⟨g, h⟩ = z := by
    constructor
    · exact fun mem => ⟨_, congrArg Prod.snd (graph_eq ⟨_, mem⟩)⟩
    · rintro ⟨⟨t, rfl⟩, rfl⟩
      exact (graph_eq t).symm.subst t.2
  have permutation (g : G) (z : Z) : T.inducedClassFun 1 (g, z) =
      Fintype.card Z / Nat.card T * #{x : G | (x⁻¹ * g * x, z) ∈ T} := by
    rw [inducedClassFun, Fintype.sum_prod_type]
    simp [sum_ite, field]
  refine ⟨H, Z.subtype.comp ψ, fun g => ?_⟩
  calc H.inducedClassFun _ g
      = (Nat.card T : ℂ)⁻¹ * ∑ x : G, ∑ z : Z, if (x⁻¹ * g * x, z) ∈ T then (z.1 : ℂ) else 0 := by
        rw [inducedClassFun, Nat.card_congr e.toEquiv]
        congr! 2 with x
        by_cases h : x⁻¹ * g * x ∈ H <;> simp [mem_iff, h]
    _ = _ := by
        rw [sum_comm]
        simp [permutation, sum_ite, Fintype.expect_eq_sum_div_card, mul_assoc (_ / _ : ℂ),
          ← mul_sum, field]

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable (Z) in
noncomputable def twist : Representation ℂ (G × Z) V where
  toFun γ := (γ.2.1 : ℂ)⁻¹ • ρ γ.1
  map_one' := by simp
  map_mul' γ δ := by simp [smul_smul]

theorem fixedSpace_twist_zpowers (g : G) (z : Z) :
    (ρ.twist Z).fixedSpace (zpowers (g, z)) = End.eigenspace (ρ g) z.1 := by
  ext v
  rw [mem_fixedSpace, zpowers_le]
  simp [twist, inv_smul_eq_iff₀]

theorem injOn_fst_of_fixedSpace_ne_bot {T : Subgroup (G × Z)}
    (ne_bot : (ρ.twist Z).fixedSpace T ≠ ⊥) : Set.InjOn Prod.fst (T : Set (G × Z)) := by
  obtain ⟨v, fixed, ne_zero⟩ := (Submodule.ne_bot_iff _).1 ne_bot
  have acts {g z} (mem : (g, z) ∈ T) : ρ g v = (z.1 : ℂ) • v := by
    simpa [twist, inv_smul_eq_iff₀] using fixed ⟨_, mem⟩
  rintro ⟨g, z⟩ hz ⟨_, w⟩ hw ⟨⟩
  simpa [Units.val_inj] using smul_left_injective ℂ ne_zero ((acts hz).symm.trans (acts hw))

variable [Fintype G] [FiniteDimensional ℂ V]

theorem dressCongruences_finrank_fixedSpace {m : ℕ} [NeZero m] [Fintype (rootsOfUnity m ℂ)]
    (order : ∀ g, ρ g ^ m = 1) :
    DressCongruences fun T =>
      Fintype.card (rootsOfUnity m ℂ) * finrank ℂ ((ρ.twist (rootsOfUnity m ℂ)).fixedSpace T) := by
  let μ := rootsOfUnity m ℂ
  refine ⟨fun x T => by rw [finrank_fixedSpace_conj], fun T => ?_⟩
  let N := normalizer (T : Set (G × μ))
  let W := (ρ.twist μ).fixedSpace T
  let d (γ : G × μ) : ℤ := finrank ℂ ((ρ.twist μ).fixedSpace (T ⊔ zpowers γ))
  have eigenspaces (n : N) : ∑ z : μ, d (n.1 * (1, z)) = finrank ℂ W := by
    obtain ⟨⟨g, w⟩, mem⟩ := n
    have stable (v) (hv : v ∈ W) : ρ g v ∈ W := (Submodule.smul_mem_iff _ (by simp)).1
      ((ρ.twist μ).apply_mem_fixedSpace (mem_normalizer_iff_map_conj_eq.1 mem) v hv)
    rw [← End.sum_finrank_inf_eigenspace (order g) stable, Nat.cast_sum]
    refine Fintype.sum_equiv (.mulLeft w) _ _ fun z => ?_
    unfold d
    rw [Prod.mk_mul_mk, mul_one, fixedSpace_sup, fixedSpace_twist_zpowers]
    rfl
  have translate (z : μ) : ∑ n : N, d (n.1 * (1, z)) = ∑ n : N, d n.1 :=
    have central : (1, z) ∈ N := center_le_normalizer _ (by simp [mem_center_iff, mul_comm])
    Fintype.sum_equiv (.mulRight ⟨_, central⟩) _ _ fun n => by simp
  use finrank ℂ W
  calc ∑ n : N, Fintype.card μ * d n.1
    _ = ∑ z : μ, ∑ n : N, d (n.1 * (1, z)) := by simp [translate, mul_sum]
    _ = Nat.card N * finrank ℂ W := by
        rw [sum_comm]
        simp [eigenspaces]

theorem brauer_induction : ρ.character ∈
    AddSubgroup.closure {χ | ∃ (H : Subgroup G) (ψ : H →* ℂˣ), H.inducedClassFun (ψ ·) = χ} := by
  have order (g : G) : ρ g ^ Nat.card G = 1 := by simp [← map_pow]
  let μ := rootsOfUnity (Nat.card G) ℂ
  have := Fintype.ofFinite μ
  let f (T : Subgroup (G × μ)) : ℤ := Fintype.card μ * finrank ℂ ((ρ.twist μ).fixedSpace T)
  have combination : f ∈ AddSubgroup.closure (mark '' {T | Set.InjOn Prod.fst (T : Set (G × μ))}) :=
    (ρ.dressCongruences_finrank_fixedSpace order).mem_closure_mark
      (fun _ _ le graph => graph.mono le)
      fun T not_graph => by simpa using mt ρ.injOn_fst_of_fixedSpace_ne_bot not_graph
  let mean : (Subgroup (G × μ) → ℤ) →+ G → ℂ :=
    .mk' (fun f g => 𝔼 z : μ, f (zpowers (g, z)) * (z.1 : ℂ)) fun _ _ => funext fun g => by
      simp [add_mul, expect_add_distrib]
  have character : ρ.character = mean f := funext fun g => by
    have dimension (z : μ) :
        f (zpowers (g, z)) = Fintype.card μ * finrank ℂ (End.eigenspace (ρ g) z.1) := by
      rw [← fixedSpace_twist_zpowers]
    simpa [mean, dimension, mul_assoc, ← mul_expect] using!
      End.trace_eq_sum_finrank_eigenspace (order g)
  rw [character, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ combination
  rintro _ ⟨T, graph, rfl⟩
  obtain ⟨H, ψ, induced⟩ := exists_inducedClassFun_eq_expect_of_injOn graph
  exact AddSubgroup.subset_closure ⟨H, ψ, funext fun g => by simp [mean, mark_zpowers, induced]⟩

end Representation

import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part09
import Mathlib.Algebra.Group.MinimalAxioms
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

@[ext] structure wreathPair (Q M : Type) where
  q : Q
  c : Q → M

instance wreathPair_instMul {Q M : Type} [Group Q] [AddCommGroup M] : Mul (wreathPair Q M) :=
  ⟨fun u w => ⟨u.q * w.q, fun b => w.c b + u.c (w.q * b)⟩⟩
instance wreathPair_one {Q M : Type} [Group Q] [AddCommGroup M] : One (wreathPair Q M) :=
  ⟨⟨1, fun _ => 0⟩⟩
instance wreathPair_instInv {Q M : Type} [Group Q] [AddCommGroup M] : Inv (wreathPair Q M) :=
  ⟨fun u => ⟨u.q⁻¹, fun b => - u.c (u.q⁻¹ * b)⟩⟩
instance wreathPair_instGroup {Q M : Type} [Group Q] [AddCommGroup M] : Group (wreathPair Q M) :=
  Group.ofLeftAxioms
    (fun u v w => wreathPair.ext (mul_assoc u.q v.q w.q) (funext fun b => by
      show w.c b + (v.c (w.q * b) + u.c (v.q * (w.q * b))) = w.c b + v.c (w.q * b) + u.c (v.q * w.q * b)
      rw [add_assoc, mul_assoc]))
    (fun u => wreathPair.ext (one_mul u.q) (funext fun b => add_zero (u.c b)))
    (fun u => wreathPair.ext (inv_mul_cancel u.q) (funext fun b => by
      show u.c b + - u.c (u.q⁻¹ * (u.q * b)) = 0
      rw [inv_mul_cancel_left, add_neg_cancel]))
instance finite_wreathPair {Q M : Type} [Finite Q] [Finite M] : Finite (wreathPair Q M) :=
  Finite.of_injective (fun u : wreathPair Q M => (u.q, u.c)) fun _ _ h =>
    wreathPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem hm_of_le_of_map_mul_of_ker_le {G A B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A] [Group B]
    {H K : Subgroup G} (hK : K ≤ H) {χ : G → A} (hχ : IsContinuousHomOn₂ H χ) {θ : G → B}
    (hm : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a * θ b) (h1 : ∀ a ∈ K, χ a = 1 → θ a = 1) : IsContinuousHomOn₂ K θ := by
  refine ⟨hm, ?_⟩
  let φ : K →* B := MonoidHom.mk' (fun x => θ x) fun a b => hm a a.2 b b.2
  have hc : Continuous (fun x : K => (⟨x.1, hK x.2⟩ : H)) := continuous_subtype_val.subtype_mk _
  have ho := hχ.2.preimage hc
  have e : χ 1 = 1 := by
    have := hχ.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.mp this.symm)
  exact φ.ker.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (ho.mem_nhds e) fun x hx => h1 x x.2 hx)

theorem cj_conj_of_mem {G : Type} [Group G] {H : Subgroup G} {a s h : G} (hh : h ∈ H) (ha : IsConjugateIn H a s) :
    IsConjugateIn H (h * a * h⁻¹) s := by
  obtain ⟨g, hg, rfl⟩ := ha
  exact ⟨h * g, H.mul_mem hh hg, by group⟩

theorem sum_subgroup_mul_left {Q M : Type} [Group Q] [AddCommGroup M] (L : Subgroup Q) [Fintype L] (f : Q → M) {w : Q}
    (hw : w ∈ L) : ∑ b : L, f (w * b) = ∑ b : L, f b :=
  Equiv.sum_comp (Equiv.mulLeft (⟨w, hw⟩ : L)) (fun b : L => f b)

theorem A1w (G : ProfiniteGrp.{0}) (J : Type) [Fintype J] (P Th Γ : Subgroup G) (y : J → G) (j0 : J) (ys : G)
    (W : OpenNormalSubgroup G) (N : ℕ) (hB : Base P Th Γ y) (hs : SubgroupGeneratorCondition P Th y j0 ys) (hN : 0 < N) :
    ∃ θ : G → MultiplicativeZMod N, IsContinuousHomOn₂ (Th ⊓ P) θ ∧ ∀ j z, SubgroupGeneratorCondition P Th y j z →
      θ z = if IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) z ys then
        Multiplicative.ofAdd ((W.toSubgroup.relIndex (Th ⊓ P) : ℕ) : ZMod N) else 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Finite (G ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen'
  obtain ⟨k, hk⟩ : ∃ k : G →* G ⧸ W.toSubgroup, k.ker = W.toSubgroup :=
    ⟨QuotientGroup.mk' _, QuotientGroup.ker_mk' _⟩
  have hk1 : ∀ x, k x = 1 ↔ x ∈ W.toSubgroup := fun x => SetLike.ext_iff.1 hk x
  obtain ⟨χ, hχ, hy⟩ := hB.fr.2 (wreathPair (G ⧸ W.toSubgroup) (ZMod N)) fun j =>
    ⟨k (y j), fun b => if j = j0 ∧ ∃ p ∈ P, k p = b ∧ IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) (p⁻¹ * y j * p) ys
      then 1 else 0⟩
  have hq : ∀ u ∈ P, (χ u).q = k u := by
    refine hm_eqOn_cl_of_eqOn hB.fr.1 (f := fun u => (χ u).q) (g := fun u => k u)
      (hm_of_le_of_map_mul_of_ker_le le_rfl hχ (fun a ha b hb => by rw [hχ.1 a ha b hb]; rfl)
        (fun a _ h => by rw [h]; rfl)) ⟨fun a _ b _ => map_mul k a b, ?_⟩ ?_
    · simp only [hk1]
      exact W.isOpen'.preimage continuous_subtype_val
    · rintro _ ⟨j, rfl⟩
      rw [hy]
  have hc : ∀ u ∈ P, ∀ w ∈ P, ∀ b, (χ (u * w)).c b = (χ w).c b + (χ u).c (k w * b) := by
    intro u hu w hw b
    rw [hχ.1 u hu w hw, ← hq w hw]; rfl
  let _ : Fintype ((Th ⊓ P).map k) := Fintype.ofFinite _
  refine ⟨fun u => Multiplicative.ofAdd (∑ b : (Th ⊓ P).map k, (χ u).c b),
    hm_of_le_of_map_mul_of_ker_le inf_le_right hχ ?_ ?_, ?_⟩
  · intro u hu w hw
    rw [← ofAdd_add]
    simp only [hc u hu.2 w hw.2]
    rw [Finset.sum_add_distrib, sum_subgroup_mul_left _ (χ u).c (Subgroup.mem_map_of_mem k hw), add_comm]
  · intro u _ h
    rw [h]
    exact congrArg Multiplicative.ofAdd (Finset.sum_eq_zero fun _ _ => rfl)
  · intro j z hz
    have hzm := hB.mem_inf_of_subgroupGeneratorCondition hz
    have hjj := hB.index_eq_of_cj_sup_inf W.toSubgroup hs hz
    obtain ⟨g, hg, hzg⟩ := hz.2
    have hyP := Fr_mem hB.fr j
    have e : z * g = g * y j := by rw [hzg]; group
    have h1 : ∀ b, (χ g).c ((k g)⁻¹ * b) + (χ z).c b
        = (χ (y j)).c ((k g)⁻¹ * b) + (χ g).c ((k g)⁻¹ * (k z * b)) := by
      intro b
      have a1 := hc z hzm.2 g hg ((k g)⁻¹ * b)
      have a2 := hc g hg (y j) hyP ((k g)⁻¹ * b)
      have a3 : k (y j) * ((k g)⁻¹ * b) = (k g)⁻¹ * (k z * b) := by
        rw [hzg, map_mul, map_mul, map_inv]; group
      rw [e, mul_inv_cancel_left] at a1
      rw [← a1, a2, a3]
    have h2 : ∑ b : (Th ⊓ P).map k, (χ z).c b = ∑ b : (Th ⊓ P).map k, (χ (y j)).c ((k g)⁻¹ * b) := by
      have := Finset.sum_congr (rfl : (Finset.univ : Finset ((Th ⊓ P).map k)) = _) fun b _ => h1 b
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_subgroup_mul_left _ (fun b => (χ g).c ((k g)⁻¹ * b)) (Subgroup.mem_map_of_mem k hzm), add_comm] at this
      exact add_right_cancel this
    have h3 : ∀ b : (Th ⊓ P).map k, (χ (y j)).c ((k g)⁻¹ * b)
        = if IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) z ys then 1 else 0 := by
      rintro ⟨_, l, hl, rfl⟩
      rw [hy]
      have hlT : l ∈ Th ⊔ (P ⊓ W.toSubgroup) := Subgroup.mem_sup_left hl.1
      refine if_congr ⟨?_, fun h => ⟨hjj h, g⁻¹ * l, P.mul_mem (P.inv_mem hg) hl.2, by
        rw [map_mul, map_inv], ?_⟩⟩ rfl rfl
      · rintro ⟨-, p, hp, hkp, h⟩
        have hw : l⁻¹ * g * p ∈ Th ⊔ (P ⊓ W.toSubgroup) := Subgroup.mem_sup_right
          ⟨P.mul_mem (P.mul_mem (P.inv_mem hl.2) hg) hp, (hk1 _).1 (by
            rw [map_mul, map_mul, map_inv, hkp]; group)⟩
        have := cj_conj_of_mem (Subgroup.mul_mem _ hlT hw) h
        convert this using 1
        rw [hzg]; group
      · have := cj_conj_of_mem (Subgroup.inv_mem _ hlT) h
        convert this using 1
        rw [hzg]; group
    show Multiplicative.ofAdd _ = _
    rw [h2]
    simp only [h3]
    have h4 : W.toSubgroup.relIndex (Th ⊓ P) = Fintype.card ((Th ⊓ P).map k) := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.relIndex_ker, hk]
    rw [h4]
    split_ifs <;> simp
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

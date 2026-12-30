import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods

set_option autoImplicit false

open PadicHodge hiding io
open WeilDeligneTheory.S PhiModuleTheory.T Filter Topology
open scoped Classical

namespace ArtinGaloisProofs.it1
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Cyc (H : Subgroup (Γ p)) (χ c : Γ p → ℂ_[p]) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + χ a * σC a (c b)

structure IsFixedMultiplicativeTwist (H : Subgroup (Γ p)) (χ : Γ p → ℂ_[p]) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b
  fix : ∀ a ∈ H, ∀ b ∈ H, σC a (χ b) = χ b

theorem IsFixedMultiplicativeTwist.mono {H V : Subgroup (Γ p)} {χ : Γ p → ℂ_[p]} (h : IsFixedMultiplicativeTwist H χ) (hV : V ≤ H) : IsFixedMultiplicativeTwist V χ :=
  ⟨fun a ha b hb => h.mul a (hV ha) b (hV hb), fun a ha b hb => h.fix a (hV ha) b (hV hb)⟩

theorem Cyc.mono {H V : Subgroup (Γ p)} {χ c : Γ p → ℂ_[p]} (h : Cyc H χ c) (hV : V ≤ H) : Cyc V χ c :=
  fun a ha b hb => h a (hV ha) b (hV hb)

def cb (χ : Γ p → ℂ_[p]) (y : ℂ_[p]) : Γ p → ℂ_[p] := fun g => χ g * σC g y - y

theorem coboundary_add₃ (χ : Γ p → ℂ_[p]) (y z : ℂ_[p]) (g : Γ p) : cb χ (y + z) g = cb χ y g + cb χ z g := by
  simp only [cb, map_add]; ring

theorem cocycle_sub_coboundary {H : Subgroup (Γ p)} {χ c : Γ p → ℂ_[p]} (hχ : IsFixedMultiplicativeTwist H χ) (h : Cyc H χ c) (y : ℂ_[p]) :
    Cyc H χ fun g => c g - cb χ y g := fun a ha b hb => by
  simp only [cb, h a ha b hb, hχ.mul a ha b hb, map_sub, map_mul, hχ.fix a ha b hb, σC_mul]
  ring

theorem fin_quot {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {V : Subgroup (Γ p)}
    (hV : IsOpen (V : Set (Γ p))) : Finite (H ⧸ V.subgroupOf H) :=
  Subgroup.quotient_finite_of_isOpen' H (V.subgroupOf H) hH (hV.preimage continuous_subtype_val)

theorem descend {H V : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hV : IsOpen (V : Set (Γ p)))
    (hVH : V ≤ H) {χ c : Γ p → ℂ_[p]} (hχ : IsFixedMultiplicativeTwist H χ) (hc : Cyc H χ c) {y : ℂ_[p]}
    (hy : ∀ g ∈ V, c g = cb χ y g) : ∃ z, ∀ g ∈ H, c g = cb χ z g := by
  set d : Γ p → ℂ_[p] := fun g => c g - cb χ y g with hd
  have hd1 : Cyc H χ d := cocycle_sub_coboundary hχ hc y
  have := fin_quot hH hV
  have := Fintype.ofFinite (H ⧸ V.subgroupOf H)
  let f : H ⧸ V.subgroupOf H → ℂ_[p] := Quotient.lift (fun a : H => d a) fun a b h => by
    have hv : (a : Γ p)⁻¹ * b ∈ V := by
      have := (QuotientGroup.leftRel_apply).1 h
      simpa [Subgroup.mem_subgroupOf] using this
    have e := hd1 a a.2 _ (hVH hv)
    rw [mul_inv_cancel_left, show d ((a : Γ p)⁻¹ * b) = 0 from sub_eq_zero.2 (hy _ hv), map_zero, mul_zero,
      add_zero] at e
    exact e.symm
  set S := ∑ q, f q with hS
  set N : ℕ := Fintype.card (H ⧸ V.subgroupOf H) with hN
  have N0 : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨y + -S / N, fun g hg => ?_⟩
  have e : S = N * d g + χ g * σC g S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (MulAction.toPerm (⟨g, hg⟩ : H)) f]
    rw [hS, map_sum, Finset.mul_sum]
    have k : ∀ q, f (MulAction.toPerm (⟨g, hg⟩ : H) q) = d g + χ g * σC g (f q) := fun q => by
      refine Quotient.inductionOn q fun a => ?_
      exact hd1 g hg a a.2
    rw [Finset.sum_congr rfl fun q _ => k q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have e2 : d g = cb χ (-S / N) g := by
    simp only [cb, map_div₀, map_neg, map_natCast]
    field_simp
    linear_combination -e
  rw [coboundary_add₃, ← e2, hd]; ring

theorem dedekind_independence_of_characters {G ι : Type} [MulOneClass G] [Fintype ι] (φ : ι → (G →* ℂ_[p])) (hφ : Function.Injective φ)
    (c : ι → ℂ_[p]) (h : ∀ b, ∑ q, c q * φ q b = 0) : ∀ q, c q = 0 :=
  Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom G ℂ_[p]).comp φ hφ) c
    (funext fun b => by rw [Finset.sum_apply]; exact h b)

def emb (M : IntermediateField ℚ_[p] (Qp p)) (σ : Γ p) : M →* ℂ_[p] where
  toFun b := io (σ (b : Qp p))
  map_one' := by simp
  map_mul' a b := by simp

set_option maxHeartbeats 800000 in
theorem descend_inv {H V : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hV : IsOpen (V : Set (Γ p)))
    (hVH : V ≤ H) {χ : Γ p → ℂ_[p]} (hχ : IsFixedMultiplicativeTwist H χ) {x : ℂ_[p]} (x0 : x ≠ 0) (h0 : ∀ g ∈ H, χ g ≠ 0)
    (hx : ∀ g ∈ V, χ g * σC g x = x) : ∃ z, z ≠ 0 ∧ ∀ g ∈ H, χ g * σC g z = z := by
  have := fin_quot hH hV
  have := Fintype.ofFinite (H ⧸ V.subgroupOf H)
  let M := IntermediateField.fixedField V
  let f : M → H ⧸ V.subgroupOf H → ℂ_[p] := fun b => Quotient.lift (fun a : H => χ a * σC a (x * io (b : Qp p)))
    fun a b' h => by
      have hv : (a : Γ p)⁻¹ * b' ∈ V := by
        have := (QuotientGroup.leftRel_apply).1 h
        simpa [Subgroup.mem_subgroupOf] using this
      change χ (a : Γ p) * σC (a : Γ p) _ = χ (b' : Γ p) * σC (b' : Γ p) _
      set v := (a : Γ p)⁻¹ * b' with hv'
      have e : (b' : Γ p) = a * v := (mul_inv_cancel_left _ _).symm
      have hb : v (b : Qp p) = b := (IntermediateField.mem_fixedField_iff _ _).1 b.2 v hv
      rw [e, hχ.mul a a.2 v (hVH hv), σC_mul, map_mul (σC v), galois_action_embedding_comm, hb]
      conv_lhs => rw [← hx v hv]
      simp only [map_mul, hχ.fix a a.2 v (hVH hv)]
      ring
  have hf : ∀ (b : M) (a : H), f b (Quotient.mk _ a) = χ (a : Γ p) * σC (a : Γ p) (x * io (b : Qp p)) :=
    fun b a => Quotient.lift_mk _ _ _
  have key : ∀ b : M, ∀ g ∈ H, χ g * σC g (∑ q, f b q) = ∑ q, f b q := fun b g hg => by
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm (⟨g, hg⟩ : H)) (f b)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine QuotientGroup.induction_on q fun a => ?_
    rw [show (MulAction.toPerm (⟨g, hg⟩ : H)) (QuotientGroup.mk a : H ⧸ V.subgroupOf H) =
        (QuotientGroup.mk ((⟨g, hg⟩ : H) * a) : H ⧸ V.subgroupOf H) from rfl]
    erw [hf, hf]
    simp only [Subgroup.coe_mul]
    rw [map_mul, hχ.fix g hg a a.2, hχ.mul g hg a a.2, σC_mul]; ring
  suffices ∃ b : M, ∑ q, f b q ≠ 0 by
    obtain ⟨b, hb⟩ := this
    exact ⟨_, hb, key b⟩
  by_contra hc
  push Not at hc
  let φ : H ⧸ V.subgroupOf H → (M →* ℂ_[p]) := fun q => emb M (q.out : Γ p)
  have hφ : Function.Injective φ := fun q q' h => by
    have hm : (q.out : Γ p)⁻¹ * q'.out ∈ M.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro b hb
      have e : io ((q.out : Γ p) b) = io ((q'.out : Γ p) b) := DFunLike.congr_fun h ⟨b, hb⟩
      rw [AlgEquiv.mul_apply, ← io.injective e]
      exact (q.out : Γ p).symm_apply_apply b
    rw [show M.fixingSubgroup = V from InfiniteGalois.fixingSubgroup_fixedField
      ⟨V, Subgroup.isClosed_of_isOpen V hV⟩] at hm
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
    simpa [Subgroup.mem_subgroupOf] using hm
  have z := dedekind_independence_of_characters φ hφ (fun q => χ (q.out : Γ p) * σC (q.out : Γ p) x) (fun b => by
    refine (Finset.sum_congr rfl fun q _ => ?_).trans (hc b)
    conv_rhs => rw [← Quotient.out_eq q]
    rw [hf]
    change χ (q.out : Γ p) * σC (q.out : Γ p) x * io ((q.out : Γ p) (b : Qp p)) = _
    rw [map_mul, galois_action_embedding_comm]; ring) ⟦1⟧
  exact mul_ne_zero (h0 _ (⟦(1 : H)⟧ : H ⧸ V.subgroupOf H).out.2) ((map_ne_zero _).2 x0) z

end
end ArtinGaloisProofs.it1

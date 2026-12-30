import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliPowerCommutators

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Topology Forms.Rigidity
open Density.Torelli (trivialModulo mem_trivialModulo)
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D]

namespace Cusps

theorem exists_conj_mul_pow {U : Subgroup D} [U.Normal] [Finite (D ⧸ U)] {a : MulAut D} (ha : U.map (a : D →* D) = U)
    (γ : D) : ∃ u ∈ U, (MulAut.conj γ * a) ^ U.index.factorial = MulAut.conj u * a ^ U.index.factorial := by
  let π : Equiv.Perm (D ⧸ U) := (QuotientGroup.congr U U a ha).toEquiv.trans (.mulLeft γ)
  have (k : ℕ) : ∃ u : D, (π ^ k) 1 = u ∧ (MulAut.conj γ * a) ^ k = MulAut.conj u * a ^ k := by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, e⟩ := ih
      refine ⟨γ * a u, by rw [pow_succ', Equiv.Perm.mul_apply, hu]; rfl, MulEquiv.ext fun x => ?_⟩
      simp only [pow_succ', e, MulAut.mul_apply, MulAut.conj_apply, map_mul a, map_inv a]
      group
  refine (this _).imp fun u => .imp_left fun hu => ?_
  rw [← QuotientGroup.eq_one_iff, ← hu, Subgroup.index, ← Nat.card_perm, pow_card_eq_one']
  rfl

def fixingValues (A : Type) [Group A] (y : D) : Subgroup (MulAut D) where
  carrier := {α | ∀ f : D →* A, f (α y) = f y}
  one_mem' _ := rfl
  mul_mem' {α _} hα hβ f := (hβ (f.comp α.toMonoidHom)).trans (hα f)
  inv_mem' {α} h f := by simpa using (h (f.comp α⁻¹.toMonoidHom)).symm

variable [TopologicalSpace D] [IsTopologicalGroup D] {a b : MulAut D} {c x y : D}

theorem mem_of_isClosed (hx : x ∈ procyclicSubgroup c) (H : Subgroup D) (closed : IsClosed (H : Set D)) (hc : c ∈ H) : x ∈ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hc) closed hx

theorem self_mem (c : D) : c ∈ procyclicSubgroup c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)

theorem apply_mem (ha : Continuous a) (hc : a c ∈ procyclicSubgroup y) (hx : x ∈ procyclicSubgroup c) : a x ∈ procyclicSubgroup y :=
  mem_of_isClosed hx ((procyclicSubgroup y).comap a.toMonoidHom) ((Subgroup.isClosed_topologicalClosure _).preimage ha) hc

def autPreservingProcyclicSubgroup (c : D) : Submonoid (MulAut D) where
  carrier := {a | Continuous a ∧ a c ∈ procyclicSubgroup c}
  one_mem' := ⟨continuous_id, self_mem c⟩
  mul_mem' {a _} ha hb := ⟨ha.1.comp hb.1, apply_mem (a := a) ha.1 ha.2 hb.2⟩

variable {z : J → D} (C : PuncturedCurve p z) {U : OpenNormalSubgroup D} {α β : MulAut U.toSubgroup}

theorem exists_generator (hy : y ∈ cuspidal z) :
    ∃ c, y ∈ procyclicSubgroup c ∧ ∀ e, ∃ γ, MulAut.conj γ * C.act e ∈ autPreservingProcyclicSubgroup c := by
  obtain ⟨j, δ, hy⟩ := hy
  have conj {x} (hx : x ∈ procyclicSubgroup (z j)) : δ * x * δ⁻¹ ∈ procyclicSubgroup (δ * z j * δ⁻¹) :=
    apply_mem (a := MulAut.conj δ) (IsTopologicalGroup.continuous_conj δ) (self_mem _) hx
  refine ⟨δ * z j * δ⁻¹, by simpa [mul_assoc] using conj hy, fun e => ?_⟩
  obtain ⟨γ, h⟩ := C.act_cusp e j
  refine ⟨δ * γ⁻¹ * (C.act e δ)⁻¹, (IsTopologicalGroup.continuous_conj _).comp (C.continuous_act e),
    Set.mem_of_eq_of_mem ?_ (conj h)⟩
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul (C.act e), map_inv (C.act e)]
  group

variable {C} [CompactSpace D]

theorem exists_mem_keeping (hc : ∀ e, ∃ γ, MulAut.conj γ * C.act e ∈ autPreservingProcyclicSubgroup c) (hα : α ∈ C.monodromy U) :
    ∃ a ∈ autPreservingProcyclicSubgroup c, ∃ u, ∀ x : U.toSubgroup, a x = (u * (α ^ U.toSubgroup.index.factorial) x * u⁻¹).1 := by
  obtain ⟨e, he⟩ := hα
  obtain ⟨γ, hγ⟩ := hc e
  obtain ⟨u, hu, eq⟩ := exists_conj_mul_pow (U := U.toSubgroup) (a := C.act e) (γ := γ) <| le_antisymm
    (Subgroup.map_le_iff_le_comap.2 fun x hx => show C.act e x ∈ U.toSubgroup from he ⟨x, hx⟩ ▸ (α _).2)
    fun x hx => ⟨_, (α.symm ⟨x, hx⟩).2, (he _).symm.trans (by simp)⟩
  have (k : ℕ) (x) : ((α ^ k) x).1 = (C.act e ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ', MulAut.mul_apply, he, ih]
  exact ⟨_, eq ▸ pow_mem hγ _, ⟨u, hu⟩, fun x => congrArg (u * · * u⁻¹) (this _ x).symm⟩

variable [TotallyDisconnectedSpace D]

theorem apply_comm (ha : a ∈ autPreservingProcyclicSubgroup c) (hb : b ∈ autPreservingProcyclicSubgroup c) (hx : x ∈ procyclicSubgroup c) : a (b x) = b (a x) := by
  refine mem_of_isClosed hx ((a * b).toMonoidHom.eqLocus (b * a).toMonoidHom)
    (isClosed_eq (ha.1.comp hb.1) (hb.1.comp ha.1)) (show a (b c) = b (a c) from eq_of_forall_mk_eq fun N => ?_)
  have power {a : MulAut D} {x} (ha : Continuous a) (hx : x ∈ procyclicSubgroup c) : ∃ n : ℤ,
      (c : D ⧸ N.toSubgroup) ^ n = x ∧ (a c : D ⧸ N.toSubgroup) ^ n = a x := by
    obtain ⟨_, h, n, rfl⟩ := mem_closure_iff_nhds.1 hx _
      (((isLocallyConstant_mk N).eventually_eq x).and (((isLocallyConstant_mk N).comp_continuous ha).eventually_eq x))
    exact ⟨n, by simpa using h⟩
  obtain ⟨m, hm, left⟩ := power ha.1 hb.2
  obtain ⟨n, hn, right⟩ := power hb.1 ha.2
  rw [← left, ← right, ← hm, ← hn, zpow_comm]

theorem le_fixingValues (A : Type) [CommGroup A] {H : Subgroup (MulAut U.toSubgroup)} (le : H ≤ C.monodromy U)
    {y : U.toSubgroup} (hy : y.1 ∈ cuspidal z) : powerCommutators U.toSubgroup.index.factorial H ≤ fixingValues A y := by
  refine powerCommutators_le_iff.2 fun α hα β hβ f => ?_
  obtain ⟨c, hy, hc⟩ := exists_generator C hy
  obtain ⟨a, ha, u, hu⟩ := exists_mem_keeping hc (le (inv_mem hα))
  obtain ⟨b, hb, v, hv⟩ := exists_mem_keeping hc (le (inv_mem hβ))
  have := apply_comm ha hb hy
  rw [hv, hu, hu, hv, inv_pow, inv_pow] at this
  generalize α ^ _ = α, β ^ _ = β at this ⊢
  simpa [commutatorElement_def] using congrArg (fun x => f (α (β x))) (Subtype.ext this)

end Cusps

theorem powerCommutators_le_torelli [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [TotallyDisconnectedSpace D] {z : J → D} (C : PuncturedCurve p z) (U : OpenNormalSubgroup D) :
    powerCommutators 1 (powerCommutators U.toSubgroup.index.factorial (C.monodromy U ⊓ trivialModulo
      (commutator U.toSubgroup ⊔ Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}).topologicalClosure)) ≤
      C.torelli U := by
  set H := powerCommutators U.toSubgroup.index.factorial (C.monodromy U ⊓ _)
  obtain ⟨le, complete⟩ := le_inf_iff.1 (powerCommutators_le : H ≤ _)
  have := (commutator U.toSubgroup).isClosed_topologicalClosure
  let f : U.toSubgroup →* TopologicalAbelianization U.toSubgroup := QuotientGroup.mk' _
  have hf : Continuous f := continuous_quot_mk
  have mul {α β} (hα : α ∈ H) (hβ : β ∈ H) (y) : f (α (β y)) = f (α y) * f (β y) / f y := by
    have cusp (x : U.toSubgroup) (hx : x.1 ∈ cuspidal z) : f (α x) = f x :=
      (Cusps.le_fixingValues (C := C) _ inf_le_left hx : H ≤ _) hα f
    have cont : Continuous α := C.continuous_of_mem_monodromy (le hα)
    have : f (α (β y * y⁻¹)) = f (β y * y⁻¹) :=
      Subgroup.topologicalClosure_minimal (t := (f.comp α.toMonoidHom).eqLocus f) _
        (sup_le (fun x hx => Eq.trans (Abelianization.commutator_subset_ker (f.comp α.toMonoidHom) hx)
          (Eq.symm (Abelianization.commutator_subset_ker f hx)))
          ((Subgroup.closure_le _).2 cusp))
        (isClosed_eq (hf.comp cont) hf) (complete hβ y)
    simpa only [← div_eq_mul_inv, map_div, div_eq_iff_eq_mul', mul_div_assoc] using this
  refine le_inf (powerCommutators_le.trans le)
    (powerCommutators_le_iff.2 fun α hα β hβ => mem_trivialModulo.2 fun y => ?_)
  rw [pow_one, pow_one]
  change f (α (β (α⁻¹ (β⁻¹ y)))) = f y
  rw [mul hα hβ, mul_comm, ← mul hβ hα, MulAut.apply_inv_self, MulAut.apply_inv_self]

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines

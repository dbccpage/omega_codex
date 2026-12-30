import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.CuspsAndCapping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem additive_eq_zero_on_cyclicClosure {A : Type} [AddCommGroup A] (l : F → A) (hl : IsLocallyConstant l) {x w : F}
    (h : ∀ a ∈ Cyc x, ∀ b ∈ Cyc x, l (a * b) = l a + l b) (h0 : l x = 0) (hw : w ∈ Cyc x) : l w = 0 := by
  have h1 : l 1 = 0 := by simpa using h 1 (one_mem _) 1 (one_mem _)
  let K : Subgroup F :=
    { carrier := {a | a ∈ Cyc x ∧ l a = 0}
      one_mem' := ⟨one_mem _, h1⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [h a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := h a ha.1 a⁻¹ (inv_mem ha.1)
        rwa [mul_inv_cancel, h1, ha.2, zero_add, eq_comm] at this⟩ }
  exact (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show x ∈ K from ⟨grp_self x, h0⟩))
    ((Subgroup.isClosed_topologicalClosure _).inter (hl.isClosed_fiber 0)) hw).2

omit [IsTopologicalGroup F] in
theorem additive_padicPower_eq_toZModPow_mul (e : ℕ) (l : F → ZMod (p ^ e)) (h : ∀ a b, l (a * b) = l a + l b) {x w : F} {u : ℤ_[p]}
    (hw : IsPadicPower₄ p x u w) : l w = PadicInt.toZModPow e u * l x := by
  obtain ⟨f, -, rfl, rfl⟩ := hw
  let L : F →* Multiplicative (ZMod (p ^ e)) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (l a)) h
  have hp : ∀ (a : F) (m : ℕ), l (a ^ m) = m * l a := fun a m => by
    have := congrArg Multiplicative.toAdd (map_pow L a m)
    rw [toAdd_pow, nsmul_eq_mul] at this
    exact this
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e u)
  have e1 : Multiplicative.ofAdd u = Multiplicative.ofAdd (1 : ℤ_[p]) ^ u.appr e * Multiplicative.ofAdd v ^ p ^ e := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    simp only [nsmul_eq_mul, mul_one, Nat.cast_pow]
    linear_combination -hv
  rw [e1, map_mul, map_pow, map_pow, h, hp, hp, ZMod.natCast_self, zero_mul, add_zero]
  rfl

omit [IsTopologicalGroup F] in
theorem isLocallyConstant_comp_top_iff {A : Type} {l : F → A} : IsLocallyConstant (fun u : (⊤ : Subgroup F) => l u) ↔ IsLocallyConstant l :=
  ⟨fun h => h.comp_continuous (f := fun v : F => (⟨v, Subgroup.mem_top v⟩ : (⊤ : Subgroup F)))
    (continuous_id.subtype_mk _), fun h => h.comp_continuous continuous_subtype_val⟩

theorem surfaceRelation_eq_prod_of_comm {A : Type} [CommGroup A] {g n : ℕ} (a b : Fin g → A) (ξ : Fin n → A) : rel a b ξ = ∏ c, ξ c := by
  unfold rel
  rw [List.prod_ofFn, List.prod_ofFn, Finset.prod_eq_one (fun i _ => by simp), one_mul]

theorem cusp_character_values_of_markingSystem {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) : CurveSurfaceGroup.Vals p x := by
  intro e a
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨l, hl, h⟩
    let L : F →* Multiplicative (ZMod (p ^ e)) :=
      MonoidHom.mk' (fun a => Multiplicative.ofAdd (l a)) fun a b => hl.2 a trivial b trivial
    have h1 := CurveSurfaceGroup.as_rel_map L α β x
    rw [hM.2.2.1, map_one, surfaceRelation_eq_prod_of_comm] at h1
    have := congrArg Multiplicative.toAdd h1
    rw [toAdd_prod] at this
    exact (Finset.sum_congr rfl fun c _ => (h c).symm).trans this.symm
  · intro h
    obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod (p ^ e)))
      (IsPGroup.of_card (n := e) (by simp)) 1 1 (fun c => Multiplicative.ofAdd (a c))
      (by rw [surfaceRelation_eq_prod_of_comm, ← ofAdd_sum, h, ofAdd_zero])
    exact ⟨fun z => (t z).toAdd, ⟨(isLocallyConstant_comp_top_iff (l := fun z => (t z).toAdd)).2 (t1.comp Multiplicative.toAdd), fun u _ v _ => by simp⟩, fun c => by simp [t2]⟩

end
end AbsoluteGrothendieck.NodalDataConverse

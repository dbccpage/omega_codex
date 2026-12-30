import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RootsOfUnityAtCusps.Main

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem exists_locallyConstant_character_cusp_values (hP : MarkSys p α β x) {e : ℕ} (a : Fin n → ZMod (p ^ e)) (ha : ∑ c : Fin n, a c = 0) :
    ∃ t : F →* Multiplicative (ZMod (p ^ e)), IsLocallyConstant t ∧
      ∀ c : Fin n, t (x c) = Multiplicative.ofAdd (a c) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hP.2.2.2 (Multiplicative (ZMod (p ^ e)))
    (IsPGroup.of_card (n := e) (by simp)) (fun _ => 1) (fun _ => 1)
    (fun c => Multiplicative.ofAdd (a c)) (by
      rw [rel, List.prod_ofFn, List.prod_ofFn, ← ofAdd_sum, ha]
      simp)
  exact ⟨t, t1, t2⟩

theorem exists_finite_quotient_orderOf_cusp (hP : MarkSys p α β x) (e : ℕ) (c : Fin n) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : F →* P), IsLocallyConstant t ∧ orderOf (t (x c)) = p ^ e := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 := hP.1
  have h3 := hP.2.1
  have ho : orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ e))) = p ^ e := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  by_cases h2 : 2 ≤ n
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
    obtain ⟨c', hc'⟩ := exists_ne c
    obtain ⟨t, t1, t2⟩ := exists_locallyConstant_character_cusp_values hP (e := e) (Pi.single c 1 - Pi.single c' 1) (by simp [Finset.sum_sub_distrib])
    exact ⟨_, inferInstance, inferInstance, t, t1, by rw [t2]; simpa [hc'.symm] using ho⟩
  · obtain rfl : n = 1 := by omega
    have hp := cofinality_lemma4 p e
    have hM := hP.2.2.2
    generalize p ^ e = m at *
    have : Finite (cf_H m) := Finite.of_equiv _ cofinalityDef1.symm
    let i0 : Fin g := ⟨0, by omega⟩
    let s : Fin g → ZMod m := Pi.single i0 (-1)
    obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hM (cf_H m) hp (fun i => ⟨s i, 0, 0⟩) (fun _ => ⟨0, 1, 0⟩)
      (fun _ => nu_z m (Multiplicative.ofAdd 1)) (by
        have e1 : (fun i : Fin g => (⟨s i, 0, 0⟩ : cf_H m) * ⟨0, 1, 0⟩ * (⟨s i, 0, 0⟩ : cf_H m)⁻¹ * (⟨0, 1, 0⟩ : cf_H m)⁻¹) =
            nu_z m ∘ fun i : Fin g => Multiplicative.ofAdd (s i) := funext fun i => by
          rw [cofinality_lemma2]
          ext <;> simp [nu_z]
        rw [rel, e1, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn, ← ofAdd_sum]
        simp only [s, Finset.sum_pi_single', Finset.mem_univ, if_true, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one]
        rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one])
    refine ⟨_, inferInstance, this, t, t1, ?_⟩
    rw [t2, orderOf_injective (nu_z m) (fun a b h => Multiplicative.toAdd.injective (congrArg cf_H.z h)), ho]
end

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv

import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace RationalCentralClosedSubgroup
theorem polish (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] : PolishSpace H := by
  letI : UniformSpace H := IsTopologicalGroup.rightUniformSpace H
  haveI : IsRightUniformGroup H := ⟨rfl⟩
  haveI : CompleteSpace H := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace H
  haveI : (_root_.uniformity H).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  infer_instance

theorem borel_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (Z : Subgroup H) (hZ : IsClosed (Z : Set H)) (S : Set (H ⧸ Z))
    (h : MeasurableSet ((fun g : H => ((g⁻¹ : H) : H ⧸ Z)) ⁻¹' S)) : MeasurableSet[borel _] S := by
  haveI := polish H
  have hc : Continuous fun g : H => ((g⁻¹ : H) : H ⧸ Z) := QuotientGroup.continuous_mk.comp continuous_inv
  rw [← hc.map_eq_borel (QuotientGroup.mk_surjective.comp inv_surjective)]
  exact h

theorem closed_k : IsClosed ((algebraMap k (Ad k)).range : Set (Ad k)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨K, hK, hx'⟩ := exists_compact_mem_nhds x
  have hf := (((adelic_analysis_strong_approximation k).2.2.2.2.2 K hK).image (algebraMap k (Ad k))).isClosed
  have : x ∈ _ := Frequently.mem_of_closed (((mem_closure_iff_frequently.1 hx).and_eventually hx').mono (by
    rintro _ ⟨⟨t, rfl⟩, h⟩; exact ⟨t, h, rfl⟩)) hf
  obtain ⟨t, -, rfl⟩ := this
  exact ⟨t, rfl⟩

def EntryProductSubgroup {A : Type} [CommRing A] (R : Subring A) (n : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {g | ∀ a b c d, g.val a b * (g⁻¹).val c d ∈ R}
  one_mem' := fun a b c d => by
    simp only [inv_one, Units.val_one, one_apply]
    split_ifs <;> simp
  mul_mem' := fun {g h} hg hh a b c d => by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_apply, mul_apply, Finset.sum_mul_sum]
    refine sum_mem fun e _ => sum_mem fun f _ => ?_
    have := mul_mem (hg a e f d) (hh e b c f)
    convert this using 1
    ring
  inv_mem' := fun {g} hg a b c d => by
    rw [inv_inv, mul_comm]; exact hg c d a b

theorem auxiliary_eq {K A : Type} [Field K] [CommRing A] [Nontrivial A] (ι : K →+* A) (hn : 0 < n) :
    (GeneralLinearGroup.map ι).range ⊔ (GeneralLinearGroup.scalar (Fin n)).range = EntryProductSubgroup ι.range n := by
  refine le_antisymm (sup_le ?_ ?_) fun g hg => ?_
  · rintro _ ⟨γ, rfl⟩ a b c d
    rw [← map_inv]
    exact ⟨γ.val a b * (γ⁻¹).val c d, map_mul _ _ _⟩
  · rintro _ ⟨r, rfl⟩ a b c d
    rw [← map_inv]
    show Matrix.scalar (Fin n) (r : A) a b * Matrix.scalar (Fin n) ((r⁻¹ : Aˣ) : A) c d ∈ _
    simp only [scalar_apply, diagonal_apply]
    split_ifs <;> simp
  · let o : Fin n := ⟨0, hn⟩
    have h1 : ∑ b, g.val o b * (g⁻¹).val b o ≠ 0 := by
      rw [← mul_apply, Units.mul_inv]; simp
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨t, ht⟩ := hg o b b o
    have ht0 : t ≠ 0 := fun e => hb (by rw [← ht, e, map_zero])
    have hzw : g.val o b * ι t⁻¹ * (g⁻¹).val b o = 1 := by rw [mul_right_comm, ← ht, ← map_mul, mul_inv_cancel₀ ht0, map_one]
    let w : Aˣ := ⟨g.val o b * ι t⁻¹, (g⁻¹).val b o, hzw, (mul_comm _ _).trans hzw⟩
    choose γ hγ using fun a c => hg a c b o
    choose γ' hγ' using fun c d => hg o b c d
    have e1 : (of γ).map ι = (w⁻¹).val • g.val := by
      ext a c; exact (hγ a c).trans (mul_comm _ _)
    have e2 : (of fun c d => t⁻¹ * γ' c d).map ι = w.val • (g⁻¹).val := by
      ext c d
      show ι (t⁻¹ * γ' c d) = g.val o b * ι t⁻¹ * (g⁻¹).val c d
      rw [map_mul, hγ']; ring
    have e3 : of γ * (of fun c d => t⁻¹ * γ' c d) = 1 := by
      apply Matrix.map_injective ι.injective
      show (_ * _ : Matrix (Fin n) (Fin n) K).map ι = (1 : Matrix (Fin n) (Fin n) K).map ι
      rw [Matrix.map_mul, e1, e2, smul_mul_smul_comm, Units.inv_mul, Units.mul_inv, one_smul, Matrix.map_one _ (map_zero _) (map_one _)]
    have : g = GeneralLinearGroup.map ι ⟨_, _, e3, mul_eq_one_comm.1 e3⟩ * GeneralLinearGroup.scalar (Fin n) w := by
      apply Units.ext
      show g.val = (of γ).map ι * Matrix.scalar (Fin n) w.val
      rw [e1, scalar_apply, ← smul_eq_mul_diagonal, smul_smul, Units.mul_inv, one_smul]
    rw [this]
    exact Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
end RationalCentralClosedSubgroup

theorem isClosed_rational_central_subgroup (hn : 0 < n) : St_cl k n := by
  have hc : IsClosed (RationalTimesCentre k n : Set (G k n)) := by
    haveI : Nontrivial (Ad k) := (AdeleRing.algebraMap_injective (𝓞 k) k).nontrivial
    rw [RationalTimesCentre, RationalCentralClosedSubgroup.auxiliary_eq _ hn]
    show IsClosed {g : G k n | ∀ a b c d, g.val a b * (g⁻¹).val c d ∈ (algebraMap k (Ad k)).range}
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c => isClosed_iInter fun d =>
      RationalCentralClosedSubgroup.closed_k.preimage (f := fun g : G k n => g.val a b * (g⁻¹).val c d) ?_
    exact (Units.continuous_val.matrix_elem a b).mul (Units.continuous_coe_inv.matrix_elem c d)
  exact ⟨hc, fun S h => RationalCentralClosedSubgroup.borel_of _ hc S h⟩
end GeneralLinearForms.Spectrum

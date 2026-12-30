import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_inv₄ longestElement_mem_maximalCompact)

theorem t1 {R : Type} [CommRing R] {n : ℕ} : transposeInverse₃ (1 : GL (Fin n) R) = 1 := map_one GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.tH

theorem map_longWeyl_mul_transposeInv₂ (hW : InverseTransposeLongWeylRules) {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R') (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (wl n * transposeInverse₃ g) = wl n * transposeInverse₃ (GeneralLinearGroup.map f g) := by
  rw [map_mul, ((hW R n).2.2.2.2.2 R' f).1, ((hW R n).2.2.2.2.2 R' f).2]

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem localComponent_longWeyl_mul_invTranspose (hW : InverseTransposeLongWeylRules) (v : Pl k) (g : G k n) : gv v (wl n * transposeInverse₃ g) = wl n * transposeInverse₃ (gv v g) := map_longWeyl_mul_transposeInv₂ hW _ g
theorem archComponent_longWeyl_mul_invTranspose (hW : InverseTransposeLongWeylRules) (g : G k n) : glInfiniteComponent (wl n * transposeInverse₃ g) = wl n * transposeInverse₃ (glInfiniteComponent g) := map_longWeyl_mul_transposeInv₂ hW _ g
theorem localComponent_inverseTranspose_eq (hW : InverseTransposeLongWeylRules) (v : Pl k) (g : G k n) : gv v (transposeInverse₃ g) = transposeInverse₃ (gv v g) := ((hW _ n).2.2.2.2.2 _ _).2 g
theorem archComponent_inverseTranspose_eq (hW : InverseTransposeLongWeylRules) (g : G k n) : glInfiniteComponent (transposeInverse₃ g) = transposeInverse₃ (glInfiniteComponent g) := ((hW _ n).2.2.2.2.2 _ _).2 g
theorem localComponent_longWeyl₂ (hW : InverseTransposeLongWeylRules) (v : Pl k) : gv v (wl n : G k n) = wl n := ((hW _ n).2.2.2.2.2 _ _).1
theorem archComponent_longWeyl (hW : InverseTransposeLongWeylRules) : glInfiniteComponent (wl n : G k n) = wl n := ((hW _ n).2.2.2.2.2 _ _).1

theorem dual_whittakerProduct₂ [IsTotallyReal k] (hW : InverseTransposeLongWeylRules) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (sh : G k n → ℂ) :
    du (ArchimedeanConverse.WhittakerProduct₂ w sh) = ArchimedeanConverse.WhittakerProduct₂ (fun τ => dl (w τ)) (du sh) := by
  funext g
  unfold du ArchimedeanConverse.WhittakerProduct₂ dl
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  congr 1
  exact map_longWeyl_mul_transposeInv₂ hW _ g

theorem sat_left (u : Pl k) (sh : G k n → ℂ) (a : Multiset ℂ) (x : G k n) (h : Sat u sh a) : Sat u (fun g => sh (x * g)) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show sh (x * (g * _)) = _
    rw [← mul_assoc]; exact h.2.1 κ hκ _
  · have := h.2.2 ϖ hϖ i hi (x * g)
    unfold hecke at this ⊢
    simpa only [mul_assoc] using this

theorem sphericalFunction_dual [AdeleTopologyProperties k] (hb : St_base) (hW : InverseTransposeLongWeylRules) (hmir : GammaMultiplicativity.DualSatakeParametersInverse) (hsP : SphericalWhittakerFactorisation) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ}
    (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (h : IsSphericalWhittakerOff 1 S a sh) : IsSphericalWhittakerOff (-1) S (fun u => (a u).map (·⁻¹)) (du sh) := by
  have C := hb.cmp k n
  have pos : ∀ u ∉ S, ∀ z ∈ a u, 0 < ‖z‖ := fun u hu z hz =>
    lt_of_lt_of_le (inv_pos.2 (pow_pos (lt_trans one_pos (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q u)) 2)) (((h.sat u hu).2 z hz).1)
  refine ⟨fun g g' e => ?_, fun y g hy h1 h2 => ?_, fun u hu => ⟨?_, fun z hz => ?_⟩, ?_, ?_⟩
  · exact h.dep _ _ fun v hv => by rw [localComponent_longWeyl_mul_invTranspose hW, localComponent_longWeyl_mul_invTranspose hW, e v hv]
  · have e : wl n * transposeInverse₃ (y * g) = (wl n * transposeInverse₃ y * wl n) * (wl n * transposeInverse₃ g) := by
      rw [transposeInv_mul₆, mul_assoc (wl n * transposeInverse₃ y), ← mul_assoc (wl n) (wl n), (hW _ n).2.2.1, one_mul, mul_assoc]
    have U := (hW _ n).2.2.2.1 y hy
    unfold du
    rw [e, h.typ _ _ U.1 (by rw [map_mul, archComponent_longWeyl_mul_invTranspose hW, h1, t1, mul_one, archComponent_longWeyl hW, (hW _ n).2.2.1])
      (fun v hv => by rw [map_mul, localComponent_longWeyl_mul_invTranspose hW, h2 v hv, t1, mul_one, localComponent_longWeyl₂ hW, (hW _ n).2.2.1]), U.2]
    congr 2
    push_cast
    ring
  · have : du sh = (fun g => sh (wl n * g)) ∘ transposeInverse₃ := rfl
    rw [this]
    exact hmir k n u _ (a u) (sat_left u sh _ _ (h.sat u hu).1) fun h0 => by simpa using pos u hu 0 h0
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have b := (h.sat u hu).2 w hw
    have p := pos u hu w hw
    have q0 : 0 < q u ^ 2 := pow_pos (lt_trans one_pos (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q u)) 2
    rw [norm_inv]
    exact ⟨inv_anti₀ p b.2, by rw [inv_le_comm₀ p q0]; exact b.1⟩
  · obtain ⟨b, hb1, hb2⟩ := hsP k n S a sh hU h
    unfold du
    rw [t1, mul_one, hb2]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    rw [localComponent_longWeyl₂ hW]
    have := (hb1 v.1 v.2).1.2.2.1 (wl n) (longestElement_mem_maximalCompact C) 1
    rw [one_mul] at this
    rw [this, (hb1 v.1 v.2).2]
  · exact h.cont.comp (continuous_const.mul (hb.unimodular₂ k n).2.1)

end GeneralLinearForms.Proofs₂.ZetaSplitting

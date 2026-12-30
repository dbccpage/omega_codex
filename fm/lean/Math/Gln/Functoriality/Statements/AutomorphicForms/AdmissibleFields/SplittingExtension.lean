import Gln.Functoriality.Statements.Statements.AdmissibleFields.Prerequisites
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
namespace SolubleSplittingExtension
open CharactersWithLocalConditions AutomorphyLiftingStatement
theorem exOver {F : Fld} [NumberField F] (v : AutomorphicTensorProduct.Pl F) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F) = v.asIdeal := by
  have := v.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 F) Zb)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  exact ⟨P, h1, h2⟩
theorem conjMem {K : Fld} {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ Gal (PolarisedDeformation.kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)
theorem galBot (g : G) : g ∈ Gal UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 :=
  mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    simp
theorem twrLe {K K' : Fld} (h : PolarisedDeformation.FieldTower₃ K K') : K ≤ K' :=
  (AutomorphicTensorProduct.fl.tower ∅ K K' (PolarisedDeformation.flMain.2.2.2.2.1 K K' ∅ h (by simp))).1
theorem galSup {M L : Fld} {g : G} (h₁ : g ∈ Gal M) (h₂ : g ∈ Gal L) : g ∈ Gal (M ⊔ L) := by
  rw [Gal, IntermediateField.fixingSubgroup_sup]
  exact ⟨h₁, h₂⟩
theorem ptEq {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {v : AutomorphicTensorProduct.Pl K} (e : P.under (𝓞 K) = v.asIdeal) :
    (PolarisedDeformation.pt K P hP).v = v := HeightOneSpectrum.ext e
end SolubleSplittingExtension
end AdmissibleField
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open SolubleSplittingExtension
theorem splittingExtensionExists_of_prerequisites (H : Prerequisites₂) : AdmissibleField.In.SplittingExtensionExists := by
  intro K _ hK A v
  obtain ⟨F, L₀, _, tr, hFK, hKL, sol⟩ := hK
  obtain ⟨P, hP, hv⟩ := exOver v
  obtain ⟨Q, -⟩ := TotallyRealFunctoriality.v4 F ∅ (Or.inl tr)
  have : NumberField L₀ := { to_finiteDimensional := sol.2.1 }
  have fd0 : PolarisedDeformation.Fd Q.k := PolarisedDeformation.flMain.2.2.2.2.2.2.1 Q.k Q.base
  have hsy := (H.ws K A A).1
  obtain ⟨N, lv, hN₀, lev⟩ := ((H.syA UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 K (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) _ 0 _ 0).1 hsy).2.2.2.1 P hP (L₀ ⊔ Q.k) inferInstance
  have nrm : ∀ g : G, ∀ y ∈ Gal N, g * y * g⁻¹ ∈ Gal N := fun g y hy => lv.2.1.2 g (galBot g) y hy
  have fkp : FiniteDimensional ℚ (PolarisedDeformation.kp Q.k) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : PolarisedDeformation.kp Q.k ≤ Q.k)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : PolarisedDeformation.kp Q.k ≤ Q.k)).injective
  obtain ⟨k, tw, fk, -, -, hk⟩ := PolarisedDeformation.flMain.1 Q.k (PolarisedDeformation.kp Q.k) {P} (fun _ => N) fd0 fkp
    ⟨le_refl _, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ ⟨by simpa using hP, by simp⟩
    (by
      intro P' _
      exact ⟨lv.1, fun g _ y hy => nrm g y hy.2⟩)
  have hk₀ := twrLe tw
  have : NumberField k := { to_finiteDimensional := fk.1.fd }
  obtain ⟨cmk, unr⟩ := PolarisedDeformation.fd_cm k fk
  have dN : ∀ g ∈ Gal (PolarisedDeformation.kp Q.k), AutomorphyLiftingStatement.loc k (g • P) ≤ Gal N := fun g hg y hy => by
    have := ((hk P (Finset.mem_singleton_self P) g hg).2 (g⁻¹ * y * g)).1 (by simpa [mul_assoc] using hy)
    simpa [mul_assoc] using nrm g _ this.2
  have hkp : Gal k ≤ Gal (PolarisedDeformation.kp Q.k) := Gal_anti (inf_le_left.trans hk₀)
  have hFk : F ≤ k := Q.le.trans hk₀
  have sst : SolStep k (L₀ ⊔ k) := (H.twF.2.2.2.1 F L₀ k fk.1.fd hFk sol).1
  have nL : NumberField (L₀ ⊔ k : Fld) := { to_finiteDimensional := sst.2.1 }
  have hL₀ : L₀ ≤ N := le_sup_left.trans hN₀
  have sp : ∀ g ∈ Gal (PolarisedDeformation.kp Q.k), AutomorphyLiftingStatement.loc k (g • P) ≤ Gal (L₀ ⊔ k) := fun g hg y hy =>
    galSup (Gal_anti hL₀ (dN g hg hy)) hy.2
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hck : c ∈ Gal (PolarisedDeformation.kp Q.k) := conjMem hc
  have hcP : (c • P).IsMaximal := WeilDeligneTheory.max_smul c hP
  have e1 := PolarisedDeformation.ke.under_place_point_of_le k (L₀ ⊔ k) P hP le_sup_right
  have ecv : AutomorphicTensorProduct.cv (k := k) (PolarisedDeformation.pt k P hP).v = (PolarisedDeformation.pt k (c • P) hcP).v :=
    HeightOneSpectrum.ext (BaseChangeAndInduction.Q.conjPlace_asIdeal_eq_under_smul (k := k) hc (PolarisedDeformation.pt k P hP).v rfl)
  have b : AutomorphicTensorProduct.Base k := ⟨unr, by
    obtain ⟨E₀, a₁, a₂, d, δ, a₃⟩ := fk.2.1
    exact ⟨E₀, a₁, a₂, fk.2.2, d, δ, a₃⟩⟩
  refine ⟨k, L₀ ⊔ k, inferInstance, cmk, nL, hKL.trans le_sup_left, le_sup_right, (PolarisedDeformation.pt (L₀ ⊔ k) P hP).v, b, sst, ?_, ?_, ?_, ?_⟩
  · rw [PolarisedDeformation.ke.under_place_point_of_le K (L₀ ⊔ k) P hP]
    exact ptEq hP hv
  · rw [e1]
    exact (PolarisedDeformation.ke.splitIn_iff k (L₀ ⊔ k) P hP le_sup_right).2 fun g hg => sp g (hkp hg)
  · rw [e1, ecv]
    refine (PolarisedDeformation.ke.splitIn_iff k (L₀ ⊔ k) (c • P) hcP le_sup_right).2 fun g hg => ?_
    rw [← mul_smul]
    exact sp _ (mul_mem (hkp hg) hck)
  · intro P' hP' hor u hu w
    rw [PolarisedDeformation.ke.under_place_point_of_le k (L₀ ⊔ k) P' hP', e1, ecv] at hor
    have ex : ∃ g ∈ Gal (PolarisedDeformation.kp Q.k), P' = g • P := by
      have := hP; have := hP'; have := hcP
      rcases hor with e | e
      · obtain ⟨g, hg, rfl⟩ := trans_primes k P P' (congrArg (·.asIdeal) e).symm
        exact ⟨g, hkp hg, rfl⟩
      · obtain ⟨g, hg, rfl⟩ := trans_primes k (c • P) P' (congrArg (·.asIdeal) e).symm
        exact ⟨g * c, mul_mem (hkp hg) hck, (mul_smul _ _ _).symm⟩
    obtain ⟨g, hg, rfl⟩ := ex
    have hu' : u ∈ AutomorphyLiftingStatement.loc k (g • P) := ⟨Ideal.inertia_le_stabilizer _ hu.1, Gal_anti le_sup_right hu.2⟩
    exact lev g (galBot g) u ⟨hu.1, dN g hg hu'⟩ w
end AdmissibleField
end
end

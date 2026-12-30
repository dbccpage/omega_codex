import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.OneUnramifiedPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.Factorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.CongruenceAwayFromPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.AllPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.IwasawaCells

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator
namespace GeneralLinearForms.Proofs₂.InverseTranspose₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin)
open GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation (localComponent_off_eq_one off_mul uni_inv uni_one)
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (transposeInv_mul_eq th_mul transposeInv_one_eq map_transposeInv_eq map_th)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq uni_up)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (upperLeftEmbedding_mem_maximalCompact)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem inverseTranspose_jFin (hc : St_cmp) (u : Pl k) (x : GL (Fin n) (u.adicCompletion k)) : transposeInverse₃ (finitePlaceEmbedding u x : G k n) = finitePlaceEmbedding u (transposeInverse₃ x) := by
  have e1 : ∀ g : G k n, glInfiniteComponent (transposeInverse₃ g) = transposeInverse₃ (glInfiniteComponent g) := fun g => map_transposeInv_eq _ g
  have e2 : ∀ (w : Pl k) (g : G k n), gv w (transposeInverse₃ g) = transposeInverse₃ (gv w g) := fun w g => map_transposeInv_eq _ g
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [e1, ((hc k n).jF u _).1, ((hc k n).jF u _).1, transposeInv_one_eq]
  · by_cases h : w = u
    · subst h; rw [e2, ((hc k n).jF w _).2.1, ((hc k n).jF w _).2.1]
    · rw [e2, ((hc k n).jF u _).2.2 w h, ((hc k n).jF u _).2.2 w h, transposeInv_one_eq]

theorem up_jFin (hc : St_cmp) (hm : St_mat) (u : Pl k) (x : GL (Fin m) (u.adicCompletion k)) :
    up m.le_succ (finitePlaceEmbedding u x : G k m) = finitePlaceEmbedding u (up m.le_succ x) := by
  refine (hc k (m + 1)).ext _ _ ?_ fun w => ?_
  · rw [archComponent_upperBlock_eq hm, ((hc k m).jF u _).1, ((hc k (m + 1)).jF u _).1, map_one]
  · by_cases h : w = u
    · subst h; rw [localComponent_upperBlock hm, ((hc k m).jF w _).2.1, ((hc k (m + 1)).jF w _).2.1]
    · rw [localComponent_upperBlock hm, ((hc k m).jF u _).2.2 w h, ((hc k (m + 1)).jF u _).2.2 w h, map_one]

theorem localComponent_off_of_ne (hc : St_cmp) {u w : Pl k} (h : w ≠ u) (g : G k n) : gv w (off u g) = gv w g := by
  unfold off; rw [map_mul, map_inv, ((hc k n).jF u _).2.2 w h, inv_one, mul_one]

theorem off_left {u : Pl k} {a : G k n} (h : gv u a = 1) (g : G k n) : off u (a * g) = a * off u g := by
  unfold off; rw [map_mul, h, one_mul, mul_assoc]

theorem off_right (hc : St_cmp) {u : Pl k} {b : G k n} (h : gv u b = 1) (g : G k n) : off u (g * b) = off u g * b := by
  unfold off; rw [map_mul, h, mul_one, mul_assoc, mul_assoc, ← map_inv, comm1 hc h]

theorem up_off (hc : St_cmp) (hm : St_mat) (u : Pl k) (h : G k m) : up m.le_succ (off u h) = off u (up m.le_succ h) := by
  unfold off; rw [map_mul, map_inv, up_jFin hc hm, localComponent_upperBlock hm]

theorem involution_one_mem_maximalCompact (hm : St_mat) (u : Pl k) : th (1 : GL (Fin n) (u.adicCompletion k)) ∈ KO u n :=
  ⟨th 1, by rw [map_th hm, map_one]⟩

theorem off_th (hc : St_cmp) (hm : St_mat) (u : Pl k) (g : G k n) : off u (th g) * finitePlaceEmbedding u (th 1) = th (off u g) := by
  have e : gv u (th g) = th (gv u g) := map_th hm _ g
  have a : off u (th g) * finitePlaceEmbedding u (th 1) * finitePlaceEmbedding u (transposeInverse₃ (gv u g)) = th g := by
    rw [mul_assoc, ← map_mul, ← th_mul, one_mul, ← e, off_mul]
  have b : th (off u g) * finitePlaceEmbedding u (transposeInverse₃ (gv u g)) = th g := by
    rw [← inverseTranspose_jFin hc, ← th_mul, off_mul]
  exact mul_right_cancel (a.trans b.symm)

theorem inverseTranspose_mem_maximalCompact₂ (hc : St_cmp) {u : Pl k} {x : GL (Fin n) (u.adicCompletion k)} (hx : x ∈ KO u n) : transposeInverse₃ x ∈ KO u n := by
  rw [(hc k n).ko] at hx ⊢
  exact fun a b => ⟨(hx b a).2, (hx b a).1⟩

theorem continuous_inverseTranspose₄ : Continuous (transposeInverse₃ : G k n → G k n) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem rationalInvariant_comp_inverseTranspose (hm : St_mat) {φ : G k n → ℂ} (h : IsInvariantRationalUnipotentFromRow n φ) : IsInvariantRationalUnipotentFromRow n (φ ∘ transposeInverse₃) := by
  intro γ g _
  have e : transposeInverse₃ (rat γ : G k n) = rat (transposeInverse₃ γ) := (map_transposeInv_eq _ γ).symm
  show φ (transposeInverse₃ (rat γ * g)) = φ (transposeInverse₃ g)
  rw [transposeInv_mul_eq, e]
  exact h _ _ ((hm k n).z0 _).2.2.2.2.1

theorem measurableSet_unipotentCompact (hb : St_bas) (hc : St_cmp) (S₀ : Finset (Pl k)) : MeasurableSet {h : G k m | ∀ u ∉ S₀, NK u h} := by
  have := GeneralLinearForms.Proofs₂.EulerProductAllPlaces.countable_finite_places k
  have e : {h : G k m | ∀ w ∉ S₀, NK w h} = ⋂ w : {w // w ∉ S₀}, {h : G k m | NK w.1 h} := by ext; simp
  rw [e]
  refine MeasurableSet.iInter fun w => IsOpen.measurableSet ?_
  have e2 : {h : G k m | NK w.1 h} = ⋃ y : {y : GL (Fin m) (w.1.adicCompletion k) // Uni y},
      (fun h : G k m => y.1 * gv w.1 h) ⁻¹' (KO w.1 m : Set _) := by
    ext h; simp [NK]
  rw [e2]
  exact isOpen_iUnion fun y => (GeneralLinearForms.Proofs₂.EulerProductOnePlace.isOpen_integralGL_adicCompletion₂ (hb k) (hc k m) w.1).preimage (continuous_const.mul ((hc k m).cont.2.2 _))

section fk
variable [AdeleTopologyProperties k] {v : Pl k} {c : k} {Φ : G k n → ℂ} {w : GL (Fin n) (v.adicCompletion k) → ℂ} {κ : G k n → ℂ}

theorem whittakerCoeff_eq_of_factorisation (hc : St_cmp) (hF : WhittakerFactorsAtPlace₂ v c Φ w κ) (g₁ : GL (Fin n) (v.adicCompletion k)) (g : G k n) :
    co c 0 Φ (off v g * finitePlaceEmbedding v g₁) = w g₁ * κ g := by
  rw [hF.1, map_mul, localComponent_off_eq_one hc, one_mul, ((hc k n).jF v g₁).2.1, hF.2]; unfold off; rw [← map_inv, hF.2]

theorem factorisation_left_equivariant (hc : St_cmp) (hm : St_mat) (hC : MirabolicCoefficientProperties) (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ) (hF : WhittakerFactorsAtPlace₂ v c Φ w κ)
    {g₁ : GL (Fin n) (v.adicCompletion k)} (h1 : w g₁ ≠ 0) (Y : G k n) (hY : Uni Y) (hv : gv v Y = 1) (g : G k n) :
    κ (Y * g) = psi (algebraMap k _ c * sup 0 Y) * κ g := by
  have a := whittakerCoeff_eq_of_factorisation hc hF g₁ (Y * g)
  rw [off_left hv, mul_assoc, (hC k n c Φ n cΦ iΦ 0 (Nat.zero_le _)).2.2.1 _ _ (((hm (Ad k) n).z0 _).2.2.1.1 hY), whittakerCoeff_eq_of_factorisation hc hF] at a
  apply mul_left_cancel₀ h1; rw [← a]; ring

theorem factorisation_right_invariant (hc : St_cmp) (h5 : FourierCoefficientKeepsSatake) (cΦ : Continuous Φ) (hF : WhittakerFactorsAtPlace₂ v c Φ w κ)
    {g₁ : GL (Fin n) (v.adicCompletion k)} (h1 : w g₁ ≠ 0) {u : Pl k} (huv : u ≠ v) {a : Multiset ℂ} (hS : Sat u Φ a)
    (x : GL (Fin n) (u.adicCompletion k)) (hx : x ∈ KO u n) (g : G k n) : κ (g * finitePlaceEmbedding u x) = κ g := by
  have e := whittakerCoeff_eq_of_factorisation hc hF g₁ (g * finitePlaceEmbedding u x)
  rw [off_right hc (((hc k n).jF u x).2.2 v huv.symm), mul_assoc, comm1 hc (((hc k n).jF u x).2.2 v huv.symm), ← mul_assoc,
    (h5 k n c Φ 0 u a cΦ hS).2.1 x hx, whittakerCoeff_eq_of_factorisation hc hF] at e
  exact (mul_left_cancel₀ h1 e).symm

theorem factorisation_dual (hc : St_cmp) (hm : St_mat) (hd : WhittakerOfDualFunction) (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ) (hF : WhittakerFactorsAtPlace₂ v c Φ w κ) :
    WhittakerFactorsAtPlace₂ v c (Φ ∘ transposeInverse₃) (w ∘ th) (κ ∘ th) := by
  refine ⟨fun h => ?_, fun x h => ?_⟩
  · have e : gv v (th h) = th (gv v h) := map_th hm _ h
    rw [(hd k n c Φ cΦ iΦ h).1, (hd k n c Φ cΦ iΦ _).2, ← mul_assoc]
    show co c 0 Φ (th h) = w (th (gv v h)) * κ (th h)
    rw [← e]; exact hF.1 _
  · show κ (th (h * finitePlaceEmbedding v x)) = κ (th h)
    rw [th_mul, inverseTranspose_jFin hc, hF.2]
end fk

end GeneralLinearForms.Proofs₂.InverseTranspose₂

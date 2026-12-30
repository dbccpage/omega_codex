import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.Fubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ}

theorem sec_right (hI : IwasawaDecompositionLocal) (hK : LocalSphericalDataStatement) {ε Y : ℂ} {ω : GL (Fin n) (kv v) → ℂ} {F : SpinorGL (kv v) n → ℂ} (hF : IsSec d θ ε Y ω F)
    (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) (κ' : SpinorGL (kv v) n) (hκ' : κ' ∈ SpinorNormaliser _ n d) (hk' : Kv θ 0 κ') : F (g * κ') = F g := by
  obtain ⟨a, κ, r, hκ, hk, rfl⟩ := hI k v n d θ g hg
  rw [mul_assoc, hF a (κ * κ') (r + 0) (mul_mem hκ hκ') (((hK k v n d θ).mul r 0 κ κ' hk).1 hk'), hF a κ r hκ hk, add_zero]

section
variable {R : Type} [CommRing R]
theorem scalar_one_eq_one_spinor (hM : AllLeviEmbeddingProperties) : (blockScalarDiagonal (2 ^ n) (1 : Rˣ) : SpinorGL R n) = 1 :=
  Units.ext (by rw [((hM R n).mem false 1 1).2.2.1]; simp)

theorem pp_zero_one_eq_lv (hM : AllLeviEmbeddingProperties) (hN : St_nn) (u : GL (Fin n) R) : pp ((0, 1, u) : ParabolicCoordinates d n R) = lv u := by
  unfold pp; simp only [(hN R n d).mul.1, scalar_one_eq_one_spinor hM, one_mul]

theorem pp_one_one_eq_nn (hM : AllLeviEmbeddingProperties) (x : RadicalRoot d n → R) : pp ((x, 1, 1) : ParabolicCoordinates d n R) = nn x := by
  unfold pp; simp only [(hM R n).mul.1, scalar_one_eq_one_spinor hM, mul_one]

theorem key (hM : AllLeviEmbeddingProperties) (hW : AllWeylElementProperties) (hN : St_nn) (u : GL (Fin n) R) (x : RadicalRoot d n → R) :
    lv u * (ww R n * nn x) = ww R n * nn (act (transposeInverse₃ u) x) * (lv (transposeInverse₃ u) * (blockScalarDiagonal (2 ^ n) (GeneralLinearGroup.det (transposeInverse₃ u)))⁻¹) := by
  have h := (hW R n).lv (transposeInverse₃ u)
  rw [transposeInverse_transposeInverse₂] at h
  have hc := ((hM R n).mem d u (GeneralLinearGroup.det (transposeInverse₃ u))).2.2.2.1
  rw [← mul_assoc (ww R n * nn _), mul_assoc (ww R n), ← (hN R n d).act, ← mul_assoc (ww R n), h, eq_mul_inv_iff_mul_eq, ← hc]
  simp only [mul_assoc]
end

theorem kap (hM : AllLeviEmbeddingProperties) (hK : LocalSphericalDataStatement) (d : Bool) (θ : ℤ) (u : GL (Fin n) (kv v)) (hu : u ∈ KO v n) :
    lv u * (blockScalarDiagonal (2 ^ n) (GeneralLinearGroup.det u))⁻¹ ∈ SpinorNormaliser (kv v) n d ∧ Kv θ 0 (lv u * (blockScalarDiagonal (2 ^ n) (GeneralLinearGroup.det u))⁻¹) := by
  have hm := (hM (kv v) n).mem d u (GeneralLinearGroup.det u)
  refine ⟨mul_mem hm.1 (inv_mem hm.2.1), ?_⟩
  have A := hK k v n d θ
  have h1 := A.lv u hu
  have h2 := A.dia (GeneralLinearGroup.det u)
  rw [order_det_of_mem_integralGL u hu, mul_zero] at h2
  have h3 := (A.mul 0 0 _ 1 h2).2.1
  rw [neg_zero] at h3
  simpa using (A.mul 0 0 _ _ h1).1 h3

theorem act_ball (hM : AllLeviEmbeddingProperties) (hN : St_nn) (hK : LocalSphericalDataStatement) (h : GL (Fin n) (kv v)) (hh : h ∈ KO v n) (x : RadicalRoot d n → kv v)
    (hx : ∀ α, ‖x α‖ ≤ 1) (α : RadicalRoot d n) : ‖act h x α‖ ≤ 1 := by
  have A := hK k v n d 0
  have h1 : Kv 0 0 (nn x) := (A.nn x).1 fun α => by
    rw [neg_zero, zero_mul, zpow_zero]; exact pow_le_one₀ (norm_nonneg _) (hx α)
  have h2 := A.lv h hh
  have e : nn (act h x) = lv h * nn x * (lv h)⁻¹ := eq_mul_inv_of_mul_eq ((hN (kv v) n d).act h x).symm
  have h3 : Kv 0 0 (nn (act h x)) := by
    rw [e]
    have := (A.mul (0 + 0) (-0) _ _ ((A.mul 0 0 _ _ h2).1 h1)).1 (A.mul 0 0 _ 1 h2).2.1
    simpa using this
  rw [← pp_one_one_eq_nn hM] at h3
  exact (A.par _ 0 h3).2.2.2 le_rfl α

def UnipotentCoordinateAction (hA : St_act) (h : GL (Fin n) (kv v)) : (RadicalRoot d n → kv v) ≃+ (RadicalRoot d n → kv v) where
  toFun := act h
  invFun := act h⁻¹
  left_inv x := by rw [← ((hA (kv v) n d).2.1 x).2.1, inv_mul_cancel, ((hA (kv v) n d).2.1 x).1]
  right_inv x := by rw [← ((hA (kv v) n d).2.1 x).2.1, mul_inv_cancel, ((hA (kv v) n d).2.1 x).1]
  map_add' := ((hA (kv v) n d).1 h).map_add

theorem cont_snd {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : X × Y → Z) (hf : Continuous f) (x : X) :
    Continuous fun y => f (x, y) := hf.comp (by fun_prop)

theorem act_cont (hC : St_cont) (h : GL (Fin n) (kv v)) : Continuous (act h : (RadicalRoot d n → kv v) → _) :=
cont_snd _ (hC (kv v) n d).2.2.2.1 h

theorem act_mp (hM : AllLeviEmbeddingProperties) (hN : St_nn) (hA : St_act) (hC : St_cont) (hμ : LocalHaarMeasureProperties) (hK : LocalSphericalDataStatement) (h : GL (Fin n) (kv v)) (hh : h ∈ KO v n) :
    MeasurePreserving (act h : (RadicalRoot d n → kv v) → _) (localProductMeasure v _) (localProductMeasure v _) ∧ MeasurableEmbedding (act h : (RadicalRoot d n → kv v) → _) := by
  haveI : ProperSpace (kv v) := (hμ k v).1
  constructor
  · refine (hμ k v).2.2.2.2 (RadicalRoot d n) (UnipotentCoordinateAction hA h) (act_cont hC h) (act_cont hC h⁻¹) fun x => ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
    refine ⟨fun hx => ?_, fun hx => act_ball hM hN hK h hh x hx⟩
    have := act_ball hM hN hK h⁻¹ (inv_mem hh) _ hx
    have e : act h⁻¹ (UnipotentCoordinateAction hA h x) = x := (UnipotentCoordinateAction hA h).left_inv x
    rwa [e] at this
  · exact (Homeomorph.mk (UnipotentCoordinateAction (d := d) hA h).toEquiv (act_cont hC h) (act_cont hC h⁻¹)).measurableEmbedding

theorem sec_mean [MeasurableSpace (KO v n)] (ν : Measure (KO v n)) (hM : AllLeviEmbeddingProperties) (hN : St_nn) (hP : AllParabolicSubgroupProperties) (hμ : LocalHaarMeasureProperties) {ε Y : ℂ}
    {ωB : GL (Fin n) (kv v) → ℂ} {FB : SpinorGL (kv v) n → ℂ} (hFB : IsSec d θ ε Y ωB FB) :
    IsSec d θ ε Y (fun g => ∫ x, ωB (x.1 * g) ∂ν) (fun g => ∫ u, FB (lv u.1 * g) ∂ν) := by
  intro a κ r hκ hk
  show ∫ u, FB (lv u.1 * (pp a * κ)) ∂ν = _ * ∫ x, ωB (x.1 * a.2.2) ∂ν
  rw [← integral_const_mul]
  congr 1
  funext u
  have e : lv u.1 * (pp a * κ) = pp (parabolicCoordinatesMul ((0, 1, u.1) : ParabolicCoordinates d n (kv v)) a) * κ := by
    rw [(hP (kv v) n d).mul.2, pp_zero_one_eq_lv hM hN, mul_assoc]
  rw [e, hFB _ κ r hκ hk]
  show ε ^ (2 * od ((1 * a.2.1 : (kv v)ˣ)).val + r) * Y ^ od (GeneralLinearGroup.det (u.1 * a.2.2)).val * ωB (u.1 * a.2.2) = _
  rw [one_mul, map_mul, ((hμ k v).2.2.2.1 _).2.2.2.2, order_det_of_mem_integralGL u.1 u.2, zero_add]

end GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction

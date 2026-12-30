import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.SatakeParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {n : ℕ}

def uu (x : Mx n K) : GL (Fin n) K := if h : IsUnit (of x) then h.unit else 1

theorem coe_unitOfMatrix_of_isUnit {x : Mx n K} (h : IsUnit (of x)) : ((uu x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = of x := by
  rw [uu, dif_pos h]; rfl

theorem continuousOn_unitOfMatrix_isUnit : ContinuousOn (uu : Mx n K → GL (Fin n) K) {x | IsUnit (of x)} := by
  rw [Units.isEmbedding_embedProduct.continuousOn_iff]
  refine ContinuousOn.prodMk ?_ ?_
  · refine (continuous_id.continuousOn (s := {x : Mx n K | IsUnit (of x)})).congr fun x hx => ?_
    show ((uu x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = of x
    exact coe_unitOfMatrix_of_isUnit hx
  · refine (MulOpposite.continuous_op.comp_continuousOn ?_)
    have hd : ContinuousOn (fun x : Mx n K => Ring.inverse (of x).det) {x | IsUnit (of x)} := by
      have h1 : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id
      refine (h1.continuousOn.inv₀ fun x hx => ?_).congr fun x _ => ?_
      · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hx)
      · exact Ring.inverse_eq_inv _
    have ha : Continuous fun x : Mx n K => (of x).adjugate := Continuous.matrix_adjugate continuous_id
    refine (hd.smul ha.continuousOn).congr fun x hx => ?_
    show (((uu x)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Ring.inverse (of x).det • (of x).adjugate
    rw [← Matrix.inv_def, ← coe_unitOfMatrix_of_isUnit hx, Matrix.coe_units_inv]
end

section
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {K : Type} [NormedField K] [ProperSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}
  {ι : K →ₙ+* Ad k} {π : Ad k →+* K} {S : Finset (Pl k)} {n : ℕ} {T : Finset (Pl k)} {𝒲 : Set (G k n → ℂ)}
  {Θ : (G k n → ℂ) → G k n → ℂ}

theorem map_convolution_comm (hL : Lc μ Kp Ts) (hGl : Gl Kp Ts ι π S) (hP : Ph T 𝒲 Θ) (hTS : Disjoint T S) (A : G k n → ℂ) (hA : A ∈ 𝒲)
    (β : Mx n K → ℂ) (hβ : Cpt β) :
    Θ (fun g => ∫ x, ex0 (fun y => A (g * emb ι y)) x * β x ∂muM μ n n) =
      fun g => ∫ x, ex0 (fun y => Θ A (g * emb ι y)) x * β x ∂muM μ n n := by
  haveI := hL.haar
  let y : Mx n K → G k n := fun x => if x ∈ tsupport β then emb ι (uu x) else 1
  have hemb : Continuous (emb ι : GL (Fin n) K →* G k n) := (hGl.hm n).1
  have hyc : ContinuousOn (fun x => emb ι (uu x) : Mx n K → G k n) (tsupport β) :=
    hemb.comp_continuousOn (continuousOn_unitOfMatrix_isUnit.mono hβ.2.2)
  have hC : IsCompact (((fun x => emb ι (uu x)) '' tsupport β) ∪ {1} : Set (G k n)) :=
    (hβ.2.1.isCompact.image_of_continuousOn hyc).union isCompact_singleton
  have hkey : ∀ (Φ : G k n → ℂ) g x, ex0 (fun z => Φ (g * emb ι z)) x * β x = Φ (g * y x) * β x := by
    intro Φ g x
    by_cases hx : x ∈ tsupport β
    · have hu : IsUnit (of x) := hβ.2.2 hx
      simp only [y, if_pos hx, ex0, dif_pos hu, uu]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have : SigmaFinite μ := inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => μ) := Measure.pi.isFiniteMeasureOnCompacts _
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have : IsFiniteMeasureOnCompacts (muM μ n n) := Measure.pi.isFiniteMeasureOnCompacts _
  have hint : Integrable β (muM μ n n) := hβ.1.integrable_of_hasCompactSupport hβ.2.1
  have hmeas : ∀ F : G k n → ℂ, Continuous F → AEStronglyMeasurable (fun x => F (y x)) (muM μ n n) := by
    intro F hF
    have : (fun x => F (y x)) = (tsupport β).piecewise (fun x => F (emb ι (uu x))) (fun _ => F 1) := by
      funext x
      by_cases hx : x ∈ tsupport β
      · simp [y, hx, Set.piecewise]
      · simp [y, hx, Set.piecewise]
    rw [this]
    exact (ContinuousOn.measurable_piecewise (hF.comp_continuousOn hyc) continuousOn_const
      (isClosed_tsupport β).measurableSet).aestronglyMeasurable
  have hyT : ∀ x, y x ∈ (((fun x => emb ι (uu x)) '' tsupport β) ∪ {1} : Set (G k n)) ∧ ∀ v ∈ T, gv v (y x) = 1 := by
    intro x
    by_cases hx : x ∈ tsupport β
    · refine ⟨Or.inl ⟨x, hx, by simp [y, hx]⟩, fun v hv => ?_⟩
      simp only [y, if_pos hx]
      exact ((hGl.pr.2 n (uu x)).2.1) v (fun h => Finset.disjoint_left.mp hTS hv h)
    · refine ⟨Or.inr (by simp [y, hx]), fun v _ => ?_⟩
      simp only [y, if_neg hx, map_one]
  have := hP.int (Mx n K) (muM μ n n) y β _ hC hint hmeas hyT A hA
  have e1 : (fun g => ∫ x, ex0 (fun z => A (g * emb ι z)) x * β x ∂muM μ n n) =
      fun g => ∫ x, A (g * y x) * β x ∂muM μ n n := by
    funext g; exact integral_congr_ae (Eventually.of_forall fun x => hkey A g x)
  have e2 : (fun g => ∫ x, ex0 (fun z => Θ A (g * emb ι z)) x * β x ∂muM μ n n) =
      fun g => ∫ x, Θ A (g * y x) * β x ∂muM μ n n := by
    funext g; exact integral_congr_ae (Eventually.of_forall fun x => hkey (Θ A) g x)
  rw [e1, e2, this]
end

end GeneralLinearForms.GodementJacquet.ConvolutionCommutation

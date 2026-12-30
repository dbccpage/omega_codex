import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace inv
theorem half {H X : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] (ν : Measure H) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (hν : ν ≠ 0) [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X] [MulAction.IsPretransitive H X] (μ m : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure m] [SMulInvariantMeasure H X μ] [SMulInvariantMeasure H X m] (hm : m ≠ 0) (hac : μ ≪ m) :
    ∃ c : ENNReal, μ = c • m := by
  have hf : Measurable (μ.rnDeriv m) := Measure.measurable_rnDeriv _ _
  have h1 : ∀ g : H, ∀ᵐ x ∂m, μ.rnDeriv m (g • x) = μ.rnDeriv m x := fun g => by
    have := (measurableEmbedding_const_smul (α := X) g).rnDeriv_map μ m
    rwa [MeasureTheory.map_smul, MeasureTheory.map_smul] at this
  have h2 : ∀ᵐ x ∂m, ∀ᵐ g ∂ν, μ.rnDeriv m (g • x) = μ.rnDeriv m x :=
    (Measure.ae_ae_comm (p := fun (g : H) (x : X) => μ.rnDeriv m (g • x) = μ.rnDeriv m x)
      (measurableSet_eq_fun (hf.comp (measurable_fst.smul measurable_snd)) (hf.comp measurable_snd))).1 (.of_forall h1)
  have : NeBot (ae m) := ae_neBot.2 hm
  have : NeBot (ae ν) := ae_neBot.2 hν
  obtain ⟨x₀, h₀⟩ := h2.exists
  have h3 : μ.rnDeriv m =ᵐ[m] fun _ => μ.rnDeriv m x₀ := h2.mono fun x hx => by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H x₀ x
    have h4 : ∀ᵐ g ∂ν, μ.rnDeriv m ((g * h) • x₀) = μ.rnDeriv m x₀ := (quasiMeasurePreserving_mul_right ν h).ae h₀
    obtain ⟨g, a, b⟩ := (hx.and h4).exists
    rw [← a, ← mul_smul, b]
  refine ⟨μ.rnDeriv m x₀, ?_⟩
  rw [← withDensity_const, ← withDensity_congr_ae h3, Measure.withDensity_rnDeriv_eq _ _ hac]

theorem uniq {μ μ' : Measure (G k n ⧸ RationalTimesCentre k n)} (h : IsInvariant μ) (h' : IsInvariant μ') : μ = μ' := by
  obtain ⟨p, i⟩ := h
  obtain ⟨p', i'⟩ := h'
  have : MeasurableSMul₂ (G k n) (G k n ⧸ RationalTimesCentre k n) := ⟨continuous_smul.measurable⟩
  have hν : (Measure.haar : Measure (G k n)) ≠ 0 := NeZero.ne _
  have hm : μ + μ' ≠ 0 := fun e => by
    have := congrArg (fun m : Measure (G k n ⧸ RationalTimesCentre k n) => m Set.univ) e
    simp at this
  obtain ⟨c, hc⟩ := half Measure.haar hν μ (μ + μ') hm (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  obtain ⟨c', hc'⟩ := half Measure.haar hν μ' (μ + μ') hm (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have e := congrArg (fun m : Measure (G k n ⧸ RationalTimesCentre k n) => m Set.univ) hc
  have e' := congrArg (fun m : Measure (G k n ⧸ RationalTimesCentre k n) => m Set.univ) hc'
  simp only [measure_univ, Measure.smul_apply, Measure.add_apply, smul_eq_mul] at e e'
  have : c = c' := (ENNReal.mul_left_inj (by simp) (by simp)).1 (e.symm.trans e')
  subst this
  exact hc.trans hc'.symm

omit [AdeleTopologyProperties k] in
theorem desc {F : G k n → ℂ} (h1 : IsInvariantRationalUnipotentFromRow n F) (h2 : ∀ z g, F (blockScalarDiagonal n z * g) = F g) (g : G k n) :
    F (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n).out⁻¹ = F g⁻¹ := by
  let S : Subgroup (G k n) :=
    { carrier := {z | ∀ g, F (z * g) = F g}
      one_mem' := fun g => by rw [one_mul]
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha g => by rw [← ha, mul_inv_cancel_left] }
  have hS : RationalTimesCentre k n ≤ S := by
    apply sup_le
    · rintro _ ⟨γ, rfl⟩ g
      exact h1 γ g fun a _ ha => absurd a.isLt (by omega)
    · rintro _ ⟨r, rfl⟩ g
      have hd : (GeneralLinearGroup.scalar (Fin n) r : G k n) = blockScalarDiagonal n r := by
        apply Units.ext
        show Matrix.scalar (Fin n) (r : Ad k) = Matrix.diagonal fun a : Fin n => if a.val < n then (r : Ad k) else 1
        rw [Matrix.scalar_apply]
        congr 1; funext a; rw [if_pos a.isLt]
      rw [hd, h2]
  obtain ⟨⟨z, hz⟩, he⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre k n) g
  have he' : (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n).out = g * z := he
  rw [he', _root_.mul_inv_rev]
  exact hS (inv_mem hz) _
end inv

theorem inv (hn : 0 < n) : St_inv k n := by
  obtain ⟨μ, c, p, i, h⟩ := Proofs₂.HarishChandraFunction_l2c.prob Main.Top.slice_measure_integration Main.Top.s_KernelsHeckeCharacters_St_sa2 k n hn
  refine ⟨μ, c, fun μ' => ⟨fun h' => inv.uniq h' ⟨p, i⟩, fun e => e ▸ ⟨p, i⟩⟩, ?_, fun η w w' hη q q' hc => ?_⟩
  · have := h (fun _ => 1) continuous_const
    simp only [integral_const, probReal_univ, Complex.real_smul, mul_one] at this
    have e : (1 : ℝ) = c * (mu0 k n).real Set.univ := by exact_mod_cast this
    by_contra hc
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (measureReal_nonneg (μ := mu0 k n) (s := Set.univ))]
  · have d := inv.desc (F := fun g => w g * star (w' g)) (fun γ g e => by simp only [q γ g e, q' γ g e]) fun z g => by
      have hcc : η z * star (η z) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη.abs]; norm_num
      simp only [(hc z g).1, (hc z g).2, star_mul']
      linear_combination (w g * star (w' g)) * hcc
    rw [h (fun y => w y.out⁻¹ * star (w' y.out⁻¹)) (by
      rw [(QuotientGroup.isQuotientMap_mk (RationalTimesCentre k n)).continuous_iff]
      exact ((w.continuous.comp continuous_inv).mul (continuous_star.comp (w'.continuous.comp continuous_inv))).congr fun g => (d g).symm)]
    simp only [d, inv_inv]
    rfl

end GeneralLinearForms.MultOne

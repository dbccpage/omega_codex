import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CircleHomomorphisms

open RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.TwistCentralCharacter

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacters

variable {k : Type} [Field k] [NumberField k]

theorem scalarBlock_unit_mem_integralGL (v : Pl k) (u : (v.adicCompletion k)ˣ) (hu : Valued.v (u : v.adicCompletion k) = 1) :
    (blockScalarDiagonal 1 u : GL (Fin 1) (v.adicCompletion k)) ∈ KO v 1 := by
  let U : (v.adicCompletionIntegers k)ˣ :=
    ⟨⟨u, by show Valued.v (u : v.adicCompletion k) ≤ 1; exact hu.le⟩,
     ⟨((u⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k), by
        show Valued.v (((u⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩,
     Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨blockScalarDiagonal 1 U, ?_⟩
  rw [← partialScalar_map]
  congr 1

theorem exists_centralCharacter_satake_prod (hp : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility) (f : Form k) : ∃ η : (Ad k)ˣ →* ℂ, IsChar η ∧
    (∀ z g, f.φ (blockScalarDiagonal f.n z * g) = η z * f.φ g) ∧
    ∀ v a, Sat v f.φ a → IsUnramifiedWithValueAt η v a.prod ∧ ‖a.prod‖ = 1 := by
  obtain ⟨g₀, h0⟩ := Function.ne_iff.mp f.cusp.ne
  choose c hc using f.cusp.cen
  have h1 : c 1 = 1 := by
    have := hc 1 g₀
    rw [dia_one_eq_one, one_mul] at this
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact this.symm)
  have hmul : ∀ z w, c (z * w) = c z * c w := by
    intro z w
    have := hc (z * w) g₀
    rw [partialScalar_mul₆, mul_assoc, hc, hc] at this
    exact mul_right_cancel₀ h0 (by rw [mul_assoc]; exact this.symm)
  let η : (Ad k)ˣ →* ℂ := { toFun := c, map_one' := h1, map_mul' := hmul }
  obtain ⟨C, hC⟩ := f.cusp.bdd
  have hle : ∀ z, ‖c z‖ ≤ 1 := fun z =>
    norm_le_one_of_shift f.φ C hC g₀ h0 (blockScalarDiagonal f.n z) (c z) (fun g => by rw [← scalarMatrix_comm₃]; exact hc z g)
  have habs : ∀ z, ‖c z‖ = 1 := by
    intro z
    have hp1 : ‖c z‖ * ‖c z⁻¹‖ = 1 := by rw [← norm_mul, ← hmul, mul_inv_cancel, h1, norm_one]
    have := hle z⁻¹
    exact le_antisymm (hle z) (by nlinarith [norm_nonneg (c z), norm_nonneg (c z⁻¹)])
  have hchar : IsChar η := by
    refine ⟨?_, habs, fun x => ?_⟩
    · have e : (η : (Ad k)ˣ → ℂ) = fun z => f.φ (blockScalarDiagonal f.n z * g₀) / f.φ g₀ := by
        funext z; rw [hc z g₀, mul_div_cancel_right₀ _ h0]; rfl
      rw [e]
      exact (f.cusp.cont.comp ((continuous_scalarBlock f.n f.n).mul continuous_const)).div_const _
    · have e := partialScalar_map (algebraMap k (Ad k)) (n := f.n) f.n x
      have hi := f.cusp.inv (blockScalarDiagonal f.n x) g₀
      have := hc (Units.map (algebraMap k (Ad k)).toMonoidHom x) g₀
      erw [e, hi] at this
      exact mul_right_cancel₀ h0 (by rw [one_mul]; exact this.symm)
  refine ⟨η, hchar, hc, fun v a ha => ?_⟩
  obtain ⟨⟨ϖ0, hϖ0⟩, -, h3, -, h5, h6⟩ := hp k f.n v
  obtain ⟨hcard, hK, hT⟩ := ha
  have he : a.esymm f.n = a.prod := hcard ▸ esymm_card a
  have hx : ∀ ϖ, Unif v ϖ → ∀ g, f.φ (g * finitePlaceEmbedding v (blockScalarDiagonal f.n ϖ)) = a.prod * f.φ g := by
    intro ϖ hϖ g
    rw [← (h6 f.φ ϖ hK g).1, hT ϖ hϖ f.n le_rfl g, Nat.sub_self, mul_zero, pow_zero, one_mul, he]
  let e : (v.adicCompletion k)ˣ → (Ad k)ˣ := fun t => GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)
  have descentField1 : ∀ t g, f.φ (g * finitePlaceEmbedding v (blockScalarDiagonal f.n t)) = η (e t) * f.φ g := by
    intro t g; rw [h3, ← scalarMatrix_comm₃]; exact hc _ g
  have hpi : η (e ϖ0) = a.prod := mul_right_cancel₀ h0 ((descentField1 ϖ0 g₀).symm.trans (hx ϖ0 hϖ0 g₀))
  have hunit : ∀ u : (v.adicCompletion k)ˣ, Valued.v (u : v.adicCompletion k) = 1 → η (e u) = 1 := by
    intro u hu
    have h := h5 _ (scalarBlock_unit_mem_integralGL v u hu)
    rw [det_dia_one₃] at h
    have := hK _ h g₀
    rw [descentField1] at this
    exact mul_right_cancel₀ h0 (this.trans (one_mul _).symm)
  refine ⟨fun t j hv => ?_, hpi ▸ habs _⟩
  let E : (v.adicCompletion k)ˣ →* (Ad k)ˣ :=
    { toFun := e
      map_one' := by simp only [e]; rw [dia_one_eq_one, map_one, map_one]
      map_mul' := fun s t => by simp only [e]; rw [partialScalar_mul₆, map_mul, map_mul] }
  let H : (v.adicCompletion k)ˣ →* ℂˣ := (η.comp E).toHomUnits
  have hH : ∀ s, (H s : ℂ) = η (e s) := fun s => rfl
  set u := t * ϖ0 ^ (-j) with hu_def
  have hu : Valued.v (u : v.adicCompletion k) = 1 := by
    rw [hu_def, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hv]
    unfold Unif at hϖ0
    rw [hϖ0, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have ht : t = ϖ0 ^ j * u := by
    rw [hu_def, mul_comm t, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  change η (e t) = a.prod ^ j
  rw [← hH, ht, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, hH, hH, hpi, hunit u hu, mul_one]

theorem exists_character_positiveRealIdele_eq_exp (hl : GeneralLinearForms.AdelicAnalysis.IdeleLogNormProperties k) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) :
    ∃ u : ℝ, ∀ x, χ (zr k x) = exp (-(u * x) * I) :=
  circ_hom (fun x => χ (zr k x)) (hχ.cont.comp hl.zr'.1)
    (fun x y => by show χ (zr k (x + y)) = χ (zr k x) * χ (zr k y); rw [hl.zr'.2, map_mul]) (fun x => hχ.abs _)

end GeneralLinearForms.Proofs₂.IdeleCharacters

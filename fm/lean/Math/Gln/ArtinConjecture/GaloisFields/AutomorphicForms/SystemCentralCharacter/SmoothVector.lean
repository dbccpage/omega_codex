import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Unramified
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k]

theorem fixer_open {n : ℕ} (w : RamanujanSelberg.Pl k) (φ' : RamanujanSelberg.G k n → ℂ) (U : Set (GL (Fin n) (w.adicCompletion k)))
    (hU : U ∈ 𝓝 1) (hfix : ∀ g ∈ U, ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h) :
    IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
  let H : Subgroup (GL (Fin n) (w.adicCompletion k)) :=
    { carrier := {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h}
      one_mem' := fun h => by simp
      mul_mem' := fun {a b} ha hb h => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha h => by
        have := ha (h * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  exact H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset hU fun g hg => hfix g hg)

theorem ball_mem_nhds (w : RamanujanSelberg.Pl k) (x₀ a : w.adicCompletion k) (ha : a ≠ 0) :
    {y | Valued.v (y - x₀) ≤ Valued.v a} ∈ 𝓝 x₀ := by
  have hopen : IsOpen {y : w.adicCompletion k | (y - x₀) * a⁻¹ ∈ w.adicCompletionIntegers k} :=
    (Valued.isOpen_integer (w.adicCompletion k)).preimage ((continuous_id.sub continuous_const).mul continuous_const)
  have e : {y : w.adicCompletion k | (y - x₀) * a⁻¹ ∈ w.adicCompletionIntegers k} =
      {y | Valued.v (y - x₀) ≤ Valued.v a} := by
    ext y
    simp only [Set.mem_setOf_eq, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀]
    have hva : Valued.v a ≠ 0 := by simpa using ha
    constructor
    · intro h
      calc Valued.v (y - x₀) = Valued.v (y - x₀) * (Valued.v a)⁻¹ * Valued.v a := by
            rw [mul_assoc, inv_mul_cancel₀ hva, mul_one]
        _ ≤ 1 * Valued.v a := mul_le_mul_left h _
        _ = Valued.v a := one_mul _
    · intro h
      calc Valued.v (y - x₀) * (Valued.v a)⁻¹ ≤ Valued.v a * (Valued.v a)⁻¹ := mul_le_mul_left h _
        _ = 1 := mul_inv_cancel₀ hva
  rw [← e]
  exact hopen.mem_nhds (by simp)

theorem entries_nhds {n : ℕ} (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) (ha : a ≠ 0) :
    {g : GL (Fin n) (w.adicCompletion k) | ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j) ≤ Valued.v a ∧
      Valued.v ((g⁻¹).val i j - (1 : Matrix (Fin n) (Fin n) _) i j) ≤ Valued.v a} ∈ 𝓝 1 := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  refine Filter.Eventually.and ?_ ?_
  · have hc := ((Units.continuous_val.matrix_elem i j).continuousAt (x := (1 : GL (Fin n) (w.adicCompletion k))))
    have hb := ball_mem_nhds w ((1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j) a ha
    exact hc.eventually_mem (by simpa using hb)
  · have hc := ((Units.continuous_coe_inv.matrix_elem i j).continuousAt (x := (1 : GL (Fin n) (w.adicCompletion k))))
    have hb := ball_mem_nhds w ((1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j) a ha
    exact hc.eventually_mem (by simpa using hb)

theorem mem_integralGL_of_entries {n : ℕ} (w : RamanujanSelberg.Pl k) (g : GL (Fin n) (w.adicCompletion k))
    (h1 : ∀ i j, g.val i j ∈ w.adicCompletionIntegers k) (h2 : ∀ i j, (g⁻¹).val i j ∈ w.adicCompletionIntegers k) :
    g ∈ RamanujanSelberg.KO w n := by
  let M : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨g.val i j, h1 i j⟩
  let M' : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨(g⁻¹).val i j, h2 i j⟩
  have hM : M.map (w.adicCompletionIntegers k).subtype = g.val := rfl
  have hM' : M'.map (w.adicCompletionIntegers k).subtype = (g⁻¹).val := rfl
  have inj : Function.Injective (fun A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) =>
      A.map (w.adicCompletionIntegers k).subtype) := fun A B hAB =>
    Matrix.ext fun i j => Subtype.val_injective (congrFun (congrFun hAB i) j)
  have e1 : M * M' = 1 := inj (by
    show (M * M').map (w.adicCompletionIntegers k).subtype = (1 : Matrix _ _ _).map (w.adicCompletionIntegers k).subtype
    rw [Matrix.map_mul, hM, hM', ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)])
  have e2 : M' * M = 1 := inj (by
    show (M' * M).map (w.adicCompletionIntegers k).subtype = (1 : Matrix _ _ _).map (w.adicCompletionIntegers k).subtype
    rw [Matrix.map_mul, hM, hM', ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨M, M', e1, e2⟩, Units.ext hM⟩

theorem int_of_close (w : RamanujanSelberg.Pl k) (y c a : w.adicCompletion k) (hc : Valued.v c ≤ 1) (ha : Valued.v a ≤ 1)
    (h : Valued.v (y - c) ≤ Valued.v a) : y ∈ w.adicCompletionIntegers k := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have e : y = (y - c) + c := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le (h.trans ha) hc)

theorem v_one_entry {n : ℕ} (w : RamanujanSelberg.Pl k) (i j : Fin n) :
    Valued.v ((1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j) ≤ 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem smoothS : SmoothS := by
  intro k _ _ Tw e t f hf w hw
  have hw' : w ∈ Tw.Sd ∪ Tw.Sf := hw
  rcases Finset.mem_union.mp hw' with hd | hfS
  · obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, -, -, hsp, hne, hact⟩ := hf.2.2.2.1 w hd
    refine ⟨φ', hsp, hne, fixer_open w φ' _ (entries_nhds w ((ϖ : w.adicCompletion k) ^ e)
      (pow_ne_zero _ ϖ.ne_zero)) ?_⟩
    intro g hg h
    have hϖ0 : (ϖ : w.adicCompletion k) ≠ 0 := ϖ.ne_zero
    have hv1 : Valued.v (ϖ : w.adicCompletion k) < 1 := by
      rw [hϖ]; exact WithZero.exp_lt_exp.mpr (by norm_num)
    have hvϖ : Valued.v (ϖ : w.adicCompletion k) ≠ 0 := by simpa using hϖ0
    have hbound : ∀ i j, Valued.v ((g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) *
        ((ϖ : w.adicCompletion k) ^ (e - 1))⁻¹) ≤ Valued.v (ϖ : w.adicCompletion k) := by
      intro i j
      have hpow : Valued.v (ϖ : w.adicCompletion k) ^ e =
          Valued.v (ϖ : w.adicCompletion k) ^ (e - 1) * Valued.v (ϖ : w.adicCompletion k) := by
        rw [← pow_succ]; congr 1; omega
      rw [map_mul, map_inv₀, map_pow]
      calc Valued.v (g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) * (Valued.v (ϖ : w.adicCompletion k) ^ (e - 1))⁻¹
          ≤ Valued.v ((ϖ : w.adicCompletion k) ^ e) * (Valued.v (ϖ : w.adicCompletion k) ^ (e - 1))⁻¹ :=
            mul_le_mul_left (hg i j).1 _
        _ = Valued.v (ϖ : w.adicCompletion k) := by
            rw [map_pow, hpow, mul_comm (Valued.v (ϖ : w.adicCompletion k) ^ (e - 1)), mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hvϖ), mul_one]
    let x : Matrix (Fin f.n) (Fin f.n) (w.adicCompletionIntegers k) := Matrix.of fun i j =>
      ⟨(g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) * ((ϖ : w.adicCompletion k) ^ (e - 1))⁻¹,
        (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ((hbound i j).trans hv1.le)⟩
    have hxval : g.val = 1 + (ϖ.val ^ (e - 1)) • x.map (fun y => (y : w.adicCompletion k)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, x, Matrix.of_apply, smul_eq_mul]
      field_simp
      ring
    have hres : x.map (IsLocalRing.residue _) = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.zero_apply]
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      have h2 : Valued.v ((((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k)) : w.adicCompletion k) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k).2
      have h3 : Valued.v (((u : w.adicCompletionIntegers k)) : w.adicCompletion k) *
          Valued.v ((((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k)) : w.adicCompletion k) = 1 := by
        rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]; simp
      have h4 : 1 ≤ Valued.v (((u : w.adicCompletionIntegers k)) : w.adicCompletion k) := by
        calc (1 : _) = Valued.v ((((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k)) : w.adicCompletion k) *
              Valued.v (((u : w.adicCompletionIntegers k)) : w.adicCompletion k) := by rw [mul_comm]; exact h3.symm
          _ ≤ 1 * Valued.v (((u : w.adicCompletionIntegers k)) : w.adicCompletion k) := mul_le_mul_left h2 _
          _ = _ := one_mul _
      have hval : Valued.v (((x i j : w.adicCompletionIntegers k)) : w.adicCompletion k) < 1 :=
        (hbound i j).trans_lt hv1
      rw [← hu] at hval
      exact absurd h4 (not_le.mpr hval)
    have := hact x g hxval h
    rw [hres, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul] at this
    exact this
  · obtain ⟨⟨ϖ, φ', hϖ, hsp, hne, hfix⟩, -⟩ := hf.2.2.2.2 w hfS
    refine ⟨φ', hsp, hne, fixer_open w φ' _ (entries_nhds w ((ϖ : w.adicCompletion k) ^ Tw.e₀)
      (pow_ne_zero _ ϖ.ne_zero)) ?_⟩
    intro g hg h
    have hϖle : Valued.v ((ϖ : w.adicCompletion k) ^ Tw.e₀) ≤ 1 := by
      rw [map_pow, hϖ]; exact pow_le_one₀ zero_le' (WithZero.exp_le_exp.mpr (by norm_num))
    have hKO : g ∈ RamanujanSelberg.KO w f.n := mem_integralGL_of_entries w g
      (fun i j => int_of_close w _ _ _ (v_one_entry w i j) hϖle (hg i j).1)
      (fun i j => int_of_close w _ _ _ (v_one_entry w i j) hϖle (hg i j).2)
    refine hfix g hKO (fun i j _ => ?_) h
    have := (hg i j).1
    rw [Matrix.one_apply] at this
    simpa [eq_comm] using this

end ArtinGaloisProofs.SystemCentralCharacter

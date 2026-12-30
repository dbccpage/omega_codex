import Gln.Functoriality.SmallRank.Statements.CMFields.CrystallineGenericAutomorphy
import Gln.Functoriality.SmallRank.Statements.CMFields.CrystallineFontaineMazur

open scoped NumberField Polynomial Matrix Pointwise
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace ModularityOverCMFields.CrystallineAutomorphyTranslation
variable {p : ℕ} [Fact p.Prime]

theorem inertia_le_decomposition (P : Ideal Zb) : Ine P ≤ DecompositionGroupAt P := by
  have key : ∀ g ∈ Ine P, ∀ x ∈ P, g • x ∈ P := by
    intro g hg x hx
    have h : g • x - x ∈ P := hg x
    simpa using P.add_mem h hx
  intro g hg
  refine MulAction.mem_stabilizer_iff.2 (le_antisymm ?_ ?_)
  · rw [Ideal.pointwise_smul_def, Ideal.map_le_iff_le_comap]
    exact fun x hx => key g hg x hx
  · intro x hx
    have h := Ideal.smul_mem_pointwise_smul g _ P (key g⁻¹ ((Ine P).inv_mem hg) x hx)
    simpa using h

theorem large_of_big {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (h : CrystallineAutomorphyCMField.BigRed F r) :
    TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) := by
  obtain ⟨i, Y, s, h1, h2⟩ := h
  have hbot : ∀ x : ladicResidueField p, x ∈ (⊥ : Subfield (ladicResidueField p)) → ∃ y, i y = x := by
    intro x hx
    have hle : (⊥ : Subfield (ladicResidueField p)) ≤ i.fieldRange := bot_le
    exact hle hx
  have hin : ∀ y, i y ∈ (⊥ : Subfield (ladicResidueField p)) := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    rw [map_natCast]
    exact natCast_mem _ n
  refine ⟨Y⁻¹, ?_, ?_⟩
  · intro g hg a b
    rw [inv_inv, h1 g hg]
    exact hin _
  · intro t ht ht2
    choose f hf using fun a b => hbot _ (ht2 a b)
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of f
    have hM : i.mapMatrix M = t.val := by
      ext a b
      exact hf a b
    have hdet : M.det = 1 := by
      apply i.injective
      rw [RingHom.map_det, hM, ht, map_one]
    let h : GL (Fin 2) (ZMod p) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact one_ne_zero)
    obtain ⟨g, hg, e⟩ := h2 h hdet
    refine ⟨g, hg, ?_⟩
    rw [inv_inv, h1 g hg, e]
    ext a b
    exact hf a b

theorem generic_of {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (i : ZMod p →+* ladicResidueField p) {q : ℕ}
    (h : CrystallineAutomorphyCMField.GenericAt F r q) : ModularityOverCMFields.WithoutGenericity.Generic F (red r) := by
  obtain ⟨hq, hqp, hs, h12, hin, hg⟩ := h
  refine ⟨q, hq, hqp, hs, ?_, ?_⟩
  · intro e
    apply h12
    apply i.injective
    simpa using e
  · intro Q Q' s s' hQ hQ' hqQ hqQ' hf hf'
    refine ⟨fun g hg' => hin Q hQ hqQ g ⟨hg', hs Q hQ hqQ (inertia_le_decomposition Q hg')⟩, ?_⟩
    intro α β α' β' e e'
    obtain ⟨a, b, c, d⟩ := hg Q Q' s s' α β α' β' hQ hQ' hqQ hqQ' hf hf' e e'
    exact ⟨a, b, by rwa [← mul_assoc], by rwa [← mul_assoc]⟩

end ModularityOverCMFields.CrystallineAutomorphyTranslation

theorem ModularityOverCMFields.U.crystallineAutomorphy_of_fontaineMazur : ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit → CrystallineAutomorphyCMField.Main := by
  rintro ⟨B0, hC⟩
  refine ⟨B0, ?_⟩
  intro p _ F _ _ r hp hsp hrep hunr hdet hcr norms_le_uniformBound ⟨q, hgen⟩ ι
  have hgeom : ModularityOverCMFields.WithoutGenericity.IsCrystallineWeightsZeroOne F r := by
    refine ⟨hrep, hunr, ?_, ?_⟩
    · intro g hg
      have h := hdet g hg
      have hd : (gen r g).val.det ≠ 0 := (Matrix.isUnits_det_units (gen r g)).ne_zero
      have he : eps p g ≠ 0 := by
        intro h0
        apply hd
        rw [h, h0, inv_zero]
      rw [h, inv_mul_cancel₀ he]
    · intro P hP hpP j hj
      obtain ⟨a, _, c⟩ := hcr P hP hpP j hj
      have e : (Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ)) = {0, 1} := by decide
      rw [e] at c
      exact ⟨a, c⟩
  obtain ⟨i, -⟩ : ∃ _ : ZMod p →+* ladicResidueField p, True := norms_le_uniformBound.elim fun i _ => ⟨i, trivial⟩
  obtain ⟨φ, h1, h2, B, h3⟩ := hC p F ι r hp hsp hgeom (ModularityOverCMFields.CrystallineAutomorphyTranslation.large_of_big norms_le_uniformBound)
    (ModularityOverCMFields.CrystallineAutomorphyTranslation.generic_of i hgen)
  refine ⟨φ, h1, fun τ => by simpa only [Nat.cast_one] using h2 τ, B, ?_⟩
  intro P v hP hoff hv
  obtain ⟨a, hs, h⟩ := h3 P v hP hoff hv
  refine ⟨a, hs, fun s hf => ?_⟩
  have e : normalisedHeckePolynomial 2 v a = (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ 1 * z)).prod := rfl
  have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by
    ext x
    simp
  show (gen r s⁻¹).val.charpoly = (normalisedHeckePolynomial 2 v a).map ι.symm.toRingHom
  rw [e, ← h s hf, Polynomial.map_map, hid, Polynomial.map_id]

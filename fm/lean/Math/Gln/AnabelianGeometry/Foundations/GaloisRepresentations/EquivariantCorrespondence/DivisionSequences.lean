import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Independence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Eigenpart
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.TorsionBasis
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem push_matrix_pow_eq_one (hTM : ArtinSchreierPicard.TM) {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (s : ConstantPreservingAut₃ Ω F) (hs : s.σ ^ l = 1) :
    (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push s (T.b v) = T.b (M *ᵥ v)) ^ l = 1 := by
  obtain ⟨-, -, h3, h4⟩ := hTM l Ω F T
  have inj : ∀ P Q : Matrix (Fin T.w) (Fin T.w) ℚ_[l],
      P.map (algebraMap ℚ_[l] ℂ_[l]) = Q.map (algebraMap ℚ_[l] ℂ_[l]) → P = Q :=
    fun P Q h => Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective h
  have hinvσ : s.σ * (ConstantPreservingAut₃.inv s).σ = 1 := by ext x; simp [ConstantPreservingAut₃.inv]
  obtain ⟨u0, hu0⟩ := h3 s (ConstantPreservingAut₃.inv s)
  have hu1 : u0.σ = 1 := hu0.trans hinvσ
  have hmu : T.m u0 = 1 := ((h4 u0 u0 u0).1 hu1).2
  have hpow : ∀ n : ℕ, ∃ t : ConstantPreservingAut₃ Ω F, t.σ = s.σ ^ n ∧ T.m t = T.m s ^ n := by
    intro n; induction n with
    | zero => exact ⟨u0, by rw [hu1, pow_zero], by rw [hmu, pow_zero]⟩
    | succ n ih =>
      obtain ⟨t, ht, hmt⟩ := ih
      obtain ⟨t', ht'⟩ := h3 t s
      exact ⟨t', by rw [ht', ht, pow_succ], by rw [((h4 t s t').2 ht').2, hmt, pow_succ]⟩
  obtain ⟨t, ht, hmt⟩ := hpow l
  rw [hs] at ht
  apply inj
  rw [Matrix.map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  show T.m s ^ l = 1
  rw [← hmt]; exact ((h4 t t t).1 ht).2
theorem exists_sub_one_mulVec_eq_of_mem_range {l : ℕ} [Fact l.Prime] {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℚ_[l]) (hZ : Z ^ l = 1)
    (U : Submodule ℚ_[l] (Fin n → ℚ_[l])) (hU : U = LinearMap.range (Matrix.toLin' Z - 1)) :
    ∀ x ∈ U, ∃ y ∈ U, (Z - 1) *ᵥ y = x := by
  have hmem : ∀ v, v ∈ U ↔ ∃ x, (Z - 1) *ᵥ x = v := by
    intro v; rw [hU, LinearMap.mem_range]
    simp only [LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hmaps : ∀ v ∈ U, Matrix.toLin' (Z - 1) v ∈ U := fun v _ => by
    rw [Matrix.toLin'_apply]; exact (hmem _).2 ⟨v, rfl⟩
  let f : U →ₗ[ℚ_[l]] U := (Matrix.toLin' (Z - 1)).restrict hmaps
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    obtain ⟨x, rfl⟩ := (hmem w).1 hw
    apply Subtype.ext
    have h1 : (Z - 1) *ᵥ ((Z - 1) *ᵥ x) = 0 := by
      have := congrArg Subtype.val h0; rw [← Matrix.toLin'_apply]; exact this
    exact sub_one_mulVec_eq_zero_of_pow_eq_one Z (Fact.out : l.Prime).pos hZ x h1
  have hfs := LinearMap.injective_iff_surjective.mp hf
  intro u hu
  obtain ⟨⟨v, hv⟩, hfv⟩ := hfs ⟨u, hu⟩
  refine ⟨v, hv, ?_⟩
  have := congrArg Subtype.val hfv; rw [← Matrix.toLin'_apply]; exact this
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}
theorem In_sub₂ (X : ModelInDiscsAtInfinity M τ S.C) {y y' : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y' z') :
    X.PicardSequenceMapsTo (y - y') (z - z') := by
  intro n
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  refine ⟨M.SameDiscClasses.sub_mem h1 h2, ?_⟩
  have : (⟨(y - y') n, M.SameDiscClasses.sub_mem h1 h2⟩ : M.SameDiscClasses) = ⟨y n, h1⟩ - ⟨y' n, h2⟩ := rfl
  rw [this, map_sub, ← e1, ← e2]
  rfl
theorem comp_division_sequence (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (g : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]) :
    g ∘ (fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v)) = fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T g v) := by
  funext n
  simp only [Function.comp_apply]
  rw [map_torsion_basis_eq_matrix_apply hTM T g, map_smul]
end D
end PadicSections.G.LocalCurveModels
